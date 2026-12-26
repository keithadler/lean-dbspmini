//! Incremental queries with a Lean proof of equivalence to full recomputation.
//!
//! ```
//! use dbspmini::{query, row, Change, Live};
//!
//! let mut live = Live::open(query! {
//!     orders(customer: int, amount: int);
//!     => orders.sum([customer], amount, total)
//! })?;
//! let mut change = Change::new();
//! change.insert("orders", row![1, 25]).insert("orders", row![1, 10]);
//! let changed = live.push(&change)?;
//! assert_eq!(changed[0].values, row![1, 35]);
//! assert_eq!(changed[0].count(), Some(1));
//! # Ok::<(), dbspmini::Error>(())
//! ```
//!
//! See [`query!`] for the shorthand and the
//! [binding guide](https://github.com/keithadler/lean-dbspmini/blob/main/bindings/README.md)
//! for the complete text syntax, persistence and proof boundary.

use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::fmt;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::ptr::{null_mut, NonNull};

mod query;

mod sys {
    use super::*;
    #[repr(C)]
    pub struct Db {
        _private: [u8; 0],
    }
    extern "C" {
        pub fn dbspmini_abi() -> c_int;
        pub fn dbspmini_open(query: *const c_char, error: *mut *mut c_char) -> *mut Db;
        pub fn dbspmini_open_file(
            query: *const c_char,
            path: *const c_char,
            sync: c_int,
            error: *mut *mut c_char,
        ) -> *mut Db;
        pub fn dbspmini_sync(db: *mut Db, error: *mut *mut c_char) -> c_int;
        pub fn dbspmini_compact(db: *mut Db, error: *mut *mut c_char) -> c_int;
        pub fn dbspmini_close(db: *mut Db);
        pub fn dbspmini_free(p: *mut c_void);
        pub fn dbspmini_columns(db: *const Db) -> *const c_char;
        pub fn dbspmini_push_bytes(
            db: *mut Db,
            change: *const u8,
            len: usize,
            out: *mut *mut u8,
            out_len: *mut usize,
            error: *mut *mut c_char,
        ) -> c_int;
        pub fn dbspmini_view_bytes(db: *mut Db, out: *mut *mut u8, out_len: *mut usize);
    }
}

/// The engine refused a query or a change, or a file could not be used.
/// A refused change has no effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Error {}

/// One cell of a row.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Value {
    Bool(bool),
    Int(i64),
    /// An integer that does not fit in `i64`, as decimal digits.
    BigInt(String),
    Str(String),
}

impl From<bool> for Value {
    fn from(v: bool) -> Self {
        Value::Bool(v)
    }
}
impl From<i64> for Value {
    fn from(v: i64) -> Self {
        Value::Int(v)
    }
}
impl From<i32> for Value {
    fn from(v: i32) -> Self {
        Value::Int(v.into())
    }
}
impl From<u32> for Value {
    fn from(v: u32) -> Self {
        Value::Int(v.into())
    }
}
impl From<&str> for Value {
    fn from(v: &str) -> Self {
        Value::Str(v.into())
    }
}
impl From<String> for Value {
    fn from(v: String) -> Self {
        Value::Str(v)
    }
}

/// Builds a row: `row![1, "west", true]`.
#[macro_export]
macro_rules! row {
    ($($v:expr),* $(,)?) => { ::std::vec![$($crate::Value::from($v)),*] };
}

/// A result row, and how many copies of it were added, removed or are present.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Row {
    pub values: Vec<Value>,
    /// Always `Int` or `BigInt`.
    pub raw_count: Value,
}

impl Row {
    /// The count, or `None` if it does not fit in `i64`.
    pub fn count(&self) -> Option<i64> {
        match self.raw_count {
            Value::Int(n) => Some(n),
            _ => None,
        }
    }
}

/// Rows to insert and delete together.
#[derive(Debug, Clone, Default)]
pub struct Change {
    bytes: Vec<u8>,
    /// Rows of one table that follow each other share a header. For the current
    /// one: where its table name, column count and row count are, and the row count.
    run: Option<(std::ops::Range<usize>, usize, u32)>,
}

impl Change {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn insert(&mut self, table: &str, row: impl AsRef<[Value]>) -> &mut Self {
        self.add(table, row, 1)
    }
    pub fn delete(&mut self, table: &str, row: impl AsRef<[Value]>) -> &mut Self {
        self.add(table, row, -1)
    }
    /// Add `count` copies of a row, or remove them if negative.
    pub fn add(&mut self, table: &str, row: impl AsRef<[Value]>, count: i64) -> &mut Self {
        let row = row.as_ref();
        let start = self.bytes.len();
        let (name, columns, rows) = match self.run.take() {
            Some((name, columns, rows))
                if columns == row.len() && rows < u32::MAX
                    && &self.bytes[name.clone()] == table.as_bytes() => (name, columns, rows + 1),
            _ => {
                put_text(&mut self.bytes, table);
                put_len(&mut self.bytes, row.len());
                put_len(&mut self.bytes, 0);
                (start + 4..start + 4 + table.len(), row.len(), 1)
            }
        };
        let at = name.end + 4;
        self.bytes[at..at + 4].copy_from_slice(&rows.to_le_bytes());
        self.run = Some((name, columns, rows));
        put_value(&mut self.bytes, &Value::Int(count));
        for v in row {
            put_value(&mut self.bytes, v);
        }
        self
    }
    pub fn clear(&mut self) {
        self.bytes.clear();
        self.run = None;
    }
}

fn put_len(b: &mut Vec<u8>, n: usize) {
    let n = u32::try_from(n).expect("text or row longer than 4 GiB");
    b.extend_from_slice(&n.to_le_bytes());
}

fn put_text(b: &mut Vec<u8>, s: &str) {
    put_len(b, s.len());
    b.extend_from_slice(s.as_bytes());
}

fn put_value(b: &mut Vec<u8>, v: &Value) {
    match v {
        Value::Int(i) => {
            b.push(0);
            b.extend_from_slice(&i.to_le_bytes());
        }
        Value::Str(s) => {
            b.push(1);
            put_text(b, s);
        }
        Value::Bool(v) => b.extend_from_slice(&[2, u8::from(*v)]),
        Value::BigInt(s) => {
            b.push(3);
            put_text(b, s);
        }
    }
}

/// Reads the engine's own output, so malformed bytes are a bug and panic.
struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> [u8; N] {
        let (head, rest) = self.0.split_at(N);
        self.0 = rest;
        head.try_into().unwrap()
    }
    fn len(&mut self) -> usize {
        u32::from_le_bytes(self.take()) as usize
    }
    fn text(&mut self) -> String {
        let n = self.len();
        let (head, rest) = self.0.split_at(n);
        self.0 = rest;
        String::from_utf8(head.to_vec()).expect("engine returned invalid text")
    }
    fn value(&mut self) -> Value {
        match self.take::<1>()[0] {
            0 => Value::Int(i64::from_le_bytes(self.take())),
            1 => Value::Str(self.text()),
            2 => Value::Bool(self.take::<1>()[0] != 0),
            3 => Value::BigInt(self.text()),
            t => panic!("engine returned unknown value tag {t}"),
        }
    }
    fn rows(mut self) -> Vec<Row> {
        let mut rows = Vec::new();
        while !self.0.is_empty() {
            let raw_count = self.value();
            let width = self.len();
            let values = (0..width).map(|_| self.value()).collect();
            rows.push(Row { values, raw_count });
        }
        rows
    }
}

/// When a change pushed to a query with a file is safe on the disk.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Save {
    /// When `push` returns.
    EveryChange,
    /// When `sync` returns. Much faster. A crash of the program loses nothing, but one
    /// of the whole computer can lose the changes since the last `sync`.
    OnSync,
}

/// A running query and its up-to-date result.
pub struct Live {
    db: NonNull<sys::Db>,
}

// SAFETY: the library locks a query around every use of it and allows a query
// to be used from any thread; `&mut self` and ownership rule out use after close.
unsafe impl Send for Live {}
unsafe impl Sync for Live {}

/// SAFETY: `p` must be an error message returned by the library.
unsafe fn take_error(p: *mut c_char) -> Error {
    let e = Error(CStr::from_ptr(p).to_string_lossy().into_owned());
    sys::dbspmini_free(p.cast());
    e
}

/// SAFETY: `p` and `n` must be a buffer returned by the library.
unsafe fn take_rows(p: *mut u8, n: usize) -> Vec<Row> {
    let rows = Reader(std::slice::from_raw_parts(p, n)).rows();
    sys::dbspmini_free(p.cast());
    rows
}

impl Live {
    /// Check a query and start running it, with empty tables.
    pub fn open(query: &str) -> Result<Self, Error> {
        Self::start(query, None)
    }

    /// Like `open`, but keeps the rows pushed in a file, which is created if it does not
    /// exist. If it does, the query starts with what is in it. Any query over the same
    /// tables can open the file, one at a time.
    pub fn open_file(query: &str, path: impl AsRef<Path>, save: Save) -> Result<Self, Error> {
        let path = CString::new(path.as_ref().as_os_str().as_bytes())
            .map_err(|_| Error("a path cannot contain a zero character".into()))?;
        Self::start(query, Some((&path, save)))
    }

    fn start(query: &str, file: Option<(&CStr, Save)>) -> Result<Self, Error> {
        let text = CString::new(query)
            .map_err(|_| Error("a query cannot contain a zero character".into()))?;
        let mut err = null_mut();
        // SAFETY: `text` is NUL-terminated and outlives the call; `err` is set on failure.
        unsafe {
            if sys::dbspmini_abi() != 2 {
                return Err(Error("libdbspmini is a different version; rebuild it".into()));
            }
            NonNull::new(match file {
                None => sys::dbspmini_open(text.as_ptr(), &mut err),
                Some((path, save)) => {
                    let sync = c_int::from(save == Save::EveryChange);
                    sys::dbspmini_open_file(text.as_ptr(), path.as_ptr(), sync, &mut err)
                }
            })
                .map(|db| Live { db })
                .ok_or_else(|| take_error(err))
        }
    }

    /// Apply a change, all of it or none of it, and return the result rows that changed.
    pub fn push(&mut self, change: &Change) -> Result<Vec<Row>, Error> {
        let (mut out, mut len, mut err) = (null_mut(), 0, null_mut());
        let b = &change.bytes;
        // SAFETY: `db` is open; the buffer is valid for `len` bytes; outputs are set as documented.
        unsafe {
            let db = self.db.as_ptr();
            if sys::dbspmini_push_bytes(db, b.as_ptr(), b.len(), &mut out, &mut len, &mut err) != 0 {
                return Err(take_error(err));
            }
            Ok(take_rows(out, len))
        }
    }

    /// Wait until every change is on the disk. Only needed with `Save::OnSync`.
    pub fn sync(&mut self) -> Result<(), Error> {
        self.file(sys::dbspmini_sync)
    }

    /// Shrink the file, which grows with every change, to the rows now present.
    pub fn compact(&mut self) -> Result<(), Error> {
        self.file(sys::dbspmini_compact)
    }

    fn file(
        &mut self,
        action: unsafe extern "C" fn(*mut sys::Db, *mut *mut c_char) -> c_int,
    ) -> Result<(), Error> {
        let mut err = null_mut();
        // SAFETY: `db` is open, and `err` is set on failure.
        unsafe {
            match action(self.db.as_ptr(), &mut err) {
                0 => Ok(()),
                _ => Err(take_error(err)),
            }
        }
    }

    /// The whole current result, in no particular order.
    pub fn rows(&self) -> Vec<Row> {
        let (mut out, mut len) = (null_mut(), 0);
        // SAFETY: `db` is open, and reading it is guarded by its lock.
        unsafe {
            sys::dbspmini_view_bytes(self.db.as_ptr(), &mut out, &mut len);
            take_rows(out, len)
        }
    }

    /// The result's columns, as (name, type) pairs.
    pub fn columns(&self) -> Vec<(String, String)> {
        // SAFETY: the text lives as long as `db`.
        let text = unsafe { CStr::from_ptr(sys::dbspmini_columns(self.db.as_ptr())) };
        text.to_string_lossy()
            .lines()
            .filter_map(|l| l.split_once(' '))
            .map(|(n, t)| (n.into(), t.into()))
            .collect()
    }
}

impl Drop for Live {
    fn drop(&mut self) {
        // SAFETY: `db` is open and never used again.
        unsafe { sys::dbspmini_close(self.db.as_ptr()) }
    }
}
