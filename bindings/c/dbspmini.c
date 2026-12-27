#include "dbspmini.h"
#include "journal.h"
#include <lean/lean.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The compiled Lean functions. Each takes ownership of its arguments. */
extern lean_object *dbspmini_lean_open(lean_object *);
extern lean_object *dbspmini_lean_decode_saved(lean_object *, lean_object *);
extern lean_object *dbspmini_lean_decode(lean_object *, lean_object *);
extern lean_object *dbspmini_lean_apply(lean_object *, lean_object *);
extern lean_object *dbspmini_lean_tables(lean_object *);
extern lean_object *dbspmini_lean_total(lean_object *);
extern lean_object *dbspmini_lean_total_add(lean_object *, lean_object *, lean_object *);
extern lean_object *dbspmini_lean_total_input(lean_object *);
extern lean_object *dbspmini_lean_total_bytes(lean_object *, lean_object *);
extern lean_object *dbspmini_lean_view(lean_object *);
extern lean_object *dbspmini_lean_columns(lean_object *);
extern lean_object *initialize_lean_x2ddbspmini_DBSPminiFFI(uint8_t builtin);
extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

struct dbspmini {
  pthread_mutex_t lock; /* held while anything reachable from session is used */
  lean_object *session;
  char *columns;
  journal *file; /* NULL if the query is not saved */
};

static void die(const char *why) {
  fprintf(stderr, "dbspmini: %s\n", why);
  abort();
}

static void *grab(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p) die("out of memory");
  return p;
}

/* ---- Entering Lean ----
 * Lean objects here use unsynchronised reference counts, so even reading one
 * needs a lock. Each query has its own, because queries share no such objects:
 * everything passed in or out is copied, and what they do share, the constants of
 * the compiled code, is not counted. Lean builds some constants on first use, and
 * does that under a lock of its own. */

static pthread_once_t once = PTHREAD_ONCE_INIT;
static pthread_key_t registered;

static void leave_thread(void *unused) {
  (void)unused;
  lean_finalize_thread();
}

static void init(void) {
  lean_initialize_runtime_module();
  lean_object *res = initialize_lean_x2ddbspmini_DBSPminiFFI(1);
  if (!lean_io_result_is_ok(res)) {
    lean_io_result_show_error(res);
    die("the engine failed to start");
  }
  lean_dec_ref(res);
  lean_io_mark_end_initialization();
  if (pthread_key_create(&registered, leave_thread)) die("cannot create a thread key");
}

static void enter_thread(void) {
  pthread_once(&once, init);
  if (!pthread_getspecific(registered)) {
    lean_initialize_thread();
    pthread_setspecific(registered, &registered);
  }
}

static void enter(dbspmini *db) {
  enter_thread();
  if (pthread_mutex_lock(&db->lock)) die("cannot lock a query");
}

static void leave(dbspmini *db) { pthread_mutex_unlock(&db->lock); }

static char *copy_string(lean_object *s) {
  size_t n = lean_string_size(s); /* includes the final NUL */
  char *p = grab(n);
  memcpy(p, lean_string_cstr(s), n);
  return p;
}

static lean_object *to_bytes(const uint8_t *p, size_t len) {
  lean_object *b = lean_alloc_sarray(1, len, len);
  if (len) memcpy(lean_sarray_cptr(b), p, len);
  return b;
}

/* Unwraps an `Except String α`: the value, owned, or NULL after setting *error. */
static lean_object *result(lean_object *r, char **error) {
  lean_object *v = NULL;
  if (lean_obj_tag(r) == 1) {
    v = lean_ctor_get(r, 0);
    lean_inc(v);
  } else if (error) {
    *error = copy_string(lean_ctor_get(r, 0));
  }
  lean_dec(r);
  return v;
}

static uint8_t *copy_bytes(lean_object *b, size_t *len) {
  *len = lean_sarray_size(b);
  uint8_t *p = grab(*len);
  memcpy(p, lean_sarray_cptr(b), *len);
  return p;
}

static void set_error(char **error, const char *msg) {
  if (!error) return;
  *error = grab(strlen(msg) + 1);
  strcpy(*error, msg);
}

/* ---- Queries ---- */

int dbspmini_abi(void) { return DBSPMINI_ABI; }
void dbspmini_free(void *p) { free(p); }

dbspmini *dbspmini_open(const char *query, char **error) {
  enter_thread(); /* no lock: nobody else can see these objects yet */
  lean_object *session = result(dbspmini_lean_open(lean_mk_string(query)), error);
  if (!session) return NULL;
  dbspmini *db = grab(sizeof *db);
  if (pthread_mutex_init(&db->lock, NULL)) die("cannot create a lock");
  db->session = session;
  db->file = NULL;
  lean_inc(session);
  lean_object *cols = dbspmini_lean_columns(session);
  db->columns = copy_string(cols);
  lean_dec(cols);
  return db;
}

/* Applies a checked change, owned, and returns what changed in the result. */
static lean_object *apply(dbspmini *db, lean_object *input) {
  lean_object *pair = dbspmini_lean_apply(db->session, input);
  db->session = lean_ctor_get(pair, 0);
  lean_object *out = lean_ctor_get(pair, 1);
  lean_inc(db->session);
  lean_inc(out);
  /* Drop the pair now: the session is then unshared and updates in place. */
  lean_dec(pair);
  return out;
}

/* ---- Saving ---- */

struct sum {
  dbspmini *db;
  lean_object *total;
  int apply_first; /* apply the next change to db instead of adding it up */
};

static int add_change(void *ctx, const uint8_t *change, size_t len, char **error) {
  struct sum *s = ctx;
  if (s->apply_first) {
    s->apply_first = 0;
    lean_inc(s->db->session);
    lean_object *d = result(dbspmini_lean_decode_saved(s->db->session, to_bytes(change, len)), error);
    if (!d) return -1;
    lean_dec(apply(s->db, d));
    return 0;
  }
  lean_inc(s->db->session);
  s->total = result(dbspmini_lean_total_add(s->db->session, s->total, to_bytes(change, len)), error);
  return s->total ? 0 : -1;
}

dbspmini *dbspmini_open_file(const char *query, const char *path, int sync, char **error) {
  dbspmini *db = dbspmini_open(query, error);
  if (!db) return NULL;
  lean_inc(db->session);
  lean_object *tables = dbspmini_lean_tables(db->session);
  struct sum s = {db, dbspmini_lean_total(lean_box(0)), 1};
  db->file = journal_open(path, lean_string_cstr(tables), sync, add_change, &s, error);
  lean_dec(tables);
  if (!db->file) {
    if (s.total) lean_dec(s.total);
    dbspmini_close(db);
    return NULL;
  }
  lean_dec(apply(db, dbspmini_lean_total_input(s.total)));
  return db;
}

int dbspmini_sync(dbspmini *db, char **error) {
  enter(db);
  int bad = db->file ? journal_sync(db->file, error) : 0;
  leave(db);
  return bad;
}

int dbspmini_compact(dbspmini *db, char **error) {
  int bad = 0;
  enter(db);
  if (db->file) {
    struct sum s = {db, dbspmini_lean_total(lean_box(0)), 0};
    bad = journal_each(db->file, add_change, &s, error);
    if (!bad) {
      lean_inc(db->session);
      lean_object *b = result(dbspmini_lean_total_bytes(db->session, s.total), error);
      s.total = NULL;
      bad = b ? journal_replace(db->file, lean_sarray_cptr(b), lean_sarray_size(b), error) : -1;
      if (b) lean_dec(b);
    }
    if (s.total) lean_dec(s.total);
  }
  leave(db);
  return bad;
}

void dbspmini_close(dbspmini *db) {
  if (!db) return;
  enter(db);
  lean_dec(db->session);
  journal_close(db->file);
  leave(db);
  pthread_mutex_destroy(&db->lock);
  free(db->columns);
  free(db);
}

const char *dbspmini_columns(const dbspmini *db) { return db->columns; }

int dbspmini_push_bytes(dbspmini *db, const uint8_t *change, size_t len,
                        uint8_t **out, size_t *out_len, char **error) {
  enter(db);
  lean_inc(db->session);
  lean_object *input = result(dbspmini_lean_decode(db->session, to_bytes(change, len)), error);
  /* Saved once it is known to be good, and applied once it is saved. */
  int ok = input && !(db->file && journal_append(db->file, change, len, error));
  if (ok) {
    lean_object *b = apply(db, input);
    *out = copy_bytes(b, out_len);
    lean_dec(b);
  } else if (input) {
    lean_dec(input);
  }
  leave(db);
  return ok ? 0 : -1;
}

void dbspmini_view_bytes(dbspmini *db, uint8_t **out, size_t *out_len) {
  enter(db);
  lean_inc(db->session);
  lean_object *b = dbspmini_lean_view(db->session);
  *out = copy_bytes(b, out_len);
  lean_dec(b);
  leave(db);
}

/* ---- Building changes ---- */

struct dbspmini_change {
  uint8_t *data;
  size_t len, cap;
  uint32_t due; /* cells still missing from the current row */
  /* The current run of rows: where its header starts, and what it says. */
  size_t run;
  uint32_t run_columns, run_rows;
  const char *error;
};

dbspmini_change *dbspmini_change_new(void) {
  dbspmini_change *c = grab(sizeof *c);
  memset(c, 0, sizeof *c);
  return c;
}

void dbspmini_change_free(dbspmini_change *c) {
  if (!c) return;
  free(c->data);
  free(c);
}

void dbspmini_change_clear(dbspmini_change *c) {
  c->len = 0;
  c->run_rows = 0;
  c->due = 0;
  c->error = NULL;
}

static void put(dbspmini_change *c, const void *p, size_t n) {
  if (n > SIZE_MAX / 2 - c->len) die("out of memory");
  if (c->len + n > c->cap) {
    c->cap = 2 * (c->len + n) + 64;
    c->data = realloc(c->data, c->cap);
    if (!c->data) die("out of memory");
  }
  if (n) memcpy(c->data + c->len, p, n);
  c->len += n;
}

static void put_number(dbspmini_change *c, uint64_t v, int bytes) {
  uint8_t b[8];
  for (int i = 0; i < bytes; i++) b[i] = (uint8_t)(v >> (8 * i));
  put(c, b, (size_t)bytes);
}

static void put_tag(dbspmini_change *c, uint8_t tag) { put(c, &tag, 1); }

static void put_text(dbspmini_change *c, const char *s, size_t n) {
  if (n > UINT32_MAX) {
    c->error = "text is longer than 4 GiB";
    n = 0;
  }
  put_number(c, n, 4);
  put(c, s, n);
}

static void next_cell(dbspmini_change *c) {
  if (c->due == 0) c->error = "a row has more cells than it declared";
  else c->due--;
}

/* Rows of one table that follow each other share a header, whose last field is
 * their number. */
void dbspmini_row(dbspmini_change *c, const char *table, int64_t count, uint32_t columns) {
  if (c->due) c->error = "a row has fewer cells than it declared";
  size_t name = strlen(table);
  const uint8_t *head = c->run_rows ? c->data + c->run : NULL;
  int same = head && c->run_rows < UINT32_MAX && c->run_columns == columns &&
             (head[0] | (size_t)head[1] << 8 | (size_t)head[2] << 16 | (size_t)head[3] << 24) == name &&
             !memcmp(head + 4, table, name);
  if (!same) {
    c->run = c->len;
    c->run_columns = columns;
    c->run_rows = 0;
    put_text(c, table, name);
    put_number(c, columns, 4);
    put_number(c, 0, 4);
  }
  c->run_rows++;
  if (name <= UINT32_MAX)
    for (int i = 0; i < 4; i++) c->data[c->run + 8 + name + i] = (uint8_t)(c->run_rows >> (8 * i));
  put_tag(c, DBSPMINI_INT);
  put_number(c, (uint64_t)count, 8);
  c->due = columns;
}

void dbspmini_int(dbspmini_change *c, int64_t v) {
  next_cell(c);
  put_tag(c, DBSPMINI_INT);
  put_number(c, (uint64_t)v, 8);
}

void dbspmini_bool(dbspmini_change *c, int v) {
  next_cell(c);
  put_tag(c, DBSPMINI_BOOL);
  put_number(c, v != 0, 1);
}

void dbspmini_strn(dbspmini_change *c, const char *s, size_t len) {
  next_cell(c);
  put_tag(c, DBSPMINI_STR);
  put_text(c, s, len);
}

void dbspmini_str(dbspmini_change *c, const char *s) { dbspmini_strn(c, s, strlen(s)); }

/* ---- Reading results ----
 * The bytes come from the engine, so a malformed one is a bug here, not input. */

struct dbspmini_rows {
  uint8_t *data;
  size_t len, pos;
  dbspmini_value count;
  dbspmini_value *cells;
  uint32_t width, cap;
};

static const uint8_t *take(dbspmini_rows *r, size_t n) {
  if (n > r->len - r->pos) die("malformed result");
  const uint8_t *p = r->data + r->pos;
  r->pos += n;
  return p;
}

static uint64_t take_number(dbspmini_rows *r, int bytes) {
  const uint8_t *p = take(r, (size_t)bytes);
  uint64_t v = 0;
  for (int i = 0; i < bytes; i++) v |= (uint64_t)p[i] << (8 * i);
  return v;
}

static dbspmini_value take_value(dbspmini_rows *r) {
  dbspmini_value v = {0};
  v.type = (dbspmini_type)*take(r, 1);
  switch (v.type) {
    case DBSPMINI_INT: v.i = (int64_t)take_number(r, 8); break;
    case DBSPMINI_BOOL: v.i = (int64_t)take_number(r, 1); break;
    case DBSPMINI_STR:
    case DBSPMINI_BIGINT:
      v.len = (size_t)take_number(r, 4);
      v.str = (const char *)take(r, v.len);
      break;
    default: die("malformed result");
  }
  return v;
}

static dbspmini_rows *rows_of(uint8_t *data, size_t len) {
  dbspmini_rows *r = grab(sizeof *r);
  memset(r, 0, sizeof *r);
  r->data = data;
  r->len = len;
  return r;
}

int dbspmini_push(dbspmini *db, const dbspmini_change *c, dbspmini_rows **out, char **error) {
  const char *bad = c->error ? c->error : c->due ? "a row has fewer cells than it declared" : NULL;
  if (bad) {
    set_error(error, bad);
    return -1;
  }
  uint8_t *data;
  size_t len;
  if (dbspmini_push_bytes(db, c->data, c->len, &data, &len, error)) return -1;
  if (out) *out = rows_of(data, len);
  else free(data);
  return 0;
}

dbspmini_rows *dbspmini_view(dbspmini *db) {
  uint8_t *data;
  size_t len;
  dbspmini_view_bytes(db, &data, &len);
  return rows_of(data, len);
}

void dbspmini_rows_free(dbspmini_rows *r) {
  if (!r) return;
  free(r->data);
  free(r->cells);
  free(r);
}

int dbspmini_next(dbspmini_rows *r) {
  if (r->pos == r->len) {
    r->width = 0;
    return 0;
  }
  r->count = take_value(r);
  r->width = (uint32_t)take_number(r, 4);
  if (r->width > r->cap) {
    free(r->cells);
    r->cells = grab(r->width * sizeof *r->cells);
    r->cap = r->width;
  }
  for (uint32_t i = 0; i < r->width; i++) r->cells[i] = take_value(r);
  return 1;
}

dbspmini_value dbspmini_count(const dbspmini_rows *r) { return r->count; }
uint32_t dbspmini_width(const dbspmini_rows *r) { return r->width; }

dbspmini_value dbspmini_cell(const dbspmini_rows *r, uint32_t i) {
  if (i >= r->width) die("cell index out of range");
  return r->cells[i];
}
