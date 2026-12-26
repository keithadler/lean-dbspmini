/// Build a static query string from table declarations and a chain of operations.
///
/// ```
/// use dbspmini::{query, Live};
/// let totals = query! {
///     orders(customer: int, amount: int);
///     customers(customer: int, region: str);
///     => orders.join(customers, customer).sum([region], amount, revenue)
/// };
/// let live = Live::open(totals)?;
/// assert_eq!(live.columns()[1].0, "revenue");
/// # Ok::<(), dbspmini::Error>(())
/// ```
///
/// Types are `int`, `str` and `bool`. Join on a shared column with
/// `.join(other, key)`, or use `.join(other, left_key, right_key)`.
/// Use `.distinct()`, `.count([keys], name)`, or
/// `.sum([keys], column, name)` (also `min` and `max`). Use `[]` for one group.
/// The macro checks syntax. The engine checks names and types when opening.
/// For arbitrary expressions and nested queries pass query text to [`crate::Live::open`].
#[macro_export]
macro_rules! query {
    ($( $table:ident ($($col:ident : $ty:ident),+ $(,)?); )+
        => $first:ident $(.$op:ident($($args:tt)*))* $(;)?) => {
        concat!("(query (tables",
            $(" (table ", stringify!($table),
                $(" (", stringify!($col), " ", $crate::query!(@type $ty), ")"),+, ")"),+,
            ") ", $crate::query!(@chain [concat!("(table ", stringify!($first), ")")]
                $(.$op($($args)*))*), ")")
    };
    (@type int) => { "int" };
    (@type str) => { "str" };
    (@type bool) => { "bool" };
    (@chain [$body:expr]) => { $body };
    (@chain [$body:expr] .$op:ident($($args:tt)*) $($rest:tt)*) => {
        $crate::query!(@chain [$crate::query!(@apply $body, $op($($args)*))] $($rest)*)
    };
    (@apply $body:expr, join($right:ident, $key:ident)) => {
        $crate::query!(@apply $body, join($right, $key, $key))
    };
    (@apply $body:expr, join($right:ident, $a:ident, $b:ident)) => {
        concat!("(join ", $body, " (table ", stringify!($right), ") (",
                stringify!($a), " ", stringify!($b), "))")
    };
    (@apply $body:expr, distinct()) => { concat!("(distinct ", $body, ")") };
    (@apply $body:expr, count([$($key:ident),*], $name:ident)) => {
        concat!("(count ", $body, " (", $(stringify!($key), " ",)* ") ", stringify!($name), ")")
    };
    (@apply $body:expr, $op:ident([$($key:ident),*], $value:ident, $name:ident)) => {
        concat!("(", $crate::query!(@agg $op), " ", $body, " (", $(stringify!($key), " ",)*
                ") ", stringify!($value), " ", stringify!($name), ")")
    };
    (@agg sum) => { "sum" };
    (@agg min) => { "min" };
    (@agg max) => { "max" };
}
