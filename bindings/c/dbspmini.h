/* dbspmini: incremental queries, computed by a proved engine written in Lean.
 *
 * Open a query, push changes, and get back exactly the rows that changed.
 * See bindings/README.md for the query text.
 *
 * Any thread may call any function. Different queries run at the same time; calls
 * on the same query take turns.
 * A single dbspmini must not be closed while another thread is using it, and a
 * dbspmini_change or dbspmini_rows belongs to one thread at a time.
 * After a fork the child has its own copy of each query, but only the parent can
 * change one that has a file. Do not fork while another thread is in a call.
 * Running out of memory inside the engine ends the process. */
#ifndef DBSPMINI_H
#define DBSPMINI_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define DBSPMINI_ABI 2
/* The ABI of the loaded library; compare with DBSPMINI_ABI. */
int dbspmini_abi(void);

typedef struct dbspmini dbspmini;

/* Compile a query. Returns NULL on failure and sets *error, if error is not
 * NULL, to a message to be released with dbspmini_free. */
dbspmini *dbspmini_open(const char *query, char **error);
void dbspmini_close(dbspmini *db);
void dbspmini_free(void *p);

/* Like dbspmini_open, but keeps the query's input in a file, which is created if it
 * does not exist. If it does, the query starts with what is in it. Any query over
 * the same tables can open the file, one at a time. Initializing an empty file
 * and compacting a journal require a single hard link. Symbolic links are fine.
 *
 * If `sync` is not 0, a push returns only when its change is on the disk. If it is
 * 0, pushes are much faster and a crash of the program loses nothing, but a crash of
 * the whole computer can lose the last changes, back to some point after the last
 * dbspmini_sync. Either way the file holds whole changes, in order. */
dbspmini *dbspmini_open_file(const char *query, const char *path, int sync, char **error);
/* Wait until every change is on the disk. Returns 0, or -1 and sets *error. If the
 * disk reports an error, pushes fail from then on and the file must be opened again. */
int dbspmini_sync(dbspmini *db, char **error);
/* The file grows with every change. This rewrites it to hold each present row once.
 * A crash leaves either the old file or the new one. Returns as dbspmini_sync does. */
int dbspmini_compact(dbspmini *db, char **error);

/* The result's columns, one "name type" per line. Lives as long as db. */
const char *dbspmini_columns(const dbspmini *db);

/* ---- Changes ---- */

typedef struct dbspmini_change dbspmini_change;
dbspmini_change *dbspmini_change_new(void);
void dbspmini_change_free(dbspmini_change *c);
void dbspmini_change_clear(dbspmini_change *c);
/* Begin a row of `columns` cells: count 1 inserts it, -1 deletes it. Then add
 * its cells in order. Mistakes are reported when the change is pushed. */
void dbspmini_row(dbspmini_change *c, const char *table, int64_t count, uint32_t columns);
void dbspmini_int(dbspmini_change *c, int64_t v);
void dbspmini_bool(dbspmini_change *c, int v);
void dbspmini_str(dbspmini_change *c, const char *utf8);
void dbspmini_strn(dbspmini_change *c, const char *utf8, size_t len);

/* ---- Results ---- */

typedef enum {
  DBSPMINI_INT = 0,
  DBSPMINI_STR = 1,
  DBSPMINI_BOOL = 2,
  DBSPMINI_BIGINT = 3 /* does not fit in int64: decimal digits in str */
} dbspmini_type;

typedef struct {
  dbspmini_type type;
  int64_t i;       /* INT, or BOOL as 0 or 1 */
  const char *str; /* STR and BIGINT; not NUL-terminated */
  size_t len;
} dbspmini_value;

typedef struct dbspmini_rows dbspmini_rows;

/* Apply a change, all of it or none of it. On success returns 0 and, if `out`
 * is not NULL, sets *out to the rows of the result that changed. On failure
 * returns -1, leaves the in-memory view unchanged, and sets *error as
 * dbspmini_open does. After a journal flush failure, reopen and inspect the
 * saved state before retrying because the write may already be present. */
int dbspmini_push(dbspmini *db, const dbspmini_change *c, dbspmini_rows **out, char **error);
/* The whole current result, in no particular order. */
dbspmini_rows *dbspmini_view(dbspmini *db);
void dbspmini_rows_free(dbspmini_rows *r);

/* Move to the next row: 1 if there is one, 0 at the end. */
int dbspmini_next(dbspmini_rows *r);
/* How many copies of this row were added (or, if negative, removed). */
dbspmini_value dbspmini_count(const dbspmini_rows *r);
uint32_t dbspmini_width(const dbspmini_rows *r);
/* Cell i of the current row. Text lives as long as r. */
dbspmini_value dbspmini_cell(const dbspmini_rows *r, uint32_t i);

/* ---- Raw bytes, for other language bindings ----
 * The encoding is described in DBSPminiFFI/Wire.lean. Boolean payloads
 * must be 0 or 1. Any other byte rejects the entire change. Release *out with
 * dbspmini_free. */
int dbspmini_push_bytes(dbspmini *db, const uint8_t *change, size_t len,
                        uint8_t **out, size_t *out_len, char **error);
void dbspmini_view_bytes(dbspmini *db, uint8_t **out, size_t *out_len);

#ifdef __cplusplus
}
#endif
#endif
