/* An append-only file of changes that survives crashes. Private to the library.
 *
 *     file   = "DBSPMINI", u32 version, u32 length, u32 crc(tables), tables, record …
 *     record = u64 length, u64 at, u64 synced, u32 crc(change), u32 crc(the 28 bytes before), change
 *
 * Numbers are little-endian. `at` is the record's own position. `synced` is how much
 * of the file was known to be on the disk when the record was written.
 *
 * After a crash the file may end in records that never fully reached the disk. They
 * are dropped. A record that did reach the disk and is now unreadable is damage, and
 * the file is refused rather than opened with data missing. `synced` tells the two
 * apart: a later record that says the bad one was on the disk proves damage.
 * Compaction follows a nonempty snapshot with an empty record whose synced
 * offset covers the snapshot. Both are flushed together before rename. */
#ifndef DBSPMINI_JOURNAL_H
#define DBSPMINI_JOURNAL_H
#include <stddef.h>
#include <stdint.h>

typedef struct journal journal;
/* Receives one change. Returns 0, or -1 after setting *error. */
typedef int journal_reader(void *ctx, const uint8_t *change, size_t len, char **error);

/* On failure these return NULL or -1 and set *error to a malloc'ed message. */

/* Opens or creates a file and reads the changes in it. It stays locked against
 * other opens until it is closed. If `sync`, each append waits for the disk. */
journal *journal_open(const char *path, const char *tables, int sync, journal_reader *, void *ctx,
                      char **error);
int journal_each(journal *, journal_reader *, void *ctx, char **error);
/* Adds a change. On failure the change is not in the file. If that cannot be made
 * sure of, every later call fails, and the file has to be opened again. */
int journal_append(journal *, const uint8_t *change, size_t len, char **error);
int journal_sync(journal *, char **error);
/* Replaces all changes with a snapshot. A crash leaves either the old file or the new one. */
int journal_replace(journal *, const uint8_t *change, size_t len, char **error);
void journal_close(journal *);
#endif
