/* Exercise the macOS flush path on every CI host. Only the two flush calls
 * are simulated. The journal still opens, locks and writes real files. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>

#ifndef F_FULLFSYNC
#define F_FULLFSYNC 51
#endif

static int fault, full_calls, plain_calls;

static int full_flush(int fd, int command) {
  assert(fd >= 0 && command == F_FULLFSYNC);
  full_calls++;
  if (!fault) return 0;
  errno = fault;
  fault = 0;
  return -1;
}

static int plain_flush(int fd) {
  assert(fd >= 0);
  plain_calls++;
  return 0; /* A retry here would hide a real I/O failure. */
}

#define fcntl full_flush
#define fsync plain_flush
#include "../bindings/c/journal.c"

static void failed_save(int immediate) {
  char path[] = "journal-test-XXXXXX";
  int fd = mkstemp(path);
  assert(fd >= 0);
  close(fd);
  char *error = NULL;
  journal *j = journal_open(path, "t", immediate, NULL, NULL, &error);
  assert(j && !error);
  const uint8_t change[] = {1};
  int before = plain_calls;
  fault = EIO;
  int result = journal_append(j, change, sizeof change, &error);
  if (!immediate) {
    assert(result == 0 && !error);
    result = journal_sync(j, &error);
  }
  assert(result == -1 && error && strstr(error, strerror(EIO)));
  free(error);
  assert(plain_calls == before);
  assert(journal_append(j, change, sizeof change, NULL) == -1);
  assert(journal_sync(j, NULL) == -1);
  assert(journal_replace(j, change, sizeof change, NULL) == -1);
  journal_close(j);
  assert(unlink(path) == 0);
}

int main(void) {
  fault = EINTR;
  assert(flush(1) == 0 && full_calls == 2 && plain_calls == 0);
  fault = ENOTSUP;
  assert(flush(1) == 0 && plain_calls == 1);
  failed_save(1);
  failed_save(0);
  return 0;
}
