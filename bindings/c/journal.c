#ifndef _GNU_SOURCE
#define _GNU_SOURCE /* mkostemp on Linux */
#endif
#include "journal.h"
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

enum { VERSION = 1, FILE_HEADER = 20, RECORD_HEADER = 32 };
static const char magic[8] = {'D', 'B', 'S', 'P', 'M', 'I', 'N', 'I'};

struct journal {
  char *path, *tables;
  int fd, sync, broken;
  dev_t device;
  ino_t inode;
  pid_t owner; /* a forked child shares the file and its lock, so it must not write */
  uint64_t start, end, synced; /* first record, end of the last, known to be on disk */
};

static void *grab(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p) {
    fputs("dbspmini: out of memory\n", stderr);
    abort();
  }
  return p;
}

static char *join(const char *a, const char *b) {
  char *p = grab(strlen(a) + strlen(b) + 1);
  return strcat(strcpy(p, a), b);
}

__attribute__((format(printf, 2, 3))) static int fail(char **error, const char *format, ...) {
  if (!error) return -1;
  va_list args;
  va_start(args, format);
  int n = vsnprintf(NULL, 0, format, args);
  va_end(args);
  *error = grab((size_t)n + 1);
  va_start(args, format);
  vsnprintf(*error, (size_t)n + 1, format, args);
  va_end(args);
  return -1;
}

/* ---- Bytes ---- */

static void put(uint8_t *p, uint64_t v, int bytes) {
  for (int i = 0; i < bytes; i++) p[i] = (uint8_t)(v >> (8 * i));
}

static uint64_t get(const uint8_t *p, int bytes) {
  uint64_t v = 0;
  for (int i = 0; i < bytes; i++) v |= (uint64_t)p[i] << (8 * i);
  return v;
}

static uint32_t crc_table[8][256];
static pthread_once_t crc_once = PTHREAD_ONCE_INIT;

static void crc_init(void) {
  for (uint32_t i = 0; i < 256; i++) {
    uint32_t c = i;
    for (int k = 0; k < 8; k++) c = c & 1 ? c >> 1 ^ 0xEDB88320u : c >> 1;
    crc_table[0][i] = c;
  }
  for (int t = 1; t < 8; t++)
    for (int i = 0; i < 256; i++)
      crc_table[t][i] = crc_table[t - 1][i] >> 8 ^ crc_table[0][crc_table[t - 1][i] & 255];
}

/* The usual CRC-32, as in zlib, eight bytes at a time. */
static uint32_t crc(const uint8_t *p, size_t n) {
  pthread_once(&crc_once, crc_init);
  uint32_t c = ~0u;
  for (; n >= 8; p += 8, n -= 8) {
    c ^= (uint32_t)get(p, 4);
    c = crc_table[7][c & 255] ^ crc_table[6][c >> 8 & 255] ^ crc_table[5][c >> 16 & 255] ^
        crc_table[4][c >> 24] ^ crc_table[3][p[4]] ^ crc_table[2][p[5]] ^ crc_table[1][p[6]] ^
        crc_table[0][p[7]];
  }
  for (; n; p++, n--) c = c >> 8 ^ crc_table[0][(c ^ *p) & 255];
  return ~c;
}

/* ---- Files ---- */

/* Large transfers are split because some systems refuse more than 2 GiB at once. */
static size_t piece(size_t n) { return n < 1u << 30 ? n : 1u << 30; }

static int write_at(int fd, const uint8_t *p, size_t n, uint64_t at) {
  while (n) {
    ssize_t k = pwrite(fd, p, piece(n), (off_t)at);
    if (k < 0 && errno == EINTR) continue;
    if (k == 0) errno = EIO;
    if (k <= 0) return -1;
    p += k, n -= (size_t)k, at += (uint64_t)k;
  }
  return 0;
}

static int read_at(int fd, uint8_t *p, size_t n, uint64_t at) {
  while (n) {
    ssize_t k = pread(fd, p, piece(n), (off_t)at);
    if (k < 0 && errno == EINTR) continue;
    if (k == 0) errno = EIO;
    if (k <= 0) return -1;
    p += k, n -= (size_t)k, at += (uint64_t)k;
  }
  return 0;
}

/* Waits until the file is on the disk. On macOS fsync alone does not do that. */
static int flush(int fd) {
  int r;
#ifdef F_FULLFSYNC
  do r = fcntl(fd, F_FULLFSYNC); while (r < 0 && errno == EINTR);
  if (r == 0) return 0;
  /* Fall back only when the filesystem lacks full flush support. Retrying
   * after a writeback error can report success for data that was lost. */
  if (errno != ENOTSUP && errno != EOPNOTSUPP && errno != EINVAL && errno != ENOTTY)
    return -1;
#endif
  do r = fsync(fd); while (r < 0 && errno == EINTR);
  return r;
}

/* Makes the creation or renaming of a file in this folder permanent. */
static int flush_folder(const char *path) {
  char *folder = join(path, "");
  char *slash = strrchr(folder, '/');
  slash[slash == folder] = 0; /* the path is absolute */
  int fd = open(folder, O_RDONLY | O_CLOEXEC);
  free(folder);
  if (fd < 0) return -1;
  int r = flush(fd), e = errno;
  close(fd);
  errno = e;
  return r;
}

/* ---- Records ---- */

static void put_header(uint8_t h[RECORD_HEADER], const uint8_t *change, size_t len, uint64_t at,
                       uint64_t synced) {
  put(h, len, 8);
  put(h + 8, at, 8);
  put(h + 16, synced, 8);
  put(h + 24, crc(change, len), 4);
  put(h + 28, crc(h, 28), 4);
}

static int is_header(const uint8_t *h, uint64_t at) {
  return get(h + 8, 8) == at && get(h + 28, 4) == crc(h, 28);
}

/* Reads the record at `at`. Returns 1 and its change, 0 if it is not intact, or -1
 * if the file cannot be read. */
static int read_record(int fd, uint64_t at, uint64_t size, uint8_t **change, size_t *len) {
  uint8_t h[RECORD_HEADER];
  if (size - at < RECORD_HEADER) return 0;
  if (read_at(fd, h, sizeof h, at)) return -1;
  uint64_t n = get(h, 8);
  if (!is_header(h, at) || n > size - at - RECORD_HEADER) return 0;
  uint8_t *p = grab((size_t)n);
  if (read_at(fd, p, (size_t)n, at + RECORD_HEADER)) {
    int e = errno;
    free(p);
    errno = e;
    return -1;
  }
  if (crc(p, (size_t)n) != get(h + 24, 4)) {
    free(p);
    return 0;
  }
  *change = p;
  *len = (size_t)n;
  return 1;
}

/* Does a later record say that the bad one at `bad` had reached the disk? Returns 1
 * or 0, or -1 if the file cannot be read. */
static int was_on_disk(int fd, uint64_t bad, uint64_t size) {
  enum { WINDOW = 1 << 16 };
  uint8_t *w = grab(WINDOW);
  int found = 0;
  for (uint64_t from = bad + 1; !found && size - from >= RECORD_HEADER && from < size;) {
    size_t n = size - from < WINDOW ? (size_t)(size - from) : WINDOW;
    if (read_at(fd, w, n, from)) {
      found = -1;
      break;
    }
    size_t tried = n - RECORD_HEADER + 1;
    for (size_t i = 0; i < tried && !found; i++)
      found = is_header(w + i, from + i) && get(w + i + 16, 8) > bad;
    from += tried;
  }
  int e = errno;
  free(w);
  errno = e;
  return found;
}

static int read_all(journal *j, uint64_t size, int opening, journal_reader *reader, void *ctx,
                    char **error) {
  uint64_t at = j->start;
  while (at < size) {
    uint8_t *change;
    size_t len;
    int r = read_record(j->fd, at, size, &change, &len);
    if (r == 0) {
      r = opening ? was_on_disk(j->fd, at, size) : 1;
      if (r == 0) break; /* the end of what a crash left behind */
      if (r > 0)
        return fail(error, "'%s' is damaged at byte %llu", j->path, (unsigned long long)at);
    }
    if (r < 0) return fail(error, "cannot read '%s': %s", j->path, strerror(errno));
    r = reader(ctx, change, len, error);
    free(change);
    if (r) return -1;
    at += RECORD_HEADER + len;
  }
  j->end = at;
  return 0;
}

enum file_use { KEEP_FILE, REPLACE_FILE };

/* A lock stays with the open file even if its name is reused. A write at
 * the old end could also overwrite new bytes or leave a hole after truncation. */
static int check_target(journal *j, enum file_use use) {
  struct stat named;
  if (lstat(j->path, &named) == 0) {
    if (named.st_dev == j->device && named.st_ino == j->inode &&
        (uint64_t)named.st_size == j->end) {
      /* rename replaces just one name. Other hard links would keep the old
       * contents and lose the lock. Appends still work through either name. */
      if (use == REPLACE_FILE && named.st_nlink > 1) {
        errno = EMLINK;
        return -1;
      }
      return 0;
    }
    errno = ESTALE;
  }
  j->broken = 1;
  return -1;
}

static int usable(journal *j, enum file_use use, char **error) {
  if (j->owner != getpid())
    return fail(error, "'%s' belongs to the process that opened it, not to its fork", j->path);
  if (j->broken) return fail(error, "cannot save to '%s'; open it again", j->path);
  if (check_target(j, use)) {
    if (errno == EMLINK) return fail(error, "cannot replace '%s': multiple hard links", j->path);
    return fail(error, "cannot save to '%s': %s", j->path, strerror(errno));
  }
  return 0;
}

int journal_each(journal *j, journal_reader *reader, void *ctx, char **error) {
  if (usable(j, REPLACE_FILE, error)) return -1;
  return read_all(j, j->end, 0, reader, ctx, error);
}

/* ---- Writing ---- */

static int sync_checked(journal *j, char **error) {
  if (j->synced == j->end) return 0;
  if (flush(j->fd)) {
    /* What is on the disk is now unknown, and trying again could wrongly succeed. */
    j->broken = 1;
    return fail(error, "cannot save to '%s': %s", j->path, strerror(errno));
  }
  j->synced = j->end;
  return 0;
}

int journal_sync(journal *j, char **error) {
  if (usable(j, KEEP_FILE, error)) return -1;
  return sync_checked(j, error);
}

int journal_append(journal *j, const uint8_t *change, size_t len, char **error) {
  if (usable(j, KEEP_FILE, error)) return -1;
  if (!len) return 0;
  uint8_t *r = grab(RECORD_HEADER + len);
  put_header(r, change, len, j->end, j->synced);
  memcpy(r + RECORD_HEADER, change, len);
  int bad = write_at(j->fd, r, RECORD_HEADER + len, j->end), e = errno;
  free(r);
  if (bad) {
    if (ftruncate(j->fd, (off_t)j->end)) j->broken = 1;
    return fail(error, "cannot save to '%s': %s", j->path, strerror(e));
  }
  j->end += RECORD_HEADER + len;
  return j->sync ? sync_checked(j, error) : 0;
}

/* Takes the lock that keeps other processes, and other queries in this one, out. */
static int lock_file(int fd) {
  int r;
  do r = flock(fd, LOCK_EX | LOCK_NB); while (r < 0 && errno == EINTR);
  return r;
}

/* The lock follows the inode, not the name. Check both names before rename,
 * and check the temporary name again before cleanup. */
static int check_name(int fd, const char *path, struct stat *held) {
  struct stat named;
  if (fstat(fd, held) || lstat(path, &named)) return -1;
  if (held->st_dev == named.st_dev && held->st_ino == named.st_ino) return 0;
  errno = ESTALE;
  return -1;
}

int journal_replace(journal *j, const uint8_t *change, size_t len, char **error) {
  if (usable(j, REPLACE_FILE, error)) return -1;
  struct stat old, replacement;
  size_t tables = strlen(j->tables), start = FILE_HEADER + tables;
  uint8_t *h = grab(start + RECORD_HEADER);
  memcpy(h, magic, 8);
  put(h + 8, VERSION, 4);
  put(h + 12, tables, 4);
  put(h + 16, crc((const uint8_t *)j->tables, tables), 4);
  memcpy(h + FILE_HEADER, j->tables, tables);
  if (len) put_header(h + start, change, len, start, start);
  size_t head = start + (len ? RECORD_HEADER : 0);
  /* A snapshot is published only after flush. An empty change following it
   * tells was_on_disk that damage to the snapshot cannot be a torn append. */
  uint8_t marker[RECORD_HEADER];
  size_t end = head + len, tail = len ? sizeof marker : 0;
  if (len) put_header(marker, NULL, 0, end, end);
  char *temporary = join(j->path, ".dbsp.XXXXXX");
  int fd = mkostemp(temporary, O_CLOEXEC);
  /* The new file is locked before it takes the old one's name. */
  if (fd < 0 || fstat(j->fd, &old) || lock_file(fd) ||
      write_at(fd, h, head, 0) || write_at(fd, change, len, head) ||
      write_at(fd, marker, tail, end) || fchmod(fd, old.st_mode & 0777) || flush(fd) ||
      check_name(fd, temporary, &replacement) || check_target(j, REPLACE_FILE) ||
      rename(temporary, j->path)) {
    int e = errno;
    free(h);
    if (fd >= 0) {
      if (!check_name(fd, temporary, &replacement)) unlink(temporary);
      close(fd);
    }
    free(temporary);
    return fail(error, "cannot save to '%s': %s", j->path, strerror(e));
  }
  free(temporary);
  free(h);
  close(j->fd);
  j->fd = fd;
  j->device = replacement.st_dev;
  j->inode = replacement.st_ino;
  j->start = start;
  j->end = j->synced = end + tail;
  if (flush_folder(j->path)) {
    j->broken = 1;
    return fail(error, "cannot save to '%s': %s", j->path, strerror(errno));
  }
  return 0;
}

/* ---- Opening ---- */

void journal_close(journal *j) {
  if (!j) return;
  if (j->fd >= 0) {
    if (!j->broken && j->owner == getpid() && j->synced != j->end) flush(j->fd);
    close(j->fd);
  }
  free(j->path);
  free(j->tables);
  free(j);
}

/* Opens and locks the file that has this name now, not one that is being replaced. */
static int open_locked(const char *path, struct stat *st, char **error) {
  for (;;) {
    struct stat now;
    int fd = open(path, O_RDWR | O_CREAT | O_CLOEXEC | O_NONBLOCK, 0666);
    if (fd < 0 || fstat(fd, st)) {
      int e = errno;
      if (fd >= 0) close(fd);
      return fail(error, "cannot open '%s': %s", path, strerror(e));
    }
    if (!S_ISREG(st->st_mode)) {
      close(fd);
      return fail(error, "'%s' is not a regular file", path);
    }
    if (lock_file(fd)) {
      int e = errno;
      close(fd);
      if (e == EWOULDBLOCK) return fail(error, "'%s' is already open", path);
      return fail(error, "cannot lock '%s': %s", path, strerror(e));
    }
    if (!fstat(fd, st) && !stat(path, &now) && now.st_dev == st->st_dev && now.st_ino == st->st_ino)
      return fd;
    close(fd);
  }
}

static int check_file(journal *j, uint64_t size, char **error) {
  uint8_t h[FILE_HEADER];
  size_t have = size < sizeof h ? (size_t)size : sizeof h;
  if (read_at(j->fd, h, have, 0)) return fail(error, "cannot read '%s': %s", j->path, strerror(errno));
  if (have < sizeof h || memcmp(h, magic, 8)) return fail(error, "'%s' is not a dbspmini file", j->path);
  if (get(h + 8, 4) != VERSION)
    return fail(error, "'%s' was written by a newer version of dbspmini", j->path);
  size_t n = (size_t)get(h + 12, 4);
  char *tables = NULL;
  if (n <= size - sizeof h) {
    tables = grab(n + 1);
    tables[n] = 0;
    if (read_at(j->fd, (uint8_t *)tables, n, sizeof h)) {
      int e = errno;
      free(tables);
      return fail(error, "cannot read '%s': %s", j->path, strerror(e));
    }
  }
  int bad = 0;
  if (!tables || crc((uint8_t *)tables, n) != get(h + 16, 4))
    bad = fail(error, "'%s' is damaged at byte 0", j->path);
  else if (strcmp(tables, j->tables))
    bad = fail(error, "'%s' holds the tables %s, but the query reads %s", j->path, tables, j->tables);
  free(tables);
  j->start = sizeof h + n;
  return bad;
}

journal *journal_open(const char *path, const char *tables, int sync, journal_reader *reader,
                      void *ctx, char **error) {
  struct stat st;
  int fd = open_locked(path, &st, error);
  if (fd < 0) return NULL;
  journal *j = grab(sizeof *j);
  memset(j, 0, sizeof *j);
  j->fd = fd;
  j->device = st.st_dev;
  j->inode = st.st_ino;
  j->owner = getpid();
  j->sync = sync;
  j->tables = join(tables, "");
  /* Resolve symbolic links and keep an absolute path so that compaction
   * preserves the links even after a change of working directory. */
  j->path = realpath(path, NULL);
  if (!j->path) {
    fail(error, "cannot open '%s': %s", path, strerror(errno));
    journal_close(j);
    return NULL;
  }
  uint64_t size = (uint64_t)st.st_size;
  int bad;
  if (size == 0) {
    bad = journal_replace(j, NULL, 0, error);
  } else {
    bad = check_file(j, size, error) || read_all(j, size, 1, reader, ctx, error);
    if (!bad && ((j->end < size && ftruncate(fd, (off_t)j->end)) || flush(fd)))
      bad = fail(error, "cannot save to '%s': %s", j->path, strerror(errno));
    j->synced = j->end;
  }
  if (!bad) return j;
  j->broken = 1; /* nothing of ours to save */
  journal_close(j);
  return NULL;
}
