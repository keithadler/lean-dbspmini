/* Replays a file of changes and prints the final result. Used to check that all
 * language bindings agree; see bindings/python/tests/test_agree.py. */
#include "dbspmini.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *slurp(const char *path) {
  FILE *f = fopen(path, "rb");
  if (!f) exit(2);
  fseek(f, 0, SEEK_END);
  long n = ftell(f);
  rewind(f);
  char *s = calloc(1, (size_t)n + 1);
  if (!s || fread(s, 1, (size_t)n, f) != (size_t)n) exit(2);
  fclose(f);
  return s;
}

static void check(int failed, char *error) {
  if (!failed) return;
  fprintf(stderr, "%s\n", error);
  dbspmini_free(error);
  exit(1);
}

static void show(dbspmini_value v, int tag) {
  static const char *const tags[] = {"i:", "s:", "b:", "i:"};
  if (tag) fputs(tags[v.type], stdout);
  if (v.str) fwrite(v.str, 1, v.len, stdout);
  else printf("%" PRId64, v.i);
}

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  char *query = slurp(argv[1]), *text = slurp(argv[2]), *error = NULL;
  dbspmini *db = dbspmini_open(query, &error);
  check(!db, error);
  dbspmini_change *c = dbspmini_change_new();
  for (char *line = text; *line;) {
    char *end = strchr(line, '\n');
    *end = 0;
    if (!strcmp(line, "push")) {
      check(dbspmini_push(db, c, NULL, &error), error);
      dbspmini_change_clear(c);
    } else {
      uint32_t columns = 0;
      for (char *p = line; *p; p++) columns += *p == '\t';
      char *table = strsep(&line, "\t");
      int64_t count = strtoll(strsep(&line, "\t"), NULL, 10);
      dbspmini_row(c, table, count, columns - 1);
      for (char *cell; (cell = strsep(&line, "\t"));) {
        if (*cell == 'i') dbspmini_int(c, strtoll(cell + 2, NULL, 10));
        else if (*cell == 'b') dbspmini_bool(c, cell[2] == '1');
        else dbspmini_str(c, cell + 2);
      }
    }
    line = end + 1;
  }
  dbspmini_rows *r = dbspmini_view(db);
  while (dbspmini_next(r)) {
    show(dbspmini_count(r), 0);
    for (uint32_t i = 0; i < dbspmini_width(r); i++) {
      putchar('\t');
      show(dbspmini_cell(r, i), 1);
    }
    putchar('\n');
  }
  dbspmini_rows_free(r);
  dbspmini_change_free(c);
  dbspmini_close(db);
  free(query);
  free(text);
  return 0;
}
