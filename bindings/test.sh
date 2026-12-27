#!/bin/sh
# Builds the library and tests every binding, then checks that they agree.
set -eu
cd "$(dirname "$0")"
./build.sh
lib=$(pwd)/lib
${CC:-cc} -std=gnu11 -Wall -Wextra -Werror -O1 -o lib/test-flush ../Tests/journal_flush.c
(cd lib && ./test-flush)
${CC:-cc} -std=gnu11 -Wall -Wextra -Werror -O1 -Ic -o lib/replay c/replay.c -Llib -ldbspmini "-Wl,-rpath,$lib"
(cd rust && export DBSPMINI_LIB_DIR="$lib" && cargo test --quiet && cargo build --quiet --example replay)
cd python
REPLAY_C="$lib/replay" REPLAY_RUST="$lib/../rust/target/debug/examples/replay" \
  python3 -W error -m unittest discover -s tests -t .
cd ../..
python3 Tests/readme.py
