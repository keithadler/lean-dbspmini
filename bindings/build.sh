#!/bin/sh
# Builds bindings/lib/libdbspmini.{dylib,so}: the proved engine and the C
# interface. Users of the library need no Lean. On macOS Lean's runtime is inside
# it; on Linux the runtime is the file libleanshared.so, which must stay next to it.
set -eu
cd "$(dirname "$0")/.."
# The oldest macOS the library runs on: the parts that come with Lean need it.
export MACOSX_DEPLOYMENT_TARGET="${MACOSX_DEPLOYMENT_TARGET:-15.0}"
lake build DBSPmini:static DBSPminiFFI:static
out=bindings/lib
lean=$(lake env lean --print-prefix)
mkdir -p "$out"
archives=$(find .lake/build/lib -name 'lib*DBSPminiFFI.a' -o -name 'lib*DBSPmini.a' | sort -r)
for c in dbspmini journal; do
  ${CC:-cc} -c -O2 -std=gnu11 -Wall -Wextra -Wno-unused-parameter -Werror -fPIC \
    -isystem "$lean/include" -o "$out/$c.o" "bindings/c/$c.c"
done
symbols="abi open open_file sync compact close free columns change_new change_free change_clear row int bool str strn \
push view rows_free next count width cell push_bytes view_bytes"
# Only the C interface is visible, so nothing inside can clash with the host.
case "$(uname -s)" in
  Darwin)
    lib=libdbspmini.dylib
    for s in $symbols; do echo "_dbspmini_$s"; done > "$out/exports"
    link="-Wl,-exported_symbols_list,$out/exports -Wl,-install_name,@rpath/$lib -Wl,-dead_strip
      -lInit -lStd -lleanrt -lcadical -lgmp -luv -lc++" ;;
  Linux)
    lib=libdbspmini.so
    { echo "{ global:"; for s in $symbols; do echo "dbspmini_$s;"; done; echo "local: *; };"; } > "$out/exports"
    # Lean's static runtime cannot be used here. It is compiled for programs only:
    # its thread-local variables use the "local exec" model, which is wrong in a
    # shared library. On ARM the linker does not even report that.
    rm -f "$out/libleanshared.so"
    cp "$lean/lib/lean/libleanshared.so" "$out/"
    link="-Wl,--version-script=$out/exports -Wl,-soname,$lib -Wl,--gc-sections -Wl,-z,defs
      -Wl,-rpath,\$ORIGIN -L$out -lleanshared -lm -ldl -pthread" ;;
  *) echo "unsupported system: $(uname -s)" >&2; exit 1 ;;
esac
# shellcheck disable=SC2086
${CC:-cc} -shared -o "$out/$lib" "$out/dbspmini.o" "$out/journal.o" $archives -L"$lean/lib/lean" -L"$lean/lib" $link
rm -f "$out/dbspmini.o" "$out/journal.o" "$out/exports"
# The library contains Lean's runtime and the libraries it uses, such as GMP.
cp "$lean/LICENSE" "$out/LICENSE-Lean"
cp "$lean/LICENSES" "$out/LICENSES-Lean-runtime"
echo "built $out/$lib"
