#!/bin/sh
# Run after bindings/build.sh. Verify the source crate independently, then
# assemble a self-contained Rust starter using the native build for this host.
set -eu
cd "$(dirname "$0")"
export CARGO_TARGET_DIR="$PWD/target"
unset DBSPMINI_LIB_DIR
cargo package --locked "$@"
version=$(sed -n 's/^version = "\(.*\)"/\1/p' Cargo.toml)
host=$(rustc -vV | sed -n 's/^host: //p')
stage=$(mktemp -d "$CARGO_TARGET_DIR/starter.XXXXXX")
trap 'rm -rf "$stage"' EXIT
mkdir -p "$stage/revenue/src"
tar -xzf "target/package/dbspmini-$version.crate" -C "$stage"
mv "$stage/dbspmini-$version" "$stage/revenue/dbspmini"
app="$stage/revenue"
mkdir "$app/dbspmini/lib"
case "$host" in
  *-apple-darwin) cp ../lib/libdbspmini.dylib "$app/dbspmini/lib/" ;;
  *-linux-gnu) cp ../lib/libdbspmini.so ../lib/libleanshared.so "$app/dbspmini/lib/" ;;
  *) echo "Unsupported host: $host" >&2; exit 1 ;;
esac
cp ../lib/LICENSE* "$app/dbspmini/lib/"
cp "$app/dbspmini/examples/revenue.rs" "$app/src/main.rs"
cp "$app/dbspmini/README.md" "$app/"
cat > "$app/Cargo.toml" <<'TOML'
[package]
name = "revenue"
version = "0.1.0"
edition = "2021"
publish = false

[dependencies]
dbspmini = { path = "dbspmini" }
TOML
cat > "$app/build.rs" <<'RS'
fn main() {
    let dir = std::env::var("DEP_DBSPMINI_LIB_DIR").unwrap();
    println!("cargo:rustc-link-arg=-Wl,-rpath,{dir}");
}
RS
cargo generate-lockfile --offline --manifest-path "$app/Cargo.toml"
archive="target/dbspmini-$version-$host.tar.gz"
tar -czf "$archive" -C "$stage" revenue
echo "Built $archive"
