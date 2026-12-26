use std::{env, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-env-changed=DBSPMINI_LIB_DIR");
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let dir = env::var("DBSPMINI_LIB_DIR").map_or(here.join("../lib"), PathBuf::from);
    let Ok(dir) = dir.canonicalize() else {
        panic!("libdbspmini not found: run bindings/build.sh or set DBSPMINI_LIB_DIR");
    };
    println!("cargo:rustc-link-search=native={}", dir.display());
    println!("cargo:rustc-link-lib=dylib=dbspmini");
    // Lets this crate's own tests and examples find the library. Programs using
    // the crate read DEP_DBSPMINI_LIB_DIR in their build script to do the same.
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}", dir.display());
    println!("cargo:lib_dir={}", dir.display());
}
