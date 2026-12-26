use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn build_native(out: &Path) -> PathBuf {
    // Cargo packages the symlinks under native/ as ordinary source files.
    // Materialize them in OUT_DIR so Lake never modifies the Cargo checkout.
    let src = out.join("native");
    if src.exists() {
        fs::remove_dir_all(&src).expect("clear previous native build in OUT_DIR");
    }
    let copied = Command::new("cp")
        .arg("-RL")
        .arg("native")
        .arg(&src)
        .status()
        .expect("copy native sources");
    assert!(copied.success(), "cannot stage dbspmini sources");
    let built = Command::new("sh")
        .current_dir(&src)
        .arg("bindings/build.sh")
        .status()
        .expect("run the native build");
    assert!(built.success(), "install Lean via elan and a C compiler, or set DBSPMINI_LIB_DIR to the prebuilt library directory");
    src.join("bindings/lib")
}

fn main() {
    println!("cargo:rerun-if-env-changed=DBSPMINI_LIB_DIR");
    println!("cargo:rerun-if-env-changed=DOCS_RS");
    if env::var_os("DOCS_RS").is_some() {
        return;
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    let lib = match os.as_str() {
        "macos" => "libdbspmini.dylib",
        "linux" => "libdbspmini.so",
        _ => panic!("dbspmini supports macOS and Linux"),
    };
    let dir = if let Some(path) = env::var_os("DBSPMINI_LIB_DIR") {
        PathBuf::from(path)
    } else if Path::new("lib").join(lib).is_file() {
        // The platform-specific distribution includes the native libraries.
        PathBuf::from("lib")
    } else {
        assert_eq!(
            env::var("HOST"),
            env::var("TARGET"),
            "cross-compilation requires DBSPMINI_LIB_DIR for the target"
        );
        println!("cargo:rerun-if-changed=native");
        println!("cargo:rerun-if-env-changed=CC");
        println!("cargo:rerun-if-env-changed=MACOSX_DEPLOYMENT_TARGET");
        build_native(&out)
    };
    let dir = dir
        .canonicalize()
        .expect("cannot find dbspmini library directory");
    let libs = if os == "linux" {
        vec![lib, "libleanshared.so"]
    } else {
        vec![lib]
    };
    for name in libs {
        let file = dir.join(name);
        assert!(file.is_file(), "missing {}", file.display());
        // Cargo adds native search paths under OUT_DIR to the loader path
        // for downstream cargo run/test, including prebuilt distributions.
        if !dir.starts_with(&out) {
            println!("cargo:rerun-if-changed={}", file.display());
            fs::copy(&file, out.join(name)).expect("stage prebuilt library");
        }
    }
    let link = if dir.starts_with(&out) { &dir } else { &out };
    println!("cargo:rustc-link-search=native={}", link.display());
    println!("cargo:rustc-link-lib=dylib=dbspmini");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}", dir.display());
    println!("cargo:lib_dir={}", dir.display());
}
