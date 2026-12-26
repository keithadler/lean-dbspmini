# dbspmini for Rust

Maintain a query as rows change. Each push returns just the differences. Lean
proves that the incremental operators and their compositions agree with full
recomputation. The Rust wrapper, C interface, parsing and disk I/O are tested
separately.

## Run the example

With the platform archive, unpack it and run `cargo run --locked --offline`
inside `revenue/`. It includes the native library and its licenses. You need
Rust and a system linker. The example prints two changes in either order.
The west total of 35 disappears and the new total is 10.

From a source checkout, install Rust, [elan](https://lean-lang.org/install/)
and a C compiler. Cargo builds the pinned Lean engine on the first run.

```sh
cargo run --manifest-path bindings/rust/Cargo.toml --example revenue
```

## Use it in an application

Run `cargo add --path /path/to/revenue/dbspmini` for the prebuilt version or
`cargo add --path /path/to/lean-dbspmini/bindings/rust` for a checkout.
For a Git dependency use
`cargo add --git https://github.com/keithadler/lean-dbspmini dbspmini`.
Run the app with `cargo run`.

```rust
use dbspmini::{query, row, Change, Live};

fn main() -> Result<(), dbspmini::Error> {
    let mut revenue = Live::open(query! {
        orders(customer: int, amount: int);
        customers(customer: int, region: str);
        => orders.join(customers, customer).sum([region], amount, revenue)
    })?;

    let mut batch = Change::new();
    batch
        .insert("customers", row![1, "west"])
        .insert("orders", row![1, 25])
        .insert("orders", row![1, 10]);
    revenue.push(&batch)?;
    assert_eq!(revenue.rows()[0].values, row!["west", 35]);

    let changed = revenue.push(Change::new().delete("orders", row![1, 25]))?;
    assert_eq!(changed.len(), 2);
    for change in changed {
        println!("{:?} {:+}", change.values, change.count().unwrap());
    }
    assert_eq!(revenue.rows()[0].values, row!["west", 10]);
    Ok(())
}
```

`query!` produces a static string. Rust checks the syntax and the engine
checks columns and types on open. Use `Live::open_file` with the same query
to persist inputs. After a restart, rebuild your view from `rows()`.
The [binding guide](https://github.com/keithadler/lean-dbspmini/blob/main/bindings/README.md)
covers the full text syntax, persistence and the proof boundary.

## Deploy a binary

Cargo finds the shared library during `cargo run` and `cargo test`. For direct
execution on the build machine, put this in the application's `build.rs`
(the platform starter already includes it).

```rust
fn main() {
    let dir = std::env::var("DEP_DBSPMINI_LIB_DIR").unwrap();
    println!("cargo:rustc-link-arg=-Wl,-rpath,{dir}");
}
```

For a relocatable deployment ship the library files and their licenses together
in a trusted directory beside your binary, for example `lib/`. Replace the
absolute directory in the linker argument with `@loader_path/lib` on macOS or
`$ORIGIN/lib` on Linux. Linux needs both `libdbspmini.so` and `libleanshared.so`.
Set `DBSPMINI_LIB_DIR` at build time to use an existing native build.

Supported targets are Apple silicon on macOS 15+ and x86-64 or ARM64 Linux
with glibc 2.34+. Build the source on the target platform.

## Measure your workload

From the crate directory run `cargo run --release --example bench`.
It compares an incremental query with full recomputation and a specialized
Rust update using two hash maps. It checks every final regional total. The
specialized code assumes fixed customer assignments and known old amounts.
The engine accepts changes to either table and handles signed multiplicities.
