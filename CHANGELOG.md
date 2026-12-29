# Changes

## 0.1.0 (not yet released)

The first version.

- **Queries:** filter, map, join, union, minus, distinct, count, sum, average, min and max
  per group, and reachability, all proved to agree with recomputing from scratch. (`average`
  is in the Lean library only.)
- **Example:** a box office in Lean, proved never to sell a seat twice.
- **Languages:** Lean 4, and Python, Rust and C through one library.
- **Saving to a file** that survives crashes, from Python, Rust and C.
- **Parallel queries:** each has its own lock.
- **Systems:** macOS 15 or later on Apple silicon, Linux with glibc 2.34 or later on x86-64
  and ARM.
