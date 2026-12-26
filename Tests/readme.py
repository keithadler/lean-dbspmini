"""Runs the examples in README.md and docs/guide.md and checks what they print, so they cannot go stale.

Run from the project folder, after `lake build` and `bindings/build.sh`."""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
blocks = re.findall(r"```(\w+)\n(.*?)```", (root / "README.md").read_text("utf-8"), re.S)


def run(command, code, suffix, folder=root):
    with tempfile.TemporaryDirectory() as d:
        file = Path(d, "example" + suffix)
        file.write_text(code, "utf-8")
        r = subprocess.run([*command, str(file)], cwd=folder or d, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
    out = r.stdout.decode().strip()
    if r.returncode:
        sys.exit(f"a README example failed:\n{code}\n{out}")
    return out


# CI runs this example from the packaged Rust starter as well.
rust = (root / "bindings/rust/examples/revenue.rs").read_text("utf-8")
for page in ("README.md", "bindings/rust/README.md"):
    assert "```rust\n" + rust + "```" in (root / page).read_text("utf-8"), page

for page in ("README.md", "docs/guide.md"):
    python = "".join(re.findall(r"```python\n(.*?)```", (root / page).read_text("utf-8"), re.S))
    want = [l.split("  # ", 1)[1].strip() for l in python.splitlines() if l.lstrip().startswith("print(")]
    got = run([sys.executable], f"import sys; sys.path.insert(0, {str(root / 'bindings/python')!r})\n{python}",
              ".py", folder=None)
    for w, g in zip(want, got.splitlines()):
        assert w == g, f"{page} says {w}, but it is {g}"
    assert want and len(want) == len(got.splitlines()), page

lean = [c for kind, c in blocks if kind == "lean"]
programs = [c for c in lean if not c.startswith("theorem")]
got = run(["lake", "env", "lean"], "\n".join(programs), ".lean")
assert '[(("west", 10), 1)]' in got and '(("west", 35), -1)' in got, got

# The theorem quoted in the README must be the one in the library, up to namespaces.
theorem = " ".join("".join(c for c in lean if c.startswith("theorem")).split())
source = " ".join((root / "DBSPmini/Live.lean").read_text("utf-8").split())
theorem = theorem.replace("Live.live_correct", "live_correct").replace("Batch.weight", "weight")
assert theorem and theorem in source, "quoted theorem differs"

def anchors(file):
    heads = re.findall(r"^#+ (.*)", re.sub(r"```.*?```", "", file.read_text("utf-8"), flags=re.S), re.M)
    return {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in heads}


for page in ("README.md", "CHANGELOG.md", "docs/guide.md", "bindings/README.md", "bindings/rust/README.md"):
    for link in re.findall(r"\]\((?!https?:)([^)]+)\)", (root / page).read_text("utf-8")):
        path, _, anchor = link.partition("#")
        target = (root / page).parent / path if path else root / page
        assert target.exists(), f"broken link in {page}: {link}"
        assert not anchor or anchor in anchors(target), f"broken link in {page}: {link}"
print("examples and links ok")
