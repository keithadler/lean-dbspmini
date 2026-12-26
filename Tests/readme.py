"""Runs the examples in README.md and checks what they print, so they cannot go stale.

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


python = "".join(c for kind, c in blocks if kind == "python")
want = [l.split("# ", 1)[1].strip() for l in python.splitlines() if l.lstrip().startswith("print(")]
got = run([sys.executable], f"import sys; sys.path.insert(0, {str(root / 'bindings/python')!r})\n{python}",
          ".py", folder=None)
assert want and got.splitlines() == want, f"expected {want}, got {got}"

lean = [c for kind, c in blocks if kind == "lean"]
programs = [c for c in lean if not c.startswith("theorem")]
got = run(["lake", "env", "lean"], "\n".join(programs), ".lean")
assert '[(("west", 10), 1)]' in got and '(("west", 35), -1)' in got, got

# The theorem quoted in the README must be the one in the library, up to namespaces.
theorem = " ".join("".join(c for c in lean if c.startswith("theorem")).split())
source = " ".join((root / "DBSPmini/Live.lean").read_text("utf-8").split())
theorem = theorem.replace("Live.live_correct", "live_correct").replace("Batch.weight", "weight")
assert theorem and theorem in source, "quoted theorem differs"

for link in re.findall(r"\]\((?!https?:)([^)#]+)", (root / "README.md").read_text("utf-8")):
    assert (root / link).exists(), f"broken link: {link}"
print("README examples ok")
