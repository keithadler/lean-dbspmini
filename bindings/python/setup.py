"""Packs libdbspmini, built by bindings/build.sh, into the wheel."""

import platform
import re
import shutil
import sys
from pathlib import Path

from setuptools import Distribution, setup
from setuptools.command.bdist_wheel import bdist_wheel
from setuptools.command.build_py import build_py

here = Path(__file__).resolve().parent
lib = here.parent / "lib"
# On Linux, Lean's runtime is a file of its own.
names = ["libdbspmini.dylib"] if sys.platform == "darwin" else ["libdbspmini.so", "libleanshared.so"]


class BuildWithLibrary(build_py):
    def run(self):
        super().run()
        package = Path(self.build_lib, "dbspmini")
        for name in names:
            if not (lib / name).exists():
                raise SystemExit(f"{lib / name} is missing: run bindings/build.sh first")
            shutil.copy2(lib / name, package)
        licenses = package / "licenses"
        licenses.mkdir(exist_ok=True)
        shutil.copy2(here.parents[1] / "LICENSE", licenses / "LICENSE")
        for f in ("LICENSE-Lean", "LICENSES-Lean-runtime"):
            shutil.copy2(lib / f, licenses)


class WithLibrary(Distribution):
    """Tells setuptools that the package contains compiled code."""

    def has_ext_modules(self):
        return True


class PlatformWheel(bdist_wheel):
    """The library depends on the system but not on the Python version."""

    def get_tag(self):
        system = super().get_tag()[2]
        # A Python that runs on both kinds of Mac still gets a library for one.
        system = re.sub("universal2$", platform.machine(), system)
        return "py3", "none", system


setup(distclass=WithLibrary, cmdclass={"build_py": BuildWithLibrary, "bdist_wheel": PlatformWheel})
