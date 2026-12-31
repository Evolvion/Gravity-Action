#!/usr/bin/env python3
"""Run the finite arithmetic checks for the paper and its appendices."""
from pathlib import Path
from runpy import run_path
import sys


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    if sys.version_info < (3, 9):
        raise SystemExit("Use Python 3.9 or later.")
    directory = Path(__file__).resolve().parent / "checks"
    for script in ("identities.py", "curvature.py"):
        run_path(str(directory / script), run_name="__main__")
    print("All 11 groups of exact checks passed.")


if __name__ == "__main__":
    main()
