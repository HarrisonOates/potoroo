#!/usr/bin/env python3
"""Build the pinned PANDA pair used by HTN integration CI (Linux).

Supply fresh git checkouts, with grounder submodules initialized recursively.
No existing checkout is fetched, reset, or otherwise replaced by this script.
"""
import argparse
from pathlib import Path
import subprocess

PARSER_REV = "88c0995c72c5ce2685e9546ec153a3545977ed81"
GROUNDER_REV = "b04ff7bcca710ae80a1ce73b8c027f0224565afc"


def run(*command, cwd=None):
    subprocess.run(command, cwd=cwd, check=True)


def apply(root, patch):
    command = ["git", "-C", str(root), "apply"]
    if subprocess.run([*command, "--reverse", "--check", str(patch)], capture_output=True).returncode == 0:
        return
    run(*command, "--check", str(patch))
    run(*command, str(patch))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("parser", type=Path)
    cli.add_argument("grounder", type=Path)
    cli.add_argument("--jobs", type=int, default=2)
    args = cli.parse_args()
    here = Path(__file__).resolve().parent
    for path, revision, kind in [(args.parser, PARSER_REV, "parser"), (args.grounder, GROUNDER_REV, "grounder")]:
        actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        if actual != revision:
            raise SystemExit(f"{path}: expected {revision}, got {actual}")
        apply(path, here / f"panda-{kind}-durations.patch")
    # The grounder pins CPDDL and h2; CPDDL in turn pins boruvka and opts.
    # Linux needs none of the upstream macOS compatibility patches.
    run("make", "-C", str(args.parser), f"-j{args.jobs}")
    cpddl = args.grounder / "cpddl"
    run("make", "-C", str(cpddl), "boruvka", "opts", "bliss", "lpsolve", f"-j{args.jobs}")
    run("make", "-C", str(cpddl), f"-j{args.jobs}")
    run("make", "-C", str(args.grounder / "src"), f"-j{args.jobs}")


if __name__ == "__main__":
    main()
