#!/usr/bin/env python3
"""Read a theorem signature or verify the source hashes of its Collatz dependencies."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent


def dependency_order(records, roots):
    """Walk explicit Conjectures imports only, yielding dependencies first."""
    active, done = set(), set()
    def visit(name):
        if name in done:
            return
        if name in active:
            raise ValueError("dependency cycle at " + name)
        if name not in records or not re.fullmatch(r"Conjectures\.Collatz\.[A-Za-z0-9]+", name):
            raise ValueError("unknown module " + name)
        active.add(name)
        for dep in records[name]["proof_imports"]:
            yield from visit(dep)
        active.remove(name)
        done.add(name)
        yield name
    for root in roots:
        yield from visit(root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("items", nargs="*", help="task ID, full module name, or short name")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--all", action="store_true", help="all entries")
    scope.add_argument("--demo", action="store_true", help="modules used by Reuse.lean")
    parser.add_argument("--lean-root", type=Path, help="directory containing Conjectures/")
    parser.add_argument("--statement", action="store_true", help="show exact Lean type(s)")
    args = parser.parse_args()
    if bool(args.items) == (args.all or args.demo):
        parser.error("choose one of ITEMS, --all, --demo")
    index = json.loads((HERE / "index.json").read_text(encoding="utf-8"))
    by_name = {row["module"]: row for row in index.values()}
    ids = {row["module"]: key for key, row in index.items()}
    if args.all:
        roots = list(by_name)
    elif args.demo:
        roots = re.findall(r"(?m)^import (Conjectures\.\S+)", (HERE / "Reuse.lean").read_text(encoding="utf-8"))
        if not roots:
            parser.error("no demo imports")
    else:
        roots = []
        for item in args.items:
            name = index[item]["module"] if item in index else item
            if "." not in name:
                name = "Conjectures.Collatz." + name
            if name not in by_name:
                parser.error("unknown task or module " + item)
            if name not in roots:
                roots.append(name)
    try:
        ordered = list(dependency_order(by_name, roots))
    except ValueError as e:
        parser.error(str(e))
    failed = 0
    if args.lean_root is not None:
        for name in ordered:
            f = args.lean_root.joinpath(*name.split(".")).with_suffix(".lean")
            expected = by_name[name]["sha256"]
            try:
                actual = hashlib.sha256(f.read_bytes()).hexdigest()
            except OSError as e:
                actual = str(e)
            if actual != expected:
                failed += 1
                print(f"FAIL {name} expected={expected} actual={actual}", file=sys.stderr)
        print(f"SHA-256 checked={len(ordered)} failures={failed}", file=sys.stderr)
        if failed:
            return 1
    for name in roots:
        print("import", name)
    if args.statement:
        for name in roots:
            row = by_name[name]
            print("\n--", ids[name], row["url"])
            print("theorem", row["theorem"], ":")
            print(row["statement"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
