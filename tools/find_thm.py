#!/usr/bin/env python3
"""find_thm.py -- fast (<1 s) search of the verified ledger and Core/ (developer helper).

Usage:  python3 tools/find_thm.py <query>

Searches build/verified_blocks.json (block id, declaration FQN, type signature,
axiom footprint) and Qubiticks/Core/*.lean for <query> (case-insensitive
substring; used as a regular expression when it compiles).

Prints compact matching lines:  block | fqn | axioms | type
"""
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEDGER_BUILD = os.path.join(ROOT, "build", "verified_blocks.json")
LEDGER_DIST = os.path.join(ROOT, "dist", "verified_blocks.json")
LEDGER = LEDGER_BUILD if os.path.isfile(LEDGER_BUILD) else LEDGER_DIST


def main():
    if len(sys.argv) < 2:
        print("usage: python3 tools/find_thm.py <query>", file=sys.stderr)
        sys.exit(2)
    q = sys.argv[1]
    try:
        pat = re.compile(q, re.I)
    except re.error:
        pat = re.compile(re.escape(q), re.I)

    hits = 0
    if os.path.isfile(LEDGER):
        with open(LEDGER, encoding="utf-8") as fh:
            data = json.load(fh)
        for b in data.get("blocks", []):
            bid = str(b.get("id", ""))
            for d in b.get("declarations", []):
                fqn = str(d.get("name", ""))
                typ = str(d.get("type", ""))
                axs = ", ".join(str(a) for a in d.get("axioms", []))
                blob = " ".join([bid, fqn, typ, axs])
                if pat.search(blob):
                    flat = " ".join(typ.split())
                    print(f"{bid} | {fqn} | {{{axs}}} | {flat[:160]}")
                    hits += 1
    else:
        print("find_thm: missing build/verified_blocks.json and dist/verified_blocks.json",
              file=sys.stderr)

    for f in sorted(glob.glob(os.path.join(ROOT, "Qubiticks", "Core", "*.lean"))):
        try:
            with open(f, encoding="utf-8") as fh:
                for i, line in enumerate(fh, 1):
                    if pat.search(line):
                        rel = os.path.relpath(f, ROOT)
                        print(f"Core | {rel}:{i} | {line.strip()[:160]}")
                        hits += 1
        except OSError:
            pass

    if hits == 0:
        print(f"find_thm: no matches for {q!r}")
    else:
        print(f"find_thm: {hits} match(es)")


if __name__ == "__main__":
    main()
