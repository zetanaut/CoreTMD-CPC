#!/usr/bin/env python3
"""Axiom audit for typed-core.

Reads scripts/audit_list.txt (SPEC ID | Lean declaration | file), asks Lean for the axioms
each declaration depends on, writes audit/axioms.md, and exits non-zero if

  * a listed declaration does not exist,
  * any declaration depends on an axiom outside the allowed set
    (propext, Classical.choice, Quot.sound), in particular on `sorryAx`,
  * the source contains `sorry`, `admit`, a new `axiom`, or `native_decide`.

Run from the repository root, after `lake build`:   python3 scripts/audit.py
"""
import pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def main() -> int:
    rows = []
    for line in (ROOT / "scripts" / "audit_list.txt").read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        spec, decl, file = [x.strip() for x in line.split("|")]
        rows.append((spec, decl, file))

    bad = []
    # 1. forbidden tokens in the sources
    pat = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", re.M)
    for f in [ROOT / "TypedCore.lean", *sorted((ROOT / "TypedCore").rglob("*.lean"))]:
        text = re.sub(r"/-.*?-/", "", f.read_text(), flags=re.S)   # drop block comments
        text = re.sub(r"--.*", "", text)
        for m in pat.finditer(text):
            bad.append(f"forbidden token {m.group(0).strip()!r} in {f.relative_to(ROOT)}")

    # 2. axioms of every listed declaration
    src = "import TypedCore\n" + "".join(f"#print axioms {d}\n" for _, d, _ in rows)
    tmp = ROOT / ".lake" / "audit_tmp.lean"
    tmp.parent.mkdir(exist_ok=True)
    tmp.write_text(src)
    out = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=ROOT,
                         capture_output=True, text=True)
    text = out.stdout + out.stderr
    if out.returncode != 0:
        bad.append(f"Lean failed with exit code {out.returncode}")
    axioms = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S):
        axioms[m.group(1)] = sorted(a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip())
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        axioms[m.group(1)] = []

    lines = ["| SPEC ID | Lean declaration | File | Axioms |", "|---|---|---|---|"]
    for spec, decl, file in rows:
        if decl not in axioms:
            bad.append(f"no axiom report for {decl} (missing declaration?)")
            ax = "MISSING"
        else:
            extra = set(axioms[decl]) - ALLOWED
            if extra:
                bad.append(f"{decl} depends on {sorted(extra)}")
            ax = ", ".join(axioms[decl]) if axioms[decl] else "none"
        where = file if file.startswith("(") else f"`TypedCore/{file}.lean`"
        lines.append(f"| {spec} | `{decl}` | {where} | {ax} |")
    (ROOT / "audit").mkdir(exist_ok=True)
    (ROOT / "audit" / "axioms.md").write_text("\n".join(lines) + "\n")

    if bad:
        print("AUDIT FAILED")
        for b in bad:
            print("  -", b)
        if out.returncode != 0:
            print(text[-2000:])
        return 1
    print(f"audit ok: {len(rows)} declarations, axioms within {sorted(ALLOWED)}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
