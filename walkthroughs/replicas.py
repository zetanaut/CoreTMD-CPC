"""Compare a sample of aligned joint predictions. Never assert exhaustive coverage."""
import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path

from coretmd import Case, Family, Scope, compare


def analyze(plan, stream):
    config = dict(plan)
    keys = config.pop("observation_columns")
    target = config.pop("target_column")
    if not isinstance(keys, list) or not keys:
        raise ValueError("Specify a nonempty list of observation columns")
    names = ["family", "member", *keys, target]
    if not all(isinstance(n, str) and n.strip() == n and n for n in names):
        raise ValueError("Column names must be nonempty and trimmed")
    if len(set(names)) != len(names):
        raise ValueError("Family, member, observations and target must be distinct")
    scope = Scope(response=json.dumps(keys), target=target, **config)
    rows = csv.DictReader(stream, strict=True)
    if not rows.fieldnames or len(set(rows.fieldnames)) != len(rows.fieldnames):
        raise ValueError("Supply unique column names")
    missing = set(names) - set(rows.fieldnames)
    if missing:
        raise ValueError("Missing columns " + ", ".join(sorted(missing)))
    samples = {}
    for row in rows:
        if None in row or any(not (row[k] or "").strip() for k in names):
            raise ValueError(f"Check the number of fields and empty entries on line {rows.line_num}")
        try:
            response = tuple(Fraction(row[k]) for k in keys)
            case = Case(row["member"].strip(), response, Fraction(row[target]))
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Check numerical entries on line {rows.line_num}") from exc
        samples.setdefault(row["family"].strip(), []).append(case)
    if not samples:
        raise ValueError("Provide at least one assignment")
    result = compare([Family(name, scope, cases) for name, cases in samples.items()])
    return {"plan": plan, "coverage": "sample", "families": {
        name: report["lookup"] for name, report in result["families"].items()
    }, "pooled": result["union"]["lookup"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path, help="JSON column definitions and common scope")
    parser.add_argument("rows", type=Path, help="CSV of complete joint predictions")
    args = parser.parse_args()
    try:
        plan = json.loads(args.plan.read_text(encoding="utf-8"))
        with args.rows.open(encoding="utf-8-sig", newline="") as stream:
            result = analyze(plan, stream)
    except (OSError, ValueError, KeyError, TypeError, csv.Error) as exc:
        parser.error(str(exc))
    print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
