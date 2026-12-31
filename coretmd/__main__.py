"""Command line for working through and adapting the article."""
import argparse
from dataclasses import replace
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

from .affine import affine
from .assembly import Plan, Slot, Value, compatible_residuals, contract, pion_node
from .component import bind, example
from .recoil import replay
from .pions import pions
from .profiles import published_profiles
from .diagnostics import controls_extra, profile_test
from .transport import shear
from .spin import spin
from .sharing import sharing
from .study import study, two_scales


def controls():
    signs = {}
    for proj in ("f1", "f1Tperp"):
        p = example(proj)
        signs[proj] = bind(p.past, p.future, pt=p)
    full, trials = [], []
    for i in (1, 2):
        slot = Slot("u", str(i), "old", "LO", "U", "initial")
        full.append(Plan(slot, 1, 2).assemble(Value(slot, 1)))
        new = replace(slot, collinear="new")
        trials.append((Plan(new, 1, i),
                       [Value(replace(new, joint=str(j)), j) for j in (1, 2)]))
    return dict(**controls_extra(), signs=signs, common=compatible_residuals(full, trials),
                per_node=[compatible_residuals([x], [t]) for x, t in zip(full, trials)],
                measures=[pion_node("1/2", "1/4", v, convention=c)
                          for v, c in [(1, "D"), (4, "Dtilde")]],
                hard=[contract(2, 3, 5, external=True, absorbed=False),
                      contract(2, 6, 10, external=False, absorbed=True)])


def unique(items):
    out = dict(items)
    if len(out) != len(items):
        raise ValueError("Duplicate JSON field")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("controls")
    sub.add_parser("charts")
    sub.add_parser("profile")
    tables = {"affine": affine, "pions": pions, "study": study, "scheme": shear, "spin": spin, "sharing": sharing}
    for command in tables:
        sub.add_parser(command).add_argument("file", type=Path)
    sub.add_parser("recoil").add_argument("--subdivisions", type=int, default=40)
    args = parser.parse_args()
    if args.action in tables:
        result = tables[args.action](**json.loads(args.file.read_text(encoding="utf-8"), object_pairs_hook=unique))
    elif args.action == "profile":
        result = published_profiles()
        result["fixed_normalization_example"] = profile_test()
    elif args.action == "charts":
        result = two_scales({f"F={f},a={a},n={n}": (f, a)
                             for f, a, n in product(range(3), ("1/2", 1), range(2))})
    elif args.action == "controls":
        result = controls()
    else:
        result = replay(args.subdivisions)
    print(json.dumps(result, indent=2, default=str, allow_nan=False))


if __name__ == "__main__":
    main()
