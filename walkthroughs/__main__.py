"""Read the assembly, transport and inference listings, then vary one assumption at a time."""
import argparse
from dataclasses import replace
from fractions import Fraction as Q
import json
from pathlib import Path

from coretmd import Affine, Case, Family, audit, compare, refine, solve_mixed
from coretmd.assembly import Value
from coretmd.component import bind, example

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def component():
    from .assemble import plan, f, g
    for projection, sign in (("f1", 1), ("f1Tperp", -1)):
        pair = example(projection)
        result = bind(pair.past, pair.future, pt=pair)
        check(result == sign, projection)
        print(f"{projection} with matched staples: multiplier {result:+d}")
    check(f.value == 3 and f.slot.role == "full", "assembly")
    print(f"U x B x G = {plan.U} x {plan.B} x {g.value} = {f.value} ({f.slot.role})")
    for field, wrong in (("role", f), ("collinear", Value(replace(g.slot, collinear="pdf_8"), g.value))):
        try:
            plan.assemble(wrong)
        except ValueError as exc:
            check(field in str(exc), str(exc))
            print(f"Expected rejection: {exc}")
        else:
            raise ArithmeticError("Undetected change in " + field)


def records():
    # One reading at P. A change of scale can separate the two states at Q.
    nodes = {"P": {"u": 1, "v": 1}, "Q": {"x": 2, "y": 3}}
    moves = {"change": {"source": "P", "target": "Q", "map": {"u": "x", "v": "y"}}}
    result = refine(nodes, moves)
    check(result["counts"]["P"] == [1, 2], "missing split")
    route = result["witness"]["P"]["word"]
    print(f"P: 1 initial class, 2 after refinement. Distinguishing route: {route}")
    for state in ("u", "v"):
        label = result["classes"]["P"][state]
        dest = result["transport"]["change"][label]
        answer = result["decoder"]["Q"][dest]
        check(answer == nodes["Q"][moves["change"]["map"][state]], "decoder")
        print(f"{state} starts at 1 and decodes to {answer} at Q")
    nodes["Q"]["y"] = 2
    check(refine(nodes, moves)["counts"]["P"] == [1, 1], "equal downstream readings")
    print("Set both readings at Q to 2 and P retains only 1 class.")


def pairings():
    from calculations.pairing import screen
    from calculations.products import missing
    # One radius, one fraction per table, one flavor pair, two external tags.
    tables = {(kind, species, tag): [[scale, 0]]
              for kind, scales in (("F", (2, Q(1, 2))), ("D", (Q(1, 2), 2)))
              for species, scale in enumerate(scales) for tag in range(2)}
    for conjugate, expected in ((False, "preserved"), (True, "conjugation")):
        result = screen(tables, nq=1, nh=2, nd=2, nb=1, nx=1, nz=1,
                        conjugation=conjugate)
        check(result["reason"] == expected, "conversion")
        print(f"u=2, conjugation={conjugate}: {result['reason']}")
    sides = ("f", "dbar"), ("fbar", "d")
    sidis = [("f", "d", 6, 1), ("dbar", "fbar", 35, 1)]
    dy = ("f", "fbar", 10, 1)
    value = missing(*sides, sidis + [dy], "dbar", "d")["value"]
    split = missing(*sides, sidis, "dbar", "d")
    check(value == 21 and split["targets"] == [1, 2], "product graph")
    print(f"Ordered rows: the missing product is 6 x 35 / 10 = {value}")
    print("Remove DY: two assignments give targets", *split["targets"])


def transport():
    from .transport import a, b, r
    print("Case                  support      response")
    for label, result, expected in (
        ("Transported", r, ("verified", "verified")),
        ("Copied corner", _audit(a, dict(b, D=(4, 1))), ("refuted", "verified")),
        ("Stale coefficient", _audit(a, b, stale=True), ("verified", "refuted")),
        ("Sampled corners", _audit(a, b, sample=True), ("unresolved", "unresolved")),
    ):
        pair = result["support"], result["response"]
        check(pair == expected, label)
        print(f"{label:21} {pair[0]:12} {pair[1]}")


def _audit(a, b, stale=False, sample=False):
    evidence = {} if sample else dict(left_coverage="both P corners", right_coverage="both Q inputs")
    return audit(a, b, lambda p: (p[0]+p[1], p[1]), lambda q: (q[0]-q[1], q[1]),
                 lambda p: p[0], lambda q: q[0] if stale else q[0]-q[1], **evidence)


def inference():
    from .inference import out, s, x
    check(out["lower_bound"] == Q(4, 5) and out["minimum_error"] is None, "sample")
    print("Equal B, different N. Sample lower bound:", out["lower_bound"])
    exhaustive = Family("two endpoints", s, x, coverage="only the two specified cases")
    exact = compare([exhaustive])["union"]["lookup"]
    check(exact["minimum_error"] == Q(4, 5), "finite optimum")
    print("If these two cases are the whole domain, minimum error:", exact["minimum_error"])
    near = Family("sample", s, (x[0], Case("near", Q("27.175"), "21.4")))
    status = compare([near])["union"]["lookup"]["status"]
    bound = compare([near], lipschitz=(1, lambda a, b: abs(a-b)))["union"]["lookup"]["lower_bound"]
    check(status == "unresolved" and bound == Q(27, 80), "slope")
    print(f"Unequal B: {status}. Add slope limit 1: lower bound {bound}.")


def affine():
    data = read("examples/affine.json")
    a, b = (Affine(**data[key]) for key in ("left", "right"))
    for model, offset in ((a, Q(1, 8)), (b, Q(1, 6))):
        result = solve_mixed(model, model)
        check(result.status == "agree" and result.verify(model, model), "single family")
        check(result.dual == (-1, 1, 0, 1, -1) and result.intercept == offset, "contrast")
        print(f"One family: K = (-1,1,0,1,-1) dot y + {result.intercept}")
    mixed = solve_mixed(a, b)
    check(mixed.status == "disagree" and mixed.verify(a, b), "mixed families")
    y, k = a.evaluate(mixed.witness[:len(a.m)])
    other, k2 = b.evaluate(mixed.witness[len(a.m):])
    check(y == other and (k, k2) == (Q(-1, 24), 0), "substitution")
    print("Same five observations:", *y)
    print("Different K:", k, "and", k2)
    zero, one = [Affine([[0]], [c], [1]) for c in (0, 1)]
    empty = solve_mixed(zero, one)
    check(empty.status == "empty" and empty.verify(zero, one), "empty intersection")
    print("Constant predictions 0 and 1: empty intersection.")


def recoil():
    from coretmd.recoil import replay
    result = replay()
    check(result["equal_bins"] == 64, "exchange")
    print("64 identical proton-copper predictions. Proton-proton diagnostics:")
    print("       P(1)   P(1.6)    R(1)")
    for key in "ABT":
        row = result["pp"][key]
        check(abs(row["P_1"]/row["P_1_6"] - row["R_1"]) < 1e-10, "denominator")
        print(f"{key}   {row['P_1']:.5f}  {row['P_1_6']:.5f}  {row['R_1']:.5f}")
    print("Table 6, stored refit report. Each family uses its own separate fit.")
    for kind, row in read("calculations/regularity.json").items():
        print(f"{kind:12} common minus separate: {row['difference']:.5f}")


LESSONS = (component, records, pairings, transport, inference, affine, recoil)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lesson", choices=["all"] + [lesson.__name__ for lesson in LESSONS],
                        default="all", nargs="?")
    name = parser.parse_args().lesson
    for lesson in LESSONS:
        if name in ("all", lesson.__name__):
            print("\n" + lesson.__name__.upper())
            lesson()


if __name__ == "__main__":
    main()
