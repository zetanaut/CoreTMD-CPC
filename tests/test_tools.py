import itertools
import json
import unittest
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path

from coretmd import Case, Family, Scope, Region, compare, refine, study, two_scales
from coretmd.assembly import Slot, Value, Plan, compatible_residuals, contract, pion_node
from coretmd.component import example, bind, MatchedPT
from coretmd.__main__ import controls, unique


ROOT = Path(__file__).resolve().parents[1]


class Transport(unittest.TestCase):
    def test_chart(self):
        x = {str(k): (f, a) for k, (f, a, n) in enumerate(
            itertools.product(range(3), ("1/2", 1), range(2)))}
        r = two_scales(x)
        self.assertEqual(r["counts"], {"low": [3, 5], "high": [4, 5]})
        self.assertEqual(r["decoder"]["low"], [0, 1, 1, 2, 2])
        self.assertEqual(r["decoder"]["high"], [0, F(1, 2), 1, 1, 2])
        self.assertEqual(r["routes"]["down"]["target"], "low")
        self.assertEqual(r["witness"]["low"]["word"], ["up"])
        self.assertEqual(r["witness"]["high"]["word"], ["down"])
        self.assertEqual(len(set(r["classes"]["low"][str(i)] for i in range(4))), 1)
        self.assertRaises(ValueError, two_scales, {"x": (1, 0)})

    def test_multistep_witness_and_loop(self):
        move = dict(source="P", target="P", map=dict(x="y", y="z", z="w", w="x"))
        r = refine({"P": dict(x=0, y=0, z=0, w=1)}, {"go": move})
        self.assertEqual(r["counts"]["P"], [2, 4])
        self.assertEqual(r["witness"]["P"]["word"], ["go", "go"])
        self.assertEqual(r["transport"]["go"], [1, 2, 3, 0])

    def test_exhaustive_single_generator(self):
        states = "abc"
        for output in itertools.product((0, 1), repeat=3):
            for mapping in itertools.product(states, repeat=3):
                readings = dict(zip(states, output))
                action = dict(zip(states, mapping))
                r = refine({"P": readings}, {"g": dict(source="P", target="P", map=action)})
                def trajectory(s):
                    y = []
                    # At most nine pairs before a pair has repeated.
                    for _ in range(10):
                        y.append(readings[s])
                        s = action[s]
                    return y
                for u, v in itertools.combinations(states, 2):
                    self.assertEqual(r["classes"]["P"][u] == r["classes"]["P"][v],
                                     trajectory(u) == trajectory(v))

    def test_totality_and_inverse(self):
        nodes = {"P": {"x": 0, "y": 1}}
        for bad in ({"x": "x"}, {"x": "x", "y": "z"}, {"x": "x", "y": "x"}):
            move = dict(source="P", target="P", map=bad, inverse="go")
            self.assertRaises(ValueError, refine, nodes, {"go": move})


class Assembly(unittest.TestCase):
    def test_scalar_sign(self):
        for proj, sign in (("f1", 1), ("f1Tperp", -1)):
            p = example(proj)
            self.assertEqual(bind(p.past, p.future, pt=p), sign)
            self.assertEqual(bind(p.future, p.past, pt=p), sign)
            self.assertRaises(ValueError, bind, p.future, p.past)
            self.assertRaises(ValueError, MatchedPT, p.past, replace(p.future, zeta=9), "PT")
            self.assertRaises(ValueError, MatchedPT, p.past, p.future, "")

    def test_slot(self):
        s = Slot("f", "x", "PDF", "LO", "E", "1")
        p = Plan(s, 2, 3)
        full = p.assemble(Value(s, "1/2"))
        self.assertEqual(full.value, 3)
        self.assertRaises(ValueError, p.assemble, full)
        for attr in ("collinear", "matching", "coordinate", "component", "joint", "evolution"):
            self.assertRaises(ValueError, p.assemble, Value(replace(s, **{attr: "changed"}), 3))

    def test_joint(self):
        self.assertEqual(controls()["per_node"], [["2"], ["1"]])
        self.assertEqual(controls()["common"], [])
        s = Slot("f", "x", "PDF", "LO", "E", "1")
        candidates = [Value(s, 2)]
        for y, B, expected in [(4, 2, ["1"]), (3, 0, []), (0, 0, ["1"])]:
            self.assertEqual(compatible_residuals([Value(replace(s, role="full"), y)],
                                                  [(Plan(s, 1, B), candidates)]), expected)

    def test_hard_and_jacobian(self):
        self.assertEqual(controls()["measures"], [(F(1, 2), 4)]*2)
        self.assertEqual(controls()["hard"], [60, 60])
        for x in (False, True):
            self.assertRaises(ValueError, contract, 2, 3, 5, absorbed=x, external=x)
        for z in (0, "3/2"):
            self.assertRaises(ValueError, pion_node, z, 1, 1, convention="D")


class Recovery(unittest.TestCase):
    def setUp(self):
        self.s = Scope("DY", "frame", "LO", "same", "rate", "target")
        self.x = Family("a", self.s, (Case("x", 1, 1), Case("y", 2, 4)), "two rows")
        self.y = Family("b", self.s, (Case("z", 2, 2),), "one row")

    def test_union(self):
        rows = [self.x, self.y]
        report = compare(rows, error=1)
        self.assertEqual(report["union"]["lookup"]["minimum_error"], 1)
        self.assertEqual(report["union"]["lookup"]["rule"][1]["answer"], 3)
        report = compare(rows, key=("label", lambda n, c: (n, c.reading)))
        self.assertEqual(report["union"]["lookup"]["minimum_error"], 0)

    def test_sample(self):
        f = replace(self.x, coverage=None)
        self.assertEqual(compare([f])["union"]["lookup"]["status"], "unresolved")
        result = compare([f, self.y])["union"]["lookup"]
        self.assertIsNone(result["minimum_error"])
        self.assertEqual((result["status"], result["lower_bound"]), ("refuted", 1))

    def test_region(self):
        z = compare([self.x, self.y], region=Region("none", lambda y: y < 1))["union"]
        self.assertEqual(z["region"]["status"], "empty")
        self.assertIsNone(z["region"]["width"])
        self.assertEqual(z["lookup"]["minimum_error"], 1)
        self.assertEqual(compare([replace(self.x, cases=())])["union"]["lookup"]["status"], "vacuous")

    def test_metric(self):
        result = compare([self.x], error=1, lipschitz=(1, lambda x, y: abs(x-y)))
        rule = result["union"]["lookup"]
        self.assertEqual(rule["minimum_error"], 1)
        self.assertEqual([r["answer"] for r in rule["rule"]], [2, 3])
        self.assertRaises(ValueError, compare, [self.x], lipschitz=(1, lambda x, y: 0))

    def test_unaligned(self):
        other = replace(self.y, scope=replace(self.s, accuracy="NLO"))
        self.assertEqual(compare([self.x, other])["union"]["scope_mismatch"], ["accuracy"])

    def test_exact(self):
        for bad in (False, 1.0, float("nan")):
            self.assertRaises(TypeError, Case, "y", bad, 1)
            self.assertRaises(TypeError, Case, "x", 1, bad)
        self.assertRaises(ValueError, unique, [("a", 1), ("a", 2)])

    def test_partner_file(self):
        data = json.loads((ROOT/"examples"/"partners.json").read_text())
        x = study(**data)
        self.assertEqual(x["original"]["union"]["lookup"]["minimum_error"], 1)
        self.assertEqual(x["augmented"]["union"]["lookup"]["minimum_error"], 0)
        for spec in data["families"].values():
            del spec["coverage"]
        self.assertIn("coverage", x["inputs"]["partner 1"])
        self.assertEqual(study(**data)["augmented"]["union"]["lookup"]["status"], "unresolved")
