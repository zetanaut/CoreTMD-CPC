from fractions import Fraction as F
from math import cosh
import unittest

from coretmd.diagnostics import profile_test, controls_extra
from coretmd.pions import reading, pions
from coretmd.recoil import replay


class Diagnostics(unittest.TestCase):
    def test_split(self):
        at = controls_extra()["split"]
        self.assertEqual(at["common"], (6, 6))
        self.assertEqual(at["doubled_A"], (6, 3))
        self.assertEqual(at["doubled_both"], (6, 6))
        self.assertEqual(at["zero"], (0, 0))

    def test_order_and_merging(self):
        demo = controls_extra()
        self.assertEqual(demo["coefficients"]["product"], [1, 10, 31, 30])
        self.assertEqual(demo["coefficients"]["doubled_hard"][1], 12)
        self.assertEqual(demo["merged"], [F(1, 5), F(3, 20)])

    def test_three_point_profile(self):
        result = profile_test()
        r = result["minimax"]
        self.assertAlmostEqual(r, 0.00813481405734, places=12)
        self.assertAlmostEqual(result["fixed_ends_error"], .016403, places=5)
        a, b = result["parameters"]
        for x, y, sign in zip(result["x"], result["required"], (-1, 1, -1)):
            self.assertAlmostEqual(1/(y*cosh(4*((1-x)*a+x*b)))-1, sign*r, places=12)

    def test_contract_every_plotted_node(self):
        for i in range(-49, 50):
            t = F(i, 245)
            row = reading(t)
            self.assertEqual(row["positive"], (25, 33))
            self.assertEqual(row["pair"], 27 + F(35, 2)*t*t)
            self.assertEqual(row["negative"], 21+4*t)

    def test_branch_vs_union(self):
        result = pions(["-1/5", 0, "1/5"], "1/4", exhaustive=True)
        lookup = result["negative_from_pair"]
        for branch in ("left", "right"):
            self.assertEqual(lookup[branch]["minimum_error"], 0)
        self.assertEqual(lookup["union"]["minimum_error"], F(4, 5))
        self.assertEqual(result["signed_from_pair"]["union"]["minimum_error"], F(1, 5))
        self.assertEqual(result["signed_from_negative"]["union"]["minimum_error"], 0)

    def test_stability(self):
        ends = ["-1/5", 0, "1/5"]
        for nodes, error in [(ends, F(1, 80)), (ends+["-4/35","4/35"], F(1, 35))]:
            result = pions(nodes, "1/4", exhaustive=True)
            self.assertEqual(result["magnitude_from_pair"]["union"]["minimum_error"], error)
            self.assertEqual(result["magnitude_from_negative"]["union"]["minimum_error"], 0)
            sample = pions(nodes, "1/4")
            for key in ("magnitude_from_pair", "magnitude_from_negative"):
                self.assertIsNone(sample[key]["union"]["minimum_error"])
            self.assertEqual(sample["magnitude_from_pair"]["union"]["lower_bound"], error)
            self.assertEqual(sample["magnitude_from_negative"]["union"]["status"], "unresolved")

    def test_input_checks(self):
        for nodes in ([], [0], [-1, 1], [-0.1, 0.2]):
            self.assertRaises(TypeError if nodes and isinstance(nodes[0], float) else ValueError,
                              pions, nodes, "1/4")
        self.assertRaises(ValueError, pions, ["-1/5", "1/5"], 0, exhaustive="true")

    def test_tied_replay(self):
        result = replay()
        self.assertAlmostEqual(result["chi2_tied"], 58.8564528443)
        self.assertAlmostEqual(result["tied_at_one"], .56237835691)
        for mode, field in (("neural", "residual"), ("tied", "tied_residual")):
            self.assertAlmostEqual(sum(d[field]**2 for d in result["predictions"]),
                                   result["chi2_"+mode])
        self.assertEqual([sum(d["mass"]==i for d in result["predictions"]) for i in range(5)],
                         [10,11,13,15,15])
