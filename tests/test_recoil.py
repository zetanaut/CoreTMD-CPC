import json
import subprocess
import sys
import unittest
from dataclasses import replace
from pathlib import Path

from coretmd import recoil as r

ROOT = Path(__file__).resolve().parents[1]


class Replay(unittest.TestCase):
    def test_exchanged(self):
        x = r.replay()
        self.assertEqual(x["equal_bins"], 64)
        self.assertAlmostEqual(x["chi2_neural"], 38.705209, 5)
        self.assertAlmostEqual(x["chi2_gaussian"], 86.058856, 5)
        self.assertAlmostEqual(x["lower_bound"], .01923385728, 8)
        self.assertIsNone(x["network_minimum_error"])
        self.assertEqual(x["best"], {"Gaussian": 1., "neural": .4, "margin": .8})
        self.assertEqual(x["separates_at_002"], [.6, .8])
        for i, gap in zip((1, 3, 4), (.14299463, .08001870, .03846771)):
            self.assertAlmostEqual(x["cuts"][i]["neural"], gap, 7)

    def test_two_targets(self):
        x = r.replay()
        self.assertEqual(x["conditional_denominator_GeV"], 1.6)
        self.assertEqual(x["best_P"], {"Gaussian": 1.2, "neural": .4, "margin": .6})
        for pair in x["pp"].values():
            self.assertAlmostEqual(pair["P_1"]/pair["P_1_6"], pair["R_1"])
        self.assertAlmostEqual(x["pp"]["T"]["R_1"], x["tied_at_one"])
        self.assertAlmostEqual(x["cuts"][4]["neural_P"], .00162480979)
        self.assertAlmostEqual(x["cuts"][4]["neural"], .038467715)

    def test_reject_swap_of_objects(self):
        rows, theta = r._read("e605_bins.csv", r.BINS), r._read("n1_weights.csv", r.WEIGHTS)[0]
        op = r.plan(8)
        p = r.Shape("p", "A", r.profile(theta[5:30], op[0]))
        cu = r.Shape("Cu", "A", r.profile(theta[30:], op[0]))
        for a, b in ((cu, p), (p, replace(cu, joint="B")),
                     (p, replace(cu, knots=tuple(2*x for x in cu.knots)))):
            self.assertRaises(ValueError, r.prediction, rows, op, theta[:5], a, b)

    def test_archive_examples(self):
        def check(actual, expected):
            if isinstance(expected, dict):
                self.assertEqual(actual.keys(), expected.keys())
                for k in expected:
                    check(actual[k], expected[k])
            elif isinstance(expected, list):
                self.assertEqual(len(actual), len(expected))
                for x, y in zip(actual, expected):
                    check(x, y)
            elif isinstance(expected, float):
                self.assertAlmostEqual(actual, expected, delta=1e-8*max(1, abs(expected)))
            else:
                self.assertEqual(actual, expected)
        for name in ["charts", "controls", "profile", "pions", "study", "recoil", "scheme", "spin", "sharing"]:
            file = "partners" if name == "study" else name
            extra = [f"examples/{file}.json"] if name in ("study", "spin", "sharing", "scheme", "pions") else []
            raw = subprocess.check_output([sys.executable, "-BS", "-m", "coretmd", name]+extra, cwd=ROOT)
            report = json.loads(raw)
            if name == "profile":
                self.assertEqual(set(report), {"ART23", "MAP22", "free_normalization"})
                for pair in report["free_normalization"]:
                    self.assertLessEqual(pair["lower_bound"], pair["fixed_shape_error"])
            check(report, json.loads((ROOT/"expected"/(name+".json")).read_text()))
