from fractions import Fraction as F
from itertools import product
import unittest

from coretmd import audit, catalogue, branches, numerators, sharing, shear, spin
from coretmd.transport import kernel_moment


class Scheme(unittest.TestCase):
    def test_kernel(self):
        self.assertEqual([kernel_moment(n) for n in (1, 2, 4)], [-5, 0, 1])
        self.assertRaises(ValueError, kernel_moment, 0)

    def test_two_failures(self):
        report = shear((2, 4), (0, 1), "0.1", "3.6")
        self.assertEqual(report["transported"]["distinct"], [231, 231])
        self.assertEqual(report["transported"]["support"], "verified")
        self.assertEqual(report["transported"]["response"], "verified")
        self.assertEqual(report["reset"]["support"], "refuted")
        self.assertEqual(report["reset"]["response"], "verified")
        self.assertEqual(report["reset"]["absent_on_left"]["count"], 55)
        self.assertEqual(report["reset"]["absent_on_right"]["count"], 55)
        self.assertEqual(report["reset"]["pairs_checked"], 286)
        self.assertEqual(report["stale_coefficient"]["support"], "verified")
        self.assertEqual(report["stale_coefficient"]["response_conflicts"]["count"], 210)
        self.assertEqual(report["slice"]["reset"], [0, F(2, 5)])

    def test_slice_independent_of_nodes(self):
        self.assertEqual(shear((2, 4), (0, 1), 1, "3.63")["slice"]["reset"], [0, F(37, 100)])
        self.assertEqual(shear((2, 4), (0, 1), 1, 4)["slice"]["reset"], [0, 0])
        self.assertIsNone(shear((2, 4), (1, 2), 1, 4)["slice"]["reset"])
        self.assertRaises(ValueError, shear, (2, 4), (0, 1), "0.3", 3)

    def test_nonzero_lower_bound(self):
        report = shear((2, 4), (1, 2), 1, 3)
        values = {x: reset for x, old, reset in report["boundary"]}
        self.assertEqual(values[1], [1, 2])
        self.assertEqual(values[3], [1, 1])
        self.assertRaises(ValueError, shear, "24", "01", 1, 3)
        self.assertRaises(ValueError, sharing, {"u": "21"})
        self.assertRaises(ValueError, sharing, {"u": {"1": 2, "2": 3}})

    def test_duplicate_parameters(self):
        f = lambda a: -a
        r = audit({"a": 1, "b": 1}, {"u": -1}, f, f, abs, abs,
                  left_coverage="both", right_coverage="singleton")
        self.assertEqual(r["distinct"], [1, 1])
        self.assertEqual(r["support"], "verified")

    def test_no_false_exclusion(self):
        f = lambda a: a
        for l, r, expected in [(None, None, "unresolved"), ("all", None, "unresolved"),
                               (None, "all", "refuted")]:
            z = audit({"x": 1}, {}, f, f, f, f, left_coverage=l, right_coverage=r)
            self.assertEqual(z["support"], expected)
        z = audit({}, {}, f, f, f, f, left_coverage="empty", right_coverage="empty")
        self.assertEqual(z["response"], "vacuous")
        self.assertEqual(audit({"x": 1}, {"y": 1}, f, f, f, lambda x: -x)["response"], "refuted")

    def test_roundtrip_and_exact(self):
        f = lambda a: a
        self.assertRaises(ValueError, audit, {"x": 1}, {}, lambda x: 2*x, f, f, f)
        self.assertRaises(TypeError, audit, {}, {"x": 2.}, f, f, f, f)


class Constraints(unittest.TestCase):
    def test_principal_and_witness(self):
        sample = {"x": 1, "y": 2, "z": -1}
        tests = {"positive": lambda x: x > 0, "large": lambda x: x > 5}
        record = catalogue(sample, ["x"], tests, coverage="three numbers")
        self.assertEqual(record["principal_ids"], ["x", "y"])
        self.assertEqual(record["common"], ["positive"])
        self.assertEqual(record["findings"]["positive"]["ambient_counterexample"], "z")
        self.assertEqual(record["findings"]["large"]["status"], "refuted")

    def test_partial(self):
        tests = {"p": lambda x: x > 0}
        record = catalogue({"x": 1}, ["x"], tests)
        self.assertIsNone(record["principal_ids"])
        self.assertEqual(record["findings"]["p"]["status"], "unresolved")
        self.assertRaises(ValueError, catalogue, {}, ["x"], tests)
        self.assertRaises(TypeError, catalogue, {"x": 1}, ["x"], {"p": lambda x: x})

    def test_spin_restrictions(self):
        r = spin(2, -1, 3, -2, 2)
        self.assertEqual(r["both"]["catalogue"]["common"], ["u positive", "d bounded"])
        self.assertEqual(r["positive_u"]["catalogue"]["principal_ids"], ["++", "-+"])
        self.assertEqual(r["unconstrained"]["catalogue"]["common"], [])
        with self.assertRaisesRegex(ValueError, r"4u\+d, 4u-d"):
            branches(1, 0, 0, 0)


class Polarized(unittest.TestCase):
    def test_distinct_cuts(self):
        r = spin(2, -1, 3, -2, 2)
        self.assertEqual(r["key"], (26, -19, 13, -12))
        self.assertEqual(r["positive_u"]["targets"], [F(1, 4), 2])
        self.assertEqual(r["bounded_d"]["targets"], [-2, 2])
        self.assertEqual(r["both"]["targets"], [2])
        self.assertEqual(r["positive_u"]["minimum_error"], F(7, 8))

    def test_neutron(self):
        n = spin(2, -1, 3, -2, 2)["neutron_pi_plus"]
        self.assertEqual(n, {"++": -16, "--": -16, "-+": F(-259, 4), "+-": F(-259, 4)})

    def test_zero_and_free(self):
        for f, r in ((1, 1), (-1, 1), (0, 0)):
            self.assertRaises(ValueError, branches, 1, 1, f, r)
        self.assertRaises(ValueError, spin, 1, 0, 1, 2, -1)
        self.assertEqual(spin(0, 0, 2, 1, 0)["positive_u"]["feasible"], "empty")
        self.assertIsNone(spin(2, -1, 3, -2, 0)["both"]["minimum_error"])

    def test_all_integer_seeds(self):
        for row in product(range(-2, 3), repeat=4):
            if abs(row[2]) == abs(row[3]):
                continue
            solutions = set(branches(*row).values())
            self.assertEqual(len(solutions), 4)
            self.assertIn(row, solutions)
            for v in solutions:
                self.assertEqual(numerators(*v), numerators(*row))
                self.assertEqual(solutions, set(branches(*v).values()))


class Sharing(unittest.TestCase):
    def test_shared_residual(self):
        self.assertEqual(sharing({"u": (2, 2), "d": (1, 1)})["minimum_error"], 0)
        r = sharing({"u": (2, 1), "d": (1, 1)})
        self.assertEqual((r["minimum_error"], r["witness"]), (F(1, 2), F(3, 2)))

    def test_zeros_and_signs(self):
        self.assertEqual(sharing({"x": (2, 0)})["optimum"], [None, None])
        self.assertEqual(sharing({"x": (2, 0), "y": (4, -2)})["optimum"], [-3, -1])
        self.assertEqual(sharing({"x": (4, -2)})["witness"], -2)
        self.assertRaises(ValueError, sharing, {})

    def test_three_channels(self):
        for f, g, h in product(range(-2, 3), repeat=3):
            data = {"x": (f, 1), "y": (g, -2), "z": (h, 2)}
            r = sharing(data)
            # All pair breakpoints have denominators dividing 12.
            brute = min(max(abs(v-c*F(k, 12)) for v, c in data.values()) for k in range(-24, 25))
            self.assertEqual(r["minimum_error"], brute)
