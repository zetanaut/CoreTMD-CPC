"""Independent checks of the finite comparisons in Section 5."""
from math import cosh, log, tanh
from unittest import TestCase

from coretmd.profiles import kernel_contrast, ordered_terms, shape_bound, sharing_reports


class Profiles(TestCase):
    def test_common_multiplier(self):
        for row in ordered_terms():
            h = row["required"]
            for a in (1e-4, 1, 9.5):
                self.assertAlmostEqual(shape_bound([a*x for x in h]), row["lower_bound"])
            self.assertLess(row["lower_bound"], row["fixed_shape_error"])
        self.assertEqual(shape_bound([1, 2, 1]), 0)
        self.assertAlmostEqual(shape_bound([1, 1, 8]), tanh(log(2)/2))
        for invalid in ([1, 0, 2], [1, -1, 2], [1, 2], [1, float("nan"), 2]):
            with self.assertRaises(ValueError):
                shape_bound(invalid)

    def test_members_and_central_values(self):
        results = sharing_reports()
        for name, total, count in [("MSHT20", 1000, 952), ("NNPDF", 300, 241)]:
            row = results[name]
            self.assertEqual((row["members"], row["above_10_percent"]), (total, count))
        self.assertAlmostEqual(results["NNPDF"]["row_zero"], .00841216, places=7)
        self.assertEqual(results["NNPDF"]["up_profile_larger"], 140)
        u = 1 / cosh(.9*.874245+.1*.913883)
        d = 1 / cosh(.9*.991563+.1*.913883)
        best = 2*u*d/(u+d)
        self.assertAlmostEqual(results["MSHT20"]["row_zero_with_d2_equal_u2"],
                               max(abs(best/u-1), abs(best/d-1)))

    def test_fitted_shifts(self):
        a, b = ordered_terms()
        for row, first, bound, err in ((a, 288, .00313277, .08990723),
                                       (b, 517, .01271895, .22445945)):
            self.assertEqual((row["first"], row["second"]), (first, first+1))
            self.assertAlmostEqual(row["lower_bound"], bound, places=7)
            self.assertAlmostEqual(row["fixed_shape_error"], err, places=7)

    def test_joint_quadratic(self):
        report = kernel_contrast()
        self.assertEqual(report["members"], 250)
        self.assertEqual(100*25**2, 54*21**2+46*29**2)
        self.assertLess(report["max_abs_contrast"], 1e-14)
        self.assertAlmostEqual(report["independent_sd"], .0162, places=4)
