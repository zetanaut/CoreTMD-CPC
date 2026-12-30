"""Regression tests for mixed affine certificates."""
from dataclasses import replace
from fractions import Fraction as F
import json
from pathlib import Path
import subprocess
import sys
import unittest

from coretmd import Affine, solve_mixed

ROOT = Path(__file__).resolve().parents[1]


class AffineTests(unittest.TestCase):
    def compare(self, a, b, status):
        result = solve_mixed(a, b)
        self.assertEqual(result.status, status)
        self.assertTrue(result.verify(a, b))
        if status == 'disagree':
            k = len(a.m)
            y, x = a.evaluate(result.witness[:k])
            u, v = b.evaluate(result.witness[k:])
            self.assertEqual(y, u)
            self.assertNotEqual(x, v)
        return result

    def test_log_kernel(self):
        plans = json.loads((ROOT/'examples'/'affine.json').read_text())
        i, j = (Affine(**plans[k]) for k in ('left', 'right'))
        for p in i, j:
            r = self.compare(p, p, 'agree')
            self.assertEqual(r.dual, (-1, 1, 0, 1, -1))
            self.assertEqual(r.intercept, p.b[-1])
        r = self.compare(i, j, 'disagree')
        self.assertEqual(r.witness[2]-r.witness[7], F(-1, 24))
        # Free the ratio by adding one more nuisance coordinate.
        p = Affine([v+(int(t == 4),) for t, v in enumerate(i.B)], i.b, i.m+(0,))
        self.compare(p, p, 'disagree')

    def test_mismatched_parameter_spaces_and_partial_overlap(self):
        # The two images are crossing lines. Targets agree on the intersection.
        a = Affine([[2], [0]], [0, 3], [1])
        b = Affine([[0, 0], [1, 0]], [4, 0], [1, 0], -1)
        r = self.compare(a, b, 'agree')
        self.assertEqual(r.dual, (F(1, 2), 1))
        self.assertEqual(r.intercept, -3)
        self.compare(a, replace(b, c=0), 'disagree')

    def test_agreement_at_one_point_is_insufficient(self):
        a = Affine([[1]], [0], [2])
        r = self.compare(a, replace(a, m=[3]), 'disagree')
        self.assertEqual(r.origin, (0, 0))
        self.assertNotEqual(r.witness, r.origin)

    def test_dependent_rows(self):
        a = Affine([[0], [2], [4]], [0, -1, -2], [3], '1/5')
        self.compare(a, a, 'agree')
        b = replace(a, b=[0, 0, 1])
        r = self.compare(a, b, 'empty')
        self.assertFalse(replace(r, dual=a.b).verify(a, b))

    def test_unobservable_coordinate(self):
        a = Affine([[0, 1]], [0], [1, 0])
        r = self.compare(a, a, 'disagree')
        self.assertFalse(replace(r, witness=r.origin).verify(a, a))

    def test_empty_matrices(self):
        a = Affine([], [], [], 7)
        self.compare(a, a, 'agree')
        self.compare(a, Affine([], [], [1], 7), 'disagree')
        b = Affine([[]], [2], [], 8)
        self.compare(b, replace(b, b=[3]), 'empty')
        self.compare(b, b, 'agree')
        self.compare(b, replace(b, c=7), 'disagree')

    def test_verifier_rejects_false_proof(self):
        a = Affine([['3/7']], [-9], [2])
        r = self.compare(a, a, 'agree')
        for bad in (replace(r, G=((F(0),),)*2), replace(r, origin=(F(1), F(2))),
                    replace(r, dual=(F(5),)), replace(r, intercept=F(0)),
                    replace(r, status='empty')):
            self.assertFalse(bad.verify(a, a))

    def test_invalid_input(self):
        for value in (1.0, False, None):
            self.assertRaises(TypeError, Affine, [[value]], [0], [1])
        self.assertRaises(ValueError, Affine, [[0]], [0], [])
        self.assertRaises(ValueError, Affine, [[0]], [], [0])
        self.assertRaises(ValueError, solve_mixed, Affine([], [], []), Affine([[]], [0], []))

    def test_command(self):
        got = subprocess.check_output([sys.executable, '-BS', '-m', 'coretmd', 'affine',
                                       'examples/affine.json'], cwd=ROOT)
        self.assertEqual(json.loads(got), json.loads((ROOT/'expected'/'affine.json').read_text()))
