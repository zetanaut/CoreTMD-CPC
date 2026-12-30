"""Tests of the CSV walkthrough, separate from the archived CoreTMD suite."""
import json
from io import StringIO
from pathlib import Path
import unittest

from .replicas import analyze

HERE = Path(__file__).resolve().parent
PLAN = json.loads((HERE / "pions.json").read_text(encoding="utf-8"))
ROWS = (HERE / "pions.csv").read_text(encoding="utf-8")


class TestSample(unittest.TestCase):
    def test_original_and_pooled(self):
        result = analyze(PLAN, StringIO(ROWS))
        self.assertEqual(result["pooled"]["status"], "refuted")
        self.assertEqual(str(result["pooled"]["lower_bound"]), "4/5")
        self.assertIsNone(result["pooled"]["minimum_error"])
        self.assertEqual({p["case"] for p in result["pooled"]["pair"]}, {"left", "right"})
        for single in result["families"].values():
            self.assertEqual(single["status"], "unresolved")

    def test_other_measurement(self):
        data = "family,member,B,N,Z\na,x,27.7,20.2,1\na,y,277/10,21.8,2\n"
        self.assertEqual(analyze(PLAN, StringIO(data))["pooled"]["status"], "refuted")
        plan = dict(PLAN, observation_columns=["B", "Z"])
        self.assertEqual(analyze(plan, StringIO(data))["pooled"]["status"], "unresolved")

    def test_reject_bad_rows(self):
        for data in [ROWS.replace("27.7", "1/0"), ROWS.replace(",B,", ",N,"),
                     ROWS.replace(",N", ",Q"), ROWS.replace("20.2", ""),
                     ROWS + "negative,left,1,2\n", "family,member,B,N\n"]:
            with self.subTest(data=data), self.assertRaises(ValueError):
                analyze(PLAN, StringIO(data))

    def test_target_leak(self):
        with self.assertRaises(ValueError):
            analyze(dict(PLAN, observation_columns=["B", "N"]), StringIO(ROWS))
