"""Offline numerical checks for the CPC article. Python 3.9+, standard library."""
from hashlib import sha256
from pathlib import Path
import json
import math
import os
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
CODE = "CoreTMD-0.4.1"
CODE_HASH = "8550cb3ddc78f5d2c28d6c51ff939233e7cd2dd0c005d683e3186887de23aedc"


def check(condition, what):
    if not condition:
        raise RuntimeError(what)


def verify_structure(out):
    saved = json.loads((ROOT / "structure.json").read_text(encoding="utf-8"))
    for name in ("transport_test", "summed", "charge", "gluing", "kernel", "signs", "joint", "nearby", "records"):
        check(saved[name] == out[name], "Exact comparison of "+name)
    check(len(out["flavor"]) == len(saved["flavor"]) == 3, "Flavor rows")
    for a, b in zip(saved["flavor"], out["flavor"]):
        check(a["bracket"] == b["bracket"], "second solution")
        check(a["half_span"] == b["half_span"] and
              math.isclose(a["kappa"], b["kappa"], rel_tol=1e-7), "Flavor sensitivity")
    e, ref = out["evolution"], saved["evolution"]
    check(e["subintervals"] == 512 and e["comparisons"] == 405 and
          0 <= e["max_relative_error"] < 1e-8, "Evolution")
    check(len(e["transported_at_point_one"]) == 2, "Transported interval")
    for a, b in zip(e["transported_at_point_one"], ref["transported_at_point_one"]):
        check(math.isclose(a, b, rel_tol=1e-12), "Transported endpoint")


def verify_region(out):
    ref = json.loads((ROOT / "accepted.json").read_text(encoding="utf-8"))
    check(len(out) == len(ref) == 3, "recoil resolutions")
    for item, saved in zip(out, ref):
        for key in ("subdivisions", "budget", "hundredth_grid"):
            check(item[key] == saved[key], key)
        compare_numbers(item['unconditional'], saved['unconditional'])
        compare_numbers(item["gaussian"], saved["gaussian"])
        for label, t in (("nearby", .99), ("endpoints", 1.0)):
            row = item["gaussian"][label]
            d = t*(1-t)*math.sqrt(item["quadratic"])
            a, b, c = item["controls"]
            if label == "nearby":
                gap = item["nearby"][1]
            else:
                gap = abs(a-c)
            risk = gap * (1-math.erf(d/math.sqrt(8))) / 2
            check(row["t"] == t and math.isclose(row["distance"], d, abs_tol=1e-14)
                  and math.isclose(row["lower_bound_R"], risk, abs_tol=1e-14),
                  "Gaussian two-point bound")
            if item["subdivisions"] == 40:
                down = math.floor(10000*risk)/10000
                check(down == (.0148 if label == "nearby" else .0192),
                      "Section 7.3 reported lower bound")
                print(f"Section 7.3, Gaussian R(1), t=0 vs {t:g}: d={d:.8f}, "
                      f"gap={gap:.8f}, lower bound={risk:.8f} ({down:.4f} rounded down)",
                      flush=True)
        check(len(item["nearby"]) == 3, "nearby spectra")
        for x, y in zip(item["nearby"], saved["nearby"]):
            check(math.isclose(x, y, rel_tol=1e-8, abs_tol=1e-11), "nearby spectra")
        check(item["cutoff_bracket_width"] <= 2**-53, "cutoff bracket")
        def values(row):
            return [row[key] for key in ("linear", "quadratic", "base", "cutoff",
                                             "singular_at_cut", "branch_gap")] + (
                row["controls"] + row["ranges"]["A"] + row["ranges"]["B"])
        actual, expected = values(item), values(saved)
        check(len(actual) == len(expected) == 13, "acceptance table")
        for x, y in zip(actual, expected):
            check(math.isclose(x, y, rel_tol=1e-8, abs_tol=1e-11), "recoil intervals")


def verify_diagnostics(out, name='diagnostics'):
    ref = json.loads((ROOT / (name+'.json')).read_text(encoding='utf-8'))
    compare_numbers(out, ref)


def compare_numbers(out, ref):
    def verify(x, y):
        if isinstance(y, list):
            check(len(x) == len(y), "diagnostic length")
            for a, b in zip(x, y):
                verify(a, b)
        elif isinstance(y, dict):
            check(x.keys() == y.keys(), "diagnostic fields")
            for key in y:
                verify(x[key], y[key])
        elif isinstance(y, float):
            check(math.isclose(x, y, rel_tol=1e-8, abs_tol=1e-12), "diagnostic value")
        else:
            check(x == y, "rank or grid")
    verify(out, ref)


def report_profiles(run, src):
    out = json.loads(run("-m", "coretmd", "profile"))
    compare_numbers(out, json.loads((src / "expected" / "profile.json").read_text()))
    for label, p in out["ART23"].items():
        med = ", ".join(f"{p['median_by_b'][b]:.1%}" for b in ("0.5", "1", "2"))
        if label == "NNPDF":
            label = "NNPDF3.1"
        print(f"ART23 {label}, x=0.1: median errors at b=0.5,1,2: {med}")
        print(f"  b=1: row 0 {p['row_zero']:.2%}, above 10% "
              f"{p['above_10_percent']}/{p['members']}, u larger in {p['up_profile_larger']}")
        if label == "MSHT20":
            print(f"  row 0 with d2 set to u2: {p['row_zero_with_d2_equal_u2']:.2%}")
    for p in out["free_normalization"]:
        # As in the paper, round the guaranteed percentage down.
        bound = math.floor(10000*p['lower_bound'])/10000
        print(f"Eq. (27), {p['first']} to {p['second']}: shift {p['shift']:.4f}, "
              f"lower bound {bound:.2%}, fixed shape {p['fixed_shape_error']:.1%}")
    k = out["MAP22"]
    check(k["max_abs_contrast"] < 1e-14, "Quadratic contrast")
    print(f"MAP22, {k['members']} members, marginal SDs:", *(f"{v:.4f}" for v in k["sd"]))
    print(f"  joint contrast SD {k['joint_sd']:.4f}, independent SD {k['independent_sd']:.4f}")
    for name in ("assemble", "closure", "transport", "inference", "rates"):
        run(str(src / "walkthroughs" / (name+".py")))
    signs = run(str(src / "walkthroughs" / "core_actions.py")).decode("ascii").split()
    check(signs == "64 8 16 2 4 8".split(), "Component sign counts")
    print("Sign actions: whole, up, fixing first radius:", *signs[:3])
    print("Actions visible with one, two and three occupied radii:", *signs[3:])
    print("Parameter comparisons and six Python listings passed.", flush=True)


def main():
    check(sys.version_info >= (3, 9), "Requires Python 3.9 or later")
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ", 1)
        check(sha256((ROOT/name).read_bytes()).hexdigest() == digest, name)
    archive = ROOT / (CODE+".zip")
    check(sha256(archive.read_bytes()).hexdigest() == CODE_HASH, "Software revision")
    with tempfile.TemporaryDirectory(prefix="CoreTMD-") as temp:
        with zipfile.ZipFile(archive) as z:
            z.extractall(temp)
        src = Path(temp) / CODE
        env = dict(os.environ, PYTHONPATH=str(src), PYTHONDONTWRITEBYTECODE="1",
                   PYTHONUTF8="1")
        def run(*args, data=None):
            return subprocess.run([sys.executable, "-BS", *args], cwd=src, env=env,
                                  input=data, stdout=subprocess.PIPE, check=True).stdout
        run("-m", "unittest", "discover", "-s", "tests")
        report_profiles(run, src)
        kinematics = json.loads(run(str(ROOT / "kinematics.py")))
        compare_numbers(kinematics, json.loads((ROOT / "kinematics.json").read_text()))
        y = kinematics["y_ep"]
        print(f"SIDIS: Q = {kinematics['Q_S_GeV']:.1f} GeV at x=0.1, "
              f"y = {y['28.6']:.2f} or {y['140.7']:.3f}", flush=True)
        for name in ("products", "pairing", "normalization", "structure", "resolution", "accepted", "diagnostics", "regularity"):
            out = json.loads(run(str(ROOT / (name+".py"))))
            if name == "structure":
                verify_structure(out)
            elif name == "accepted":
                verify_region(out)
            elif name == 'regularity':
                verify_diagnostics(out, name)
            elif name == "diagnostics":
                verify_diagnostics(out)
                figure = run(str(ROOT / "diagnostics.py"), "--figure",
                             data=json.dumps(out).encode("ascii"))
                check(figure.decode("utf-8").splitlines() == (ROOT / "profiles.tex").read_text(
                      encoding="utf-8").splitlines(), "Profile plot")
            else:
                expected = json.loads((ROOT / (name+".json")).read_text(encoding="utf-8"))
                check(out == expected, name)
            print(name, "passed")
        for steps, gap in ((40, .080019), (80, .079995), (160, .079991)):
            raw = run("-m", "coretmd", "recoil", "--subdivisions", str(steps))
            replay = json.loads(raw)
            check(replay["equal_bins"] == 64, "Profile exchange")
            check(replay["best_P"]["margin"] == .6 and replay["conditional_denominator_GeV"] == 1.6,
                  "Cumulative cut and conditional window")
            check(replay["best"] == {"Gaussian": 1, "neural": .4, "margin": .8},
                  "Selected cuts")
            check(abs(replay["cuts"][3]["neural"] - gap) < 5.1e-7, "Rounded recoil gap")
            if steps == 40:
                plot = run(str(ROOT / "figure.py"), data=raw).decode("utf-8")
                check(plot.splitlines() == (ROOT / "plot.tex").read_text(
                      encoding="utf-8").splitlines(), "Recoil plot")
            print("Recoil", steps, "subdivisions passed")
    print("All checks passed. Wall-clock timings are machine dependent.")


if __name__ == "__main__":
    main()
