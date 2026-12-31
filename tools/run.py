"""Run one unmodified article script against the checkout or compare both plot sources."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CALC = ROOT / "calculations"
SCRIPTS = ("kinematics", "pairing", "products", "normalization", "structure", "resolution",
           "accepted", "diagnostics", "regularity")


def run(*args, data=None):
    env = dict(os.environ, PYTHONPATH=str(ROOT), PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    return subprocess.run([sys.executable, "-BS", *args], check=True, env=env,
                          cwd=ROOT, input=data, stdout=subprocess.PIPE).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("script", choices=(*SCRIPTS, "plots"))
    parser.add_argument("--time", action="store_true", help="time the resolution comparison")
    args = parser.parse_args()
    if args.time and args.script != "resolution":
        parser.error("Only resolution accepts --time")
    if args.script != "plots":
        flags = ["--time"] if args.time else []
        sys.stdout.buffer.write(run(CALC / (args.script + ".py"), *flags))
        return
    dest = ROOT / "build" / "rebuilt"
    dest.mkdir(parents=True, exist_ok=True)
    sources = {
        "profiles.tex": run(CALC / "diagnostics.py", "--figure",
                            data=(CALC / "diagnostics.json").read_bytes()),
        "plot.tex": run(CALC / "figure.py", data=run("-m", "coretmd", "recoil")),
    }
    for name, result in sources.items():
        source = (CALC / name).read_bytes()
        result = result.replace(b"\r\n", b"\n")
        (dest / name).write_bytes(result)
        if result != source:
            raise RuntimeError(f"Rebuilt figure differs from {name}")
        print("Matched", dest / name)


if __name__ == "__main__":
    main()
