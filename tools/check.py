"""Test the checkout and match its scientific files to both archived layers."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
SUP = ROOT / "supplements"
CALC = ROOT / "calculations"
S2 = "CoreTMD_CPC_Reproduction.zip"
CODE = "CoreTMD-0.4.0rc2.zip"
PACKAGE_SHA256 = "611aaca8d2343034f92e221b925efe0fb16ae618df6a6151a27df0e6fc88ee1f"
MANIFEST = "supplements-sha256.txt"
PAYLOAD = {S2, "recoil_checks.pdf", "recoil_checks.tex", "SUPPLEMENTS.md"}
LISTINGS = {
    "assemble": "2475126378316dc7395407a111f68ead97b1b70537a69daeafd396eb55dda410",
    "transport": "db4c493e2e58bd5dee5fb1c9b53f14c38a17e9e8d664834e11e1bd20bdc80b6d",
    "inference": "125136c880e670aff6cbc2afb2c1818ed4ecbc2b7ec0ff6b67a7e1228b1d7021",
}


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def verify_manifest(path, expected):
    seen = set()
    for row in path.read_text(encoding="ascii").splitlines():
        digest, name = row.split("  ", 1)
        require(name in expected and name not in seen, f"Unexpected entry in {path}: {name}")
        require(sha256((path.parent / name).read_bytes()).hexdigest() == digest,
                f"Digest mismatch: {name}")
        seen.add(name)
    require(seen == expected, f"Missing from {path.name}: {expected-seen}")


def mirror(archive, destination, rename=None):
    names = set()
    prefix = archive.stem + "/"
    with ZipFile(archive) as z:
        if archive.name == CODE:
            require(sha256(archive.read_bytes()).hexdigest() == PACKAGE_SHA256, "Unexpected package contents")
        for item in z.infolist():
            if item.is_dir():
                continue
            require(item.filename.startswith(prefix), item.filename)
            relative = item.filename[len(prefix):]
            path = destination / (rename or {}).get(relative, relative)
            require(destination in path.resolve().parents and relative not in names, relative)
            require(path.read_bytes() == z.read(item), f"Checkout differs from {archive.name}: {path.name}")
            names.add(relative)
    return names


def verify_sources():
    verify_manifest(SUP / MANIFEST, PAYLOAD)
    files = mirror(SUP / S2, CALC)
    verify_manifest(CALC / "SHA256SUMS", files - {"SHA256SUMS"})
    for name in ("recoil_checks.pdf", "recoil_checks.tex"):
        require((SUP / name).read_bytes() == (CALC / name).read_bytes(), f"S1 differs: {name}")
    code = mirror(CALC / CODE, ROOT, {"README.md": "REFERENCE.md"})
    for directory in ("coretmd", "tests", "expected", "examples"):
        for path in (ROOT / directory).rglob("*"):
            if path.suffix in (".py", ".csv", ".json"):
                require(path.relative_to(ROOT).as_posix() in code, f"Unarchived file: {path}")
    for path in CALC.iterdir():
        if path.is_file() and path.suffix in (".py", ".json", ".tex", ".zip"):
            require(path.name in files, f"Unarchived calculation: {path}")
    for name, digest in LISTINGS.items():
        path = ROOT / "walkthroughs" / (name + ".py")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"Changed paper listing: {name}")
    print(f"S1, {len(files)} S2 files, {len(code)} package files and three listings match.", flush=True)


def verify_links():
    for doc in ROOT.rglob("*.md"):
        if set(doc.relative_to(ROOT).parts).intersection({".git", ".venv", "build", "dist"}):
            continue
        for link in re.findall(r"\]\(([^ )]+)\)", doc.read_text(encoding="utf-8")):
            if "://" in link or link.startswith("mailto:"):
                continue
            target = (doc.parent / link.partition("#")[0]).resolve()
            require((ROOT == target or ROOT in target.parents) and target.exists(),
                    f"Broken local link in {doc.name}: {link}")
    print("Local documentation links resolve.", flush=True)


def run(*args):
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONPATH", None)
    subprocess.run([sys.executable, "-BS", *args], check=True, cwd=ROOT, env=env)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also run the original offline S2 replay")
    parser.add_argument("--export", type=Path, help="copy the five verified supplement files to a new directory")
    args = parser.parse_args()
    require(sys.version_info >= (3, 9), "Use Python 3.9 or later")
    verify_sources()
    verify_links()
    run("tools/pages.py", "--verify")
    run("-m", "unittest", "discover", "-s", "tests")
    run("-m", "unittest", "walkthroughs.test_replicas")
    run("origins/bins.py")
    run("-m", "walkthroughs")
    if args.full or args.export:
        run("calculations/reproduce.py")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
        for name in sorted(PAYLOAD | {MANIFEST}):
            shutil.copyfile(SUP / name, args.export / name)
        verify_manifest(args.export / MANIFEST, PAYLOAD)
        print("Verified local files in", args.export)
    print("Checks complete.")


if __name__ == "__main__":
    main()
