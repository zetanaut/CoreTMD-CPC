"""Check 74 source rows, the 64-bin selection, and optionally all longitudinal coefficients."""
import argparse
import csv
from hashlib import sha256
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
BINS = HERE.parent / "coretmd" / "data" / "e605_bins.csv"
GRID = "a9b9ba0eae0e9fd279ca7609b2c17f1750005b4801c2f076bd250da623092023"
SOURCE = "d5fa9f555cf004d50b4ac2ffce21cd239fdd62bbdbf2a9353f595bc18e2e005f"
MASSES = ((7, 8), (8, 9), (10.5, 11.5), (11.5, 13.5), (13.5, 18))
STEP = 0.2


def select():
    source = HERE / "e605.csv"
    if sha256(source.read_bytes()).hexdigest() != SOURCE:
        raise ValueError("Unexpected E605 source file")
    counts = [0] * len(MASSES)
    rows = []
    with source.open(newline="") as stream:
        for entry in csv.DictReader(stream):
            m = int(entry["hepdata_table"]) - 17
            lo, hi = float(entry["mass_lo"]), float(entry["mass_hi"])
            if not 0 <= m < len(MASSES) or MASSES[m] != (lo, hi):
                raise ValueError("Unexpected mass interval")
            t = counts[m]
            counts[m] += 1
            center = (t + .5)*STEP
            if abs(center-float(entry["pt"])) > 1.e-9:
                raise ValueError("Unexpected bin center")
            if (t+1)*STEP <= 0.2*(lo+hi)/2 + .5 + 1.e-9:
                y, stat = float(entry["yield"]), float(entry["stat"])
                rows.append((m, t, center, y, math.sqrt(stat**2 + (.05*y)**2)))
    if counts != [11, 14, 16, 18, 15] or len(rows) != 64:
        raise ValueError("Unexpected number of bins")
    return rows


def factors(path):
    """Three by three quadrature with five flavors and the copper isospin mixture."""
    import numpy as np
    from grid import GridPDF

    if sha256(path.read_bytes()).hexdigest() != GRID:
        raise ValueError("Use the exact NNPDF member identified in DATA.md")
    pdf = GridPDF(path)
    nodes, weights = np.polynomial.legendre.leggauss(3)
    xf_lo, xf_hi = -.1, .2
    xf = .5*(xf_hi-xf_lo)*nodes + .5*(xf_hi+xf_lo)
    wf = .5*(xf_hi-xf_lo)*weights
    rs, alpha, copper = 38.8, 1/137.036, 63.546
    s = rs**2
    charges = {1: 1/9, 2: 4/9, 3: 1/9, 4: 4/9, 5: 1/9}
    swap = {1: 2, 2: 1, -1: -2, -2: -1}
    terms = []
    for lo, hi in MASSES:
        group = []
        for mass, wm in zip(.5*(hi-lo)*nodes + .5*(hi+lo), .5*(hi-lo)*weights):
            for x, wx in zip(xf, wf):
                x1 = .5*(x+np.sqrt(x**2 + 4*(mass**2/s)))
                x2 = x1-x
                born = 4*np.pi*alpha**2/(9*mass**2*s)
                for sign in (1, -1):
                    for q, e2 in charges.items():
                        a, b = sign*q, -sign*q
                        first = pdf.xfxQ(a, x1, mass)/x1
                        p = pdf.xfxQ(b, x2, mass)/x2
                        n = pdf.xfxQ(swap.get(b, b), x2, mass)/x2
                        second = (29*p + (copper-29)*n)/copper
                        hard = born*e2*2*mass/(x1+x2)*wm*wx/(xf_hi-xf_lo)
                        group.append((float(mass), hard*first*second))
        terms.append(group)

    def coefficient(m, t, pt):
        width = ((t+1)*STEP)**2 - (t*STEP)**2
        total = 0.
        for mass, product in terms[m]:
            energy = math.sqrt(mass**2 + pt**2 + (.1*rs/2)**2)
            total += product*2*energy/(math.pi*rs)
        return total/width*.3894e9
    return coefficient


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=Path, help="local NNPDF40_nnlo_as_01180_0000.dat")
    parser.add_argument("--output", type=Path, help="new CSV path for all six columns")
    args = parser.parse_args()
    if args.output and not args.grid:
        parser.error("A new six-column table requires --grid")
    rows = select()
    with BINS.open() as stream:
        header = next(stream)
        reference = [list(map(float, row)) for row in csv.reader(stream)]
    if len(reference) != len(rows):
        raise ValueError("Bin count mismatch")
    for i, (row, ref) in enumerate(zip(rows, reference)):
        if len(ref) != 6 or not all(math.isclose(x, y, rel_tol=1e-13) for x, y in zip(row, ref)):
            raise ValueError(f"Bin {i}: unexpected index, center, yield or error")
    print("74 source rows, 64 selected bins. First five columns match.")
    if args.grid:
        scale = factors(args.grid)
        table = [(*row, scale(*row[:3])) for row in rows]
        error = max(abs(row[5]/ref[5]-1) for row, ref in zip(table, reference))
        if not math.isfinite(error) or error > 1e-10:
            raise ValueError(f"Longitudinal coefficient mismatch: {error}")
        print(f"All 64 coefficients checked. Maximum relative difference {error:.3g}")
        if args.output:
            with args.output.open("x", newline="") as stream:
                stream.write(header)
                for row in table:
                    stream.write(",".join(format(x, ".17g") for x in row) + "\n")


if __name__ == "__main__":
    main()
