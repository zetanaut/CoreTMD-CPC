"""Rebuild four small tables from pinned published parameter files.

Run with --output PATH to create a fresh directory. Add --directory PATH
to read the three original files from disk instead of the network.
"""
import argparse
import csv
from decimal import Decimal
from hashlib import sha256
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from urllib.request import urlopen

ART = ("https://raw.githubusercontent.com/VladimirovAlexey/artemide-public/"
       "3dabbdeaae2904e390861ffb3e312152cda4012e/Models/ART23/Replica-files/")
MAP = ("https://raw.githubusercontent.com/MapCollaboration/NangaParbat-Legacy/"
       "340fd2f6db262560adacbcaf10ea475e6922d73b/FitResults/MAP22_N3LL/Report/")


DIGESTS = {
    "ART23_MSHT20.rep": "2b99ab9ccc947881407f7363362bc69ca5323bc03d5054bfa5d78f341be30118",
    "ART23_NNPDF.rep": "f222f9e6b288e06cbb46ff1305563a7e0fa9bc85704bdd84733b3c3b7697521b",
    "Parameters.yaml": "4ac1be348b9842cdd0d148192df1af15ad543ce18794436a6096b462b84bbc98",
}


def read(directory, url, name):
    if directory is None:
        with urlopen(url + name, timeout=45) as source:
            data = source.read()
    else:
        data = (directory / name).read_bytes()
    if sha256(data).hexdigest() != DIGESTS[name]:
        raise ValueError(f"Unexpected source for {name}")
    return data.decode("utf-8")


def art_rows(data, count):
    """Keep row 0 apart. The last column of each full row identifies the PDF."""
    rows = {}
    for line in data.splitlines():
        fields = line.split(",")
        if len(fields) != 18 or not fields[0].strip().isdigit():
            continue
        index = int(fields[0])
        if index in rows:
            raise ValueError(f"Repeated member {index}")
        rows[index] = tuple(map(Decimal, fields))
    if set(rows) != set(range(count + 1)):
        raise ValueError("Unexpected ART23 member list")
    return rows.pop(0), rows


def write(path, columns, rows):
    with path.open("w", newline="", encoding="ascii") as out:
        csv.writer(out, lineterminator="\n").writerows([columns.split(), *rows])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    nodes, endpoints, pairs = [], [], []
    for name, n in (("MSHT20", 1000), ("NNPDF", 300)):
        mean, rows = art_rows(read(args.directory, ART, f"ART23_{name}.rep"), n)
        endpoints.append((name, *mean[5:9]))
        for member, p in [(0, mean), *sorted(rows.items())]:
            # Effective inverse lengths at x = 0.1, before taking sech.
            nodes.append((name, member, (9*p[5]+p[6])/10, (9*p[7]+p[8])/10))
        if name == "MSHT20":
            field5 = Counter(p[4] for p in rows.values())
            bcounts = Counter(p[1] for p in rows.values())
            common = Decimal("1.48081")
            if field5 != {Decimal("1"): 1000} or bcounts[common] != 45:
                raise ValueError("Unexpected ART23 MSHT20 field frequencies")
            print(f"MSHT20: field 5 is 1 in all {len(rows)} members. "
                  f"Field 2 is {common} in {bcounts[common]} members.")
            groups = defaultdict(list)
            for i, p in sorted(rows.items()):
                groups[p[17], p[1], p[4]].append(i)
            for (pdf, limit, _), group in groups.items():
                for i, j in combinations(group, 2):
                    if limit != common:
                        raise ValueError("Unexpected shared B_NP")
                    print(f"Members {i}, {j}: PDF identifier {pdf}, B_NP = {limit}")
                    p, q = rows[i], rows[j]
                    pairs.append((i, j, limit, q[2]-p[2], q[3]-p[3],
                                  *p[5:7], *q[5:7]))
    data = read(args.directory, MAP, "Parameters.yaml")
    if not data.startswith("Parameterisation: MAP22g52\nParameters:\n"):
        raise ValueError("Unexpected MAP22 format")
    # The first value of each nested list is g2 in this exact file.
    coeffs = [(-Decimal(line[4:])**2 / 2,) for line in data.splitlines()
              if line.startswith("- - ")]
    if len(coeffs) != 250 or len(pairs) != 2:
        raise ValueError("Unexpected number of members or matched pairs")
    write(out / "art_nodes.csv", "sample member up down", nodes)
    write(out / "art_means.csv", "sample u1 u2 d1 d2", endpoints)
    write(out / "art_pairs.csv", "first second limit dc0 dc1 u1 u2 v1 v2", pairs)
    write(out / "map_curves.csv", "coefficient", coeffs)


if __name__ == "__main__":
    main()
