"""Rebuild the eleven vector figures and six inline diagrams using the article's drawing sources."""
from argparse import ArgumentParser
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NAMES = ("limits", "assignment", "multiplicity", "transport", "fit-transport",
         "scheme-test", "agreement", "kernel", "profiles", "plot", "partners",
         "operator-squares", "operator-image", "operator-evaluation", "naturality", "projections", "resolution")


def body(stem, plots):
    if stem in ("profiles", "plot"):
        source = (plots / (stem + ".tex")).read_text(encoding="utf-8")
        diagram = source.split(r"\begin{figure*}[t]", 1)[1].split(r"\caption{", 1)[0]
        return diagram.replace(r"\centering", "").strip()
    return r"\input{source/" + stem + "}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--plots", type=Path, default=HERE.parent / "calculations",
                        help="directory with profiles.tex and plot.tex")
    parser.add_argument("--out", type=Path, default=HERE.parent / "build" / "figures")
    args = parser.parse_args()
    preamble = (HERE / "preamble.tex").read_text(encoding="utf-8")
    args.out.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory() as directory:
        for i, stem in enumerate(NAMES, 1):
            source = preamble + r"""
\begin{document}
\pagestyle{empty}
\newbox\artbox
\setbox\artbox=\hbox{%s}
\pdfpagewidth=\dimexpr\wd\artbox+4mm\relax
\pdfpageheight=\dimexpr\ht\artbox+\dp\artbox+4mm\relax
\pdfhorigin=0pt
\pdfvorigin=0pt
\shipout\hbox{\kern2mm\vbox{\kern2mm\box\artbox\kern2mm}\kern2mm}
\end{document}
""" % body(stem, args.plots)
            name = f"Figure_{i}" if i <= 11 else stem
            path = Path(directory) / (name + ".tex")
            path.write_text(source, encoding="utf-8")
            result = subprocess.run(["pdflatex", "-halt-on-error", "-no-shell-escape",
                                     "-interaction=nonstopmode", "-output-directory="+directory,
                                     str(path)], cwd=HERE, stdout=subprocess.PIPE)
            if result.returncode:
                raise RuntimeError(result.stdout.decode(errors="replace")[-1600:])
            pdf = path.with_suffix(".pdf")
            shutil.copyfile(pdf, args.out / pdf.name)
            print(pdf.name, stem)


if __name__ == "__main__":
    main()
