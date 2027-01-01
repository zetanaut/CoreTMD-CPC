"""Build the two web supplements from the archived sources or export a static site."""
import argparse
from hashlib import sha256
from html import escape, unescape
from pathlib import Path
import json
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SUP = ROOT / "supplements"
CALC = ROOT / "calculations"
FILES = ("recoil_checks.pdf", "recoil_checks.tex", "CoreTMD_CPC_Reproduction.zip",
         "SUPPLEMENTS.md", "supplements-sha256.txt")
SOURCE_LIST = ROOT / "tools" / "pages.sha256"
WEB = ("index.html", "s1.html", "s2.html", "reader.css", "reader.js")
TITLE = "The Core TMD and the Typed TMD"
VERSION = "0.4.1"


def render(source, kind):
    return subprocess.run(["pandoc", "--from", kind, "--to=html5", "--wrap=none",
                           "--mathml", "--syntax-highlighting=none", "--fail-if-warnings"],
                          input=source, encoding="utf-8", stdout=subprocess.PIPE, check=True).stdout


def page(active, title, body):
    nav = ""
    for path, label in (("index", "Overview"), ("s1", "S1 · Analysis"), ("s2", "S2 · Reproduction")):
        current = ' aria-current="page"' if active == path else ""
        nav += f'<a href="{path}.html"{current}>{label}</a>'
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} · CoreTMD</title>
<meta name="author" content="Dustin Keller">
<meta name="description" content="Supplementary material for {TITLE}. Recoil calculations, derivations and reproducible software.">
<link rel="stylesheet" href="reader.css">
<script defer src="reader.js"></script>
</head>
<body id="top">
<a class="skip" href="#content">Skip to content</a>
<header><div class="wrap mast">
<a class="brand" href="index.html"><svg width="36" height="36" viewBox="0 0 36 36" aria-hidden="true">
<g fill="none" stroke="currentColor" stroke-width="1.7" transform="rotate(-30 18 18)">
<ellipse cx="18" cy="12" rx="14" ry="7"/><ellipse cx="18" cy="18" rx="14" ry="7"/>
<ellipse cx="18" cy="24" rx="14" ry="7"/></g><circle cx="18" cy="18" r="3" fill="#bd4d30"/></svg>CoreTMD</a>
<nav aria-label="Main">{nav}<a href="index.html#files">Files ↓</a></nav>
</div></header>
<main id="content" class="wrap">{body}</main>
<footer><div class="wrap bottom"><span>Dustin Keller · University of Virginia</span><span>CoreTMD {VERSION}</span><a href="#top">Back to top ↑</a></div></footer>
</body>
</html>
"""


def overview():
    rows = ""
    for file, label, kind in zip(FILES[:3], ("S1 · Recoil calculations", "S1 · LaTeX source",
                                             "S2 · Software and data"), ("PDF","TeX","ZIP")):
        size = (SUP / file).stat().st_size
        units = f"{size / 1000:.1f} kB" if size > 1000 else f"{size} bytes"
        rows += f'<li><a href="{file}" download><span>{label}</span><small>{kind} · {units} &nbsp; ↓</small></a></li>\n'
    return page("index", TITLE, f"""
<section class="hero">
<div class="eyebrow">Supplementary material</div>
<h1>The Core TMD <i>and</i> the Typed TMD</h1>
<p class="subtitle">A mathematical and computational framework for hadronic phenomenology</p>
<p class="byline">Dustin Keller <span>University of Virginia</span></p>
</section>
<div class="pair">
<a class="choice" href="s1.html"><span class="eyebrow">S1 &nbsp; / &nbsp; Derivations</span>
<h2>Recoil calculations and checks</h2>
<p>See how exchanging two profiles can give identical predictions in the measured E605 bins and different recoil fractions in a proton–proton calculation.</p>
<span class="go">Read the analysis <b>→</b></span></a>
<a class="choice" href="s2.html"><span class="eyebrow">S2 &nbsp; / &nbsp; Software</span>
<h2>Reproducible calculations</h2>
<p>Check how a shared shape affects individual fit members. Reproduce the kernel contrast, conversion tests and recoil calculations offline.</p>
<span class="go">Open the walkthrough <b>→</b></span></a>
</div>
<section class="lookup" id="links"><div><div class="eyebrow">An example from Table 6</div>
<h2>How much does the profile shape matter?</h2></div>
<div class="study"><p>In the reduced E605 model, requiring the same profile for both hadrons
raises the fit score by 20.15 with free knots. The increase falls to 2.04 with cubic tapers
and 0.71 with tapered exponentials. The choice of allowed shapes affects how much the fit
appears to favor separate profiles.</p>
<p><a href="s1.html#refits">Compare all seven families</a> or use the software to
<a href="s2.html#regularity">recompute the scores</a> and
<a href="s2.html#diagnostics">inspect the fitted profiles</a>.</p></div></section>
<section class="lookup" id="files"><div><div class="eyebrow">CoreTMD {VERSION}</div>
<h2>Downloads</h2><p>The S2 archive includes both S1 files. Download the PDF on its own if you just want to read the derivations.</p>
<p><a href="https://doi.org/10.5281/zenodo.25856434">Cite CoreTMD on Zenodo</a> or download the complete software with its tutorials from the same record.</p></div>
<ul class="downloads">{rows}</ul></section>""")


def reader(name, title, intro, sections, download, caption, next_page, next_title):
    contents = ""
    links = ""
    for i, (anchor, label, body) in enumerate(sections,1):
        links += f'<a href="#{anchor}"><small>{i:02d}</small><span>{label}</span></a>\n'
        contents += f"""<section id="{anchor}" class="chapter">
<h2><span>{i:02d}</span>{label}</h2>{body}</section>"""
    return page(name, f"{name.upper()} · {title}", f"""
<div class="lead"><div class="eyebrow">Supplement {name.upper()} &nbsp; / &nbsp; {TITLE}</div>
<h1>{title}</h1><p>{intro}</p></div>
<div class="layout">
<aside><div class="eyebrow">On this page</div><nav aria-label="Section index">{links}</nav>
<a class="get" href="{download}" download>{caption} ↓</a></aside>
<article>{contents}<p class="next"><a href="{next_page}.html">{next_title} →</a></p></article>
</div>""")


def tables(source):
    # Convert just the four numerical arrays to accessible data tables.
    arrays = []
    def marker(match):
        arrays.append(match.group(1))
        return "\n\nTABLEMARK" + str(len(arrays)) + "\n\n"
    source = re.sub(r"(?:\\\[|\\begin\{equation\}\\label\{eq:windows\})\s*"
                    r"\\begin\{array\}\{[^}]*\}(.*?)\\end\{array\}\s*(?:\\\]|\\end\{equation\})",
                    marker, source, flags=re.S)
    labels = ["Scores as the assumed error changes", "Equation (1) · Accepted intervals",
              "Exchange gaps in percentage points", "Common endpoint and path bound"]
    if len(arrays) != len(labels):
        raise ValueError("Review changes to the S1 arrays")
    for i, raw in enumerate(arrays,1):
        rows = raw.strip().rstrip(".").replace(r"\hline", "").split(r"\\")
        cells = [[v.strip() for v in row.split("&")] for row in rows]
        cells[0][0] = cells[0][0] or (r"\text{Pair}" if i == 3 else r"\text{Family}")
        if any(len(row) != len(cells[0]) for row in cells):
            raise ValueError("Check column count")
        values = "\n\n".join("$" + s + "$" for row in cells for s in row)
        converted = iter(re.findall(r"<p>(.*?)</p>", render(values,"latex"),re.S))
        html = f'<div class="scroll" tabindex="0" role="region" aria-label="{labels[i-1]}"><table><caption>{labels[i-1]}</caption>'
        for r,row in enumerate(cells):
            html += "<thead><tr>" if not r else "<tr>"
            for c in range(len(row)):
                val = next(converted)
                if r == 0:
                    html += f'<th scope="col">{val}</th>'
                elif c == 0:
                    html += f'<th scope="row">{val}</th>'
                else:
                    html += f"<td>{val}</td>"
            html += "</tr></thead><tbody>" if r == 0 else "</tr>"
        arrays[i-1] = html + "</tbody></table></div>"
    return source, arrays


def analysis():
    source = (SUP / "recoil_checks.tex").read_text(encoding="utf-8")
    source = source[source.index(r"\section{Finite"):source.index(r"\end{document}")]
    source = source.replace(r"\GeV",r"\,\mathrm{GeV}").replace(r"\path{",r"\texttt{")
    source = re.sub(r"\{\\rm (\w+)\}",r"{\\mathrm{\1}}",source)
    source, arrays = tables(source)
    html = render(source,"latex").replace("<h4 ", "<h3 ").replace("</h4>", "</h3>")
    for i,table in enumerate(arrays,1):
        key = f"<p>TABLEMARK{i}</p>"
        if html.count(key) != 1:
            raise ValueError("Missing S1 data table")
        html = html.replace(key, table)
    # Keep wide equations scrollable without clipping the surrounding text.
    html = re.sub(r'(<math display="block".*?</math>)',
                  r'</p><div class="equation" tabindex="0">\1</div><p>', html, flags=re.S)
    html = re.sub(r'<p>\s*</p>', '', html)
    parts = re.split(r'<h1 [^>]+>(.*?)</h1>', html)
    scripts = ["diagnostics","accepted","diagnostics","diagnostics","regularity"]
    if len(parts) != 11 or 'class="math ' in html:
        raise ValueError("Check all five S1 sections and math conversion")
    sections = []
    for i,script in enumerate(scripts,1):
        body = parts[2*i]
        body += f'<p class="check"><a href="s2.html#{script}">S2 · Check with {script}.py →</a></p>'
        if i == 5:
            body += comparison()
        sections.append((f"sec-{i}",parts[2*i-1],body))
    return reader("s1","Recoil calculations and checks",
                  "Follow the two profile assignments through the measured bins, the predicted recoil fractions and the smooth fits in Tables 4–6.",
                  sections,FILES[0],"Download S1 · PDF","s2","S2 · Reproducible calculations")


def comparison():
    data = json.loads((CALC / "regularity.json").read_text(encoding="utf-8"))
    labels = ("Free knots","Zero edge","Monotone","Flat center","Quadratic taper","Cubic taper","Exponentials")
    names = ("free","edge","decreasing","flat","square","cube","exponential")
    rows = ""
    for name, label in zip(names,labels):
        row = data[name]
        width = 100*row["difference"]/max(r["difference"] for r in data.values())
        rows += f"""<tr><th scope="row">{label}</th><td>{row["score"]:.2f}</td>
<td>{row["tied"]:.2f}</td><td class="bar"><span style="width:{width:.2f}%"></span></td><td>{row["difference"]:.2f}</td></tr>"""
    return f"""<figure id="refits"><figcaption><span class="eyebrow">Companion plot · Table 6</span>
<strong>Cost of imposing a common profile</strong>
Each row compares two fits in the same family. Bars show the increase in the weighted residual sum.
Values come from <code>regularity.json</code> in S2.</figcaption>
<div class="scroll" role="region" tabindex="0" aria-label="Scores for seven shape families">
<table><thead><tr><th>Shape</th><th>Separate</th><th>Common</th><th colspan="2">Increase</th></tr></thead>
<tbody>{rows}</tbody></table></div>
<p>For cubic tapers and tapered exponentials the increases are 2.04 and 0.71. Both fitted scores are higher than for free knots. The increase is calculated before rounding, with the same proxy errors in every row.</p></figure>"""


def reproduction():
    md = (CALC / "README.md").read_text(encoding="utf-8")
    html = render(md, "gfm")
    html = html.replace('href="recoil_checks.pdf"', 'href="s1.html"')
    parts = re.split(r'<h2 [^>]+>.*?</h2>', html)
    if len(parts) != 5:
        raise ValueError("Review changes to the S2 headings")
    before,index = parts[3].split("<table>",1)
    index,notes = index.split("</table>",1)
    for name in ("kinematics","products","regularity","core_actions","pairing","normalization","structure","resolution","accepted","diagnostics","figure"):
        token = f'<code>{name}.py</code>'
        index = index.replace(token, f'<code id="{name}">{name}.py</code>', 1)
    index = index.replace("<code>coretmd profile</code>", '<code id="profile">coretmd profile</code>')
    index = '<div class="scroll"><table class="scripts">' + index + "</table></div>"
    preface = """<div class="note"><strong>Run the examples locally</strong>
<a href="CoreTMD_CPC_Reproduction.zip" download>Download S2</a>, extract it and enter
<code>CoreTMD_CPC_Reproduction</code>. All commands on this page run inside that directory.</div>"""
    sections = [("start","First run",preface+parts[1]),
                ("s1","Recoil calculations",parts[2]),
                ("commands","Inspect or change a calculation",before),
                ("index","What each program computes",index),
                ("precision","Precision and inputs",notes),
                ("refit","Repeat the optional optimization",parts[4])]
    return reader("s2","Reproducible calculations",
                  "Start with the supplied fit parameters. Compare individual members with the mean row, then test which predictions survive a change of shape or convention.",
                  sections,FILES[2],"Download S2 · ZIP","s1","S1 · Recoil calculations and checks")


def fingerprint():
    inputs = (Path(__file__), SUP / FILES[1], CALC / "README.md", CALC / "regularity.json",
              SUP / FILES[-1], *(SUP / name for name in WEB))
    return sha256(b"".join(sha256(path.read_bytes()).digest() for path in inputs)).hexdigest()


def verify_html():
    """Check local navigation, the commands users copy and the current source fingerprint."""
    pages = {name: (SUP / name).read_text(encoding="utf-8") for name in WEB[:3]}
    references = []
    if SOURCE_LIST.read_text(encoding="ascii").strip() != fingerprint():
        raise ValueError("Rebuild the supplement pages after changing the sources")
    for file, html in pages.items():
        ids = re.findall(r' id="([^"]+)"', html)
        if len(ids) != len(set(ids)):
            raise ValueError(f"Duplicate section ID in {file}")
        for url in re.findall(r' (?:href|src)="([^"]+)"',html):
            if url.startswith("https://"):
                continue
            path, _, anchor = url.partition("#")
            path = path or file
            if path not in WEB + FILES[:3] or not (SUP / path).is_file():
                raise ValueError(f"Unexpected or missing resource {url} in {file}")
            if anchor and f'id="{anchor}"' not in pages[path]:
                raise ValueError(f"Missing section {url} in {file}")
            references.append(url)
    md = (CALC / "README.md").read_text(encoding="utf-8")
    commands = re.findall(r"```sh\n(.*?)\n```",md,re.S)
    shown = re.findall(r'<pre class="sh"><code>(.*?)</code></pre>',pages["s2.html"],re.S)
    if len(commands) != 3 or [unescape(block) for block in shown] != commands:
        raise ValueError("S2 command blocks have changed")
    s1 = pages["s1.html"]
    if s1.count('class="chapter"') != 5 or s1.count("<table>") != 5 or "<merror" in s1:
        raise ValueError("Review the S1 sections, numerical tables and MathML")
    print(f"Checked three supplement pages, {len(references)} local links and all S2 commands.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--verify", action="store_true", help="verify links and sources without Pandoc")
    action.add_argument("--build", action="store_true", help="regenerate HTML with Pandoc 3.9")
    action.add_argument("--check", action="store_true", help="compare published HTML to sources with Pandoc 3.9")
    action.add_argument("--export", type=Path, help="copy only site files to a new directory")
    args = parser.parse_args()
    for row in (SUP / FILES[-1]).read_text().splitlines():
        digest, name = row.split("  ",1)
        if name not in FILES or sha256((SUP / name).read_bytes()).hexdigest() != digest:
            raise ValueError("Unexpected supplement input " + name)
    if args.verify or args.export:
        verify_html()
    if args.verify:
        return
    if args.export:
        args.export.mkdir(parents=True,exist_ok=False)
        for name in WEB + FILES[:3]:
            shutil.copyfile(SUP / name, args.export / name)
        print("Open", args.export / WEB[0])
        return
    for filename,source in zip(WEB[:3], (overview(),analysis(),reproduction())):
        path = SUP / filename
        if args.build:
            path.write_bytes(source.encode("utf-8"))
        elif path.read_text(encoding="utf-8") != source:
            raise ValueError("Regenerate " + filename)
        print(filename, "ok")
    if args.build:
        SOURCE_LIST.write_text(fingerprint() + "\n", encoding="ascii")
    verify_html()


if __name__ == "__main__":
    main()
