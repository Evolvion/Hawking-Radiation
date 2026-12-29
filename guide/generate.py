#!/usr/bin/env python3
"""Regenerate the offline Hawking radiation guide from the paper, data and Lean sources."""
import argparse
import csv
from html import escape, unescape
import json
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

from explorer import Library
from reader import LANDMARKS, Reader, anchor, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT))
from paper.profile import profile
import build


def main_data():
    rows = {}
    models = {"limit-arc","smooth-r5","RN"}
    with (ROOT/"checks/scattering.csv").open(newline="") as f:
        for record in csv.DictReader(f):
            tau, name = float(record["tau"]),record["model"]
            row = rows.setdefault(tau,{"tau":tau})
            require(name in models and name not in row,"Duplicate or unknown series")
            row[name] = [float(record[s]) for s in ("s_wave_slope","width_slope")]
    samples = [rows[tau] for tau in sorted(rows)]
    require(len(samples)==14 and all(row.keys()==models|{"tau"} for row in samples),
            "Check the temperature control against the numerical grid")
    require([samples[i]["tau"] for i in [0,8,11,12,13]] == [1e-7,.001,.045,.05,.1],
            "Update preset labels")
    # Match Table IV at every temperature printed there.
    table = (ROOT/"paper/audit.tex").read_text().split(r"\label{tab:slopes}")[1].split(r"\end{tabular}")[0]
    for i in [0,2,4,6,8,10,11,12,13]:
        values = [f'{samples[i][m][0]:.8f}' for m in ("RN","smooth-r5","limit-arc")]
        values += [f'{samples[i][m][1]:.10f}' for m in ("RN","limit-arc")]
        require(" & ".join(values) in table,f"Mismatch at τ={samples[i]['tau']}")
    grid = profile()
    require(len(grid)==257 and all(a[0]<b[0] for a,b in zip(grid,grid[1:])), "Nonmonotone layer")
    require(abs(grid[-1][0]-5.35902436361965)<1e-11 and abs(grid[0][1]-.982035658008937)<1e-11,
            "Check the diagram limits against the optimum")
    dataset = dict(samples=samples,profile=grid,planckWidth=2.12185111166574)
    return ("// From checks/scattering.csv, paper/profile.py and the quartile ratio in Appendix B.\n"
            "window.HAWKING = "+json.dumps(dataset,separators=(",",":"),allow_nan=False)+";\n")


def header(page, title, name="Jan Vorel"):
    home = (ROOT / "index.html").read_text()
    mast = re.search(r'<a class="tg-skip".*?</header>',home,re.S)[0]
    mast = mast.replace(f'href="{page}.html"',f'href="{page}.html" aria-current="page"')
    if page=="supplement":
        mast=mast.replace('href="Hawking-Radiation.pdf">Paper PDF','href="Hawking-Radiation-Supplement.pdf">Suppl. PDF')
    style,body=("explorer","tg-home proofs") if page=="lean" else ("reader","reading")
    return f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light"><meta name="author" content="{escape(name)}">
<meta name="referrer" content="no-referrer">
<title>{escape(title)} · {escape(name)}</title>
<link rel="stylesheet" href="guide/main.css"><link rel="stylesheet" href="guide/{style}.css">
<script defer src="guide/{style}.js"></script>
</head><body class="{body}">{mast}
"""


def notes():
    mapping = {}
    for line in (HERE/"notes.txt").read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            key, title, body, target = line.split("|")
            require(key not in mapping and all((title,body,target)), "Check reading note "+key)
            mapping[key] = (title, body, target)
    return mapping


def compile_sources(work):
    for src in [*build.PAPER.glob("*.tex"),build.PAPER/"refs.bib",
                build.PAPER/"profile.pdf",build.PAPER/"responses.pdf"]:
        shutil.copyfile(src,work/src.name)
    build.compile_document(work,"article",True)
    build.article_references(work)
    build.compile_document(work,"supplement",True)
    for stem,name in build.OUTPUTS.items():
        require((work/(stem+".pdf")).read_bytes()==(ROOT/name).read_bytes(),
                f"PDF differs from source. Rebuild {name} with build.py before generating the guide.")


def verify(pages, figures, library, readers):
    """Check links in the pages and those the readers assemble at run time."""
    identifiers = {}
    for name,html in pages.items():
        ids=re.findall(r' id="([^"]+)"',html)
        require(len(set(ids))==len(ids),f"Duplicate ID in {name}")
        require(not re.search(r"@@[A-Z]+@@|ZZ(?:LINK|UNIT)\d+ZZ",html), f"Template residue in {name}")
        identifiers[name]=set(ids)

    def validate(name,link):
        if link.startswith(("mailto:","https://")):
            return
        target,_,fragment=link.partition("#")
        target=target or name
        require(target in pages or target in figures or (ROOT/target).is_file(),
                f"Unknown file from {name}: {link}")
        if not fragment:
            return
        if target.endswith(".pdf"):
            limit=12 if target.endswith("-Supplement.pdf") else 34
            require(fragment.startswith("page=") and 1<=int(fragment[5:])<=limit, f"Bad page {link}")
            return
        if target=="lean.html" and fragment not in identifiers[target]:
            ident,_,n=fragment.partition("-L")
            require(ident in library.modules and (not n or 0<int(n)<=library.modules[ident]["lines"]),
                    "Unknown proof "+link)
            return
        require(fragment in identifiers[target],f"Broken reference from {name}: {link}")
    for name,html in pages.items():
        for link in re.findall(r' (?:href|src)="([^"]+)"',html):
            validate(name,unescape(link))
    for module in library.modules.values():
        validate("lean.html",module["file"])
        if module.get("context"):
            validate("lean.html",module["context"][0])
        for url,_ in module.get("passages",{}).values():
            validate("lean.html",url)
    for reader in readers:
        for item in reader.data.values():
            if "demo" in item:
                validate(reader.file,"index.html#"+item["demo"])
            if "extra" in item:
                validate(reader.file,item["extra"][0])
            if "page" in item:
                validate(reader.file,reader.pdf+"#page="+item["page"])
        for topic in reader.topics.values():
            if "module" in topic:
                validate(reader.file,"lean.html#"+(topic["direct"][0] if topic["direct"] else topic["module"]))
        for key in reader.other:
            if key.startswith("eq:"):
                validate(reader.file,("letter" if reader.supp else "supplement")+".html#"+anchor(key))
    print("Validated file, equation, figure, module, source line and PDF links.")


def generate(work):
    library = Library()
    guide = notes()
    readers = [Reader(work,stem,guide,library) for stem in build.OUTPUTS]
    keys = {r.note_for(anchor(k)) for r in readers for k in r.labels}
    keys.update(("abstract","data-availability","sup/abstract"))
    keys.update(r.note_for(tag) for r in readers for tag in LANDMARKS[r.stem])
    require(keys<=guide.keys(),"Missing reading notes "+str(sorted(keys-guide.keys())))
    for _,_,target in guide.values():
        if target not in ("-",) and not target.startswith("checks/"):
            library.target(target)
    pages={"index.html":(ROOT/"index.html").read_text()}
    figures={}
    for r in readers:
        pages[r.file]=r.render(header(Path(r.file).stem,r.title,r.name))
        for name,source in r.images.items():
            dest=work/Path(name).stem
            sp.run(["pdftoppm","-r","190","-singlefile","-png",str(work/source),str(dest)],check=True)
            figures[name]=dest.with_suffix(".png").read_bytes()
    library.connect(readers)
    pages["lean.html"]=library.render(header("lean","Lean proof explorer"))
    for r in readers:
        keys.update(r.note_for(tag) for tag,_ in r.menu if re.search(r"-sub\d+$",tag))
    require(guide.keys()==keys,"Missing or extra reading notes "+str(sorted(guide.keys()^keys)))
    verify(pages,figures,library,readers)
    del pages["index.html"]
    pages["guide/main-data.js"]=main_data()
    return {**figures,**{name:("\n".join(line.rstrip() for line in page.splitlines()).rstrip()+"\n").encode()
                         for name,page in pages.items()}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="compare the generated pages without writing them")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hawking-guide-") as directory:
        work=Path(directory)
        compile_sources(work)
        products=generate(work)
        for name,data in products.items():
            path=ROOT/name
            if args.check:
                require(path.is_file() and path.read_bytes()==data,f"Regenerate {name}")
            else:
                path.write_bytes(data)
        print("Checked" if args.check else "Generated",", ".join(products))


if __name__=="__main__":
    main()
