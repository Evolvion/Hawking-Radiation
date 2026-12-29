#!/usr/bin/env python3
"""Build the REVTeX paper and Supplemental Material with synchronized references."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
OUTPUTS = {"article": "Hawking-Radiation.pdf", "supplement": "Hawking-Radiation-Supplement.pdf"}
BAD = re.compile(
    r"Overfull \\[hv]box|Missing character|undefined references|"
    r"(?:Citation|Reference) .+ undefined|multiply defined|"
    r"Font shape .+ undefined|Token not allowed in a PDF string|"
    r"float is stuck|Deferred float stuck|Warning--|undefined citations",
    re.IGNORECASE
)


def article_references(work):
    """Make article numbers available to the stand-alone supplement."""
    aux = (work / "article.aux").read_text()
    numbers = dict(re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^{}]*)\}", aux, re.M))
    refs = {tag for src in PAPER.glob("*.tex")
            for tag in re.findall(r"\\mainref\{([^}]+)\}", src.read_text())}
    missing = refs.difference(numbers)
    if missing:
        raise SystemExit(f"Unknown article labels in supplement: {sorted(missing)}")
    (work / "mainrefs.tex").write_text("".join(
        rf"\expandafter\def\csname main:{tag}\endcsname{{{numbers[tag]}}}" + "\n"
        for tag in sorted(refs)))
    print("Synchronized", len(refs), "article labels.", flush=True)


def compile_document(work, stem, offline):
    command = ["tectonic", "--untrusted", "--keep-logs", "--keep-intermediates"]
    if offline:
        command.append("--only-cached")
    subprocess.run(command + [stem + ".tex"], cwd=work, check=True,
                   env=dict(os.environ, SOURCE_DATE_EPOCH="1798502400"))
    logs = [work / (stem + ".log")]
    bib = work / (stem + ".blg")
    if stem == "article" or bib.exists():
        logs.append(bib)
    issues = [line for path in logs for line in path.read_text(errors="replace").splitlines()
              if BAD.search(line)]
    if issues:
        raise SystemExit(f"Check typesetting in {stem}\n" + "\n".join(issues))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="only use cached TeX resources")
    args = parser.parse_args()
    if not shutil.which("tectonic"):
        raise SystemExit("Install Tectonic to build the manuscript.")
    with tempfile.TemporaryDirectory(prefix="scalar-hawking-paper-") as name:
        work = Path(name)
        for src in [*PAPER.glob("*.tex"), PAPER / "refs.bib",
                    PAPER / "profile.pdf", PAPER / "responses.pdf"]:
            shutil.copyfile(src, work / src.name)
        compile_document(work, "article", args.offline)
        article_references(work)
        compile_document(work, "supplement", args.offline)
        for stem, filename in OUTPUTS.items():
            shutil.copyfile(work / (stem + ".pdf"), ROOT / filename)
            print("Built", ROOT / filename)


if __name__ == "__main__":
    main()
