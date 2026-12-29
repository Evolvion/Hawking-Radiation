"""Index the audited local Lean project, preserving the original source lines."""
from base64 import b64encode
from html import escape
import json
from pathlib import Path
import re
import sys
import zlib

from reader import require

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
sys.path.insert(0, str(LEAN))
import replay

# A curated route through the project. Each stop resolves to a declaration
# in the same inventory as the paper's offline replay.
ROUTE = [
    ("Cold expansion", "ExteriorClass.finite_mass_expansion", "thm-main",
     "Both infima through the finite quadratic term"),
    ("Geometry", "Optimum.optimal_pair", "prop-mass-lapse",
     "The mass and lapse that minimize the slope"),
    ("Rigidity", "FixedEqualityMeasure.Cold.fixed_rigidity", "prop-cold-rigidity",
     "What any sequence with optimal slope must approach"),
    ("Spectrum", "TotalSpectrum.angular_rigidity", "thm-spectrum",
     "First spectral correction for optimal total power"),
    ("Global floor", "GlobalFloor.all_temperatures", "eq-all-temperatures",
     "A lower bound that applies at every positive temperature"),
    ("Spherical trace", "TraceComparison.charged_log_maximal", "prop-trace",
     "Integrated logarithmic loss for the spherical mode"),
    ("Smooth layer", "VerifiedHot.near_horizon", "thm-hot",
     "Spherical power at temperature 0.9"),
    ("Outer layer", "VerifiedOuter.crossing", "eq-outer-comparisons",
     "A sign change between 0.05675 and 0.05680"),
    ("Upper endpoint", "VerifiedEndpoint.no_threshold", "eq-endpoint-sign",
     "Improvements arbitrarily close to unit temperature"),
]


def display_name(qualified):
    return qualified.removeprefix(replay.PROJECT + ".")


def heading(code, ident):
    block = re.search(r"/-!\s*(.*?)\s*-/", code, re.S)
    if not block:
        return "Import the complete proof library" if ident == replay.PROJECT else ident
    text = block[1]
    if text.startswith("#"):
        text = text.splitlines()[0].lstrip("# ")
    else:
        text = re.split(r"\.\s+|\n\n",text)[0].replace("\n"," ").rstrip(".")
    return " ".join(text.replace(chr(96), "").split())


def declarations(code):
    namespace = []
    for i, line in enumerate(replay.without_comments(code), 1):
        if line.startswith("namespace "):
            namespace.append(line.split()[1])
        elif line.startswith("end ") and namespace and line.split()[1] == namespace[-1]:
            namespace.pop()
        elif match := re.match(r"^(?:@\[[^]]+\]\s+)?(theorem|lemma)\s+(\S+)", line):
            yield i, match[1], ".".join([*namespace,match[2]])


class Library:
    def __init__(self):
        graph, audited = replay.project()
        self.modules, found, self.files = {}, set(), {}
        for module, dependencies in graph.items():
            ident = display_name(module)
            path = Path(*module.split(".")).with_suffix(".lean")
            source = (LEAN/path).read_bytes()
            code = source.decode("utf-8")
            proofs = list(declarations(code))
            found.update(name for _, _, name in proofs)
            require(re.fullmatch(r"[a-zA-Z0-9_.]+",ident),f"Invalid module {ident}")
            self.modules[ident] = {
                "title": heading(code,ident),
                "imports": [display_name(imp) for imp in dependencies],
                "proofs": [(n,k,display_name(name)) for n,k,name in proofs],
                "lines": len(code.splitlines()),
                "file": "lean/"+path.as_posix(),
            }
            self.files[ident] = b64encode(zlib.compress(source,9)).decode("ascii")
        require(found == audited, "Search index differs from the replay inventory")
        require(len(self.modules) == 993 and len(found) == 6016 and
                sum(len(m["proofs"]) for m in self.modules.values()) == len(found),
                "Update the article and proof counts together")
        print(f"Lean · {len(graph)} modules and {len(found)} named theorems and lemmas.")

    def target(self, key):
        if key in self.modules:
            return key, None
        name = key.rpartition(".")[0]
        while "." in name and name not in self.modules:
            name = name.rpartition(".")[0]
        suffix = key[len(name)+1:]
        require(name in self.modules,"Unknown module "+key)
        candidates = [(i, s) for i, _, s in self.modules[name]["proofs"] if s == suffix or s.endswith("."+suffix)]
        require(len(candidates)==1,f"Invalid theorem link {key}: {candidates}")
        line,decl = candidates[0]
        return name, [name+"-L"+str(line), decl]

    def connect(self,readers):
        """Return to the passage that led to a source file or declaration."""
        for reader in readers:
            book="Supplement" if reader.supp else "Article"
            for key,info in reader.topics.items():
                if not info.get("module"):
                    continue
                entry=self.modules[info["module"]]
                destination=[reader.file+"#"+key,book+" · "+info["title"]]
                if info.get("direct"):
                    line=info["direct"][0].rsplit("-L",1)[1]
                    entry.setdefault("passages",{}).setdefault(line,destination)
                entry.setdefault("context",destination)

    def render(self,header):
        route = []
        for title, key, label, gloss in ROUTE:
            module, (href, decl) = self.target(key)
            destination=["letter.html#"+label,"Article · "+title]
            self.modules[module]["context"]=destination
            self.modules[module].setdefault("passages",{})[href.rsplit("-L",1)[1]]=destination
            route.append(f'<a href="#{href}"><strong>{escape(title)}</strong>'
                         f'<span>{escape(gloss)}</span><code>{escape(decl)}</code></a>')
        data = json.dumps(self.modules,ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c")
        # Each independent stream is decoded on demand, including on file://.
        sources = "\n".join(f'<script type="application/octet-stream" id="src-{name}">{code}</script>'
                            for name,code in self.files.items())
        return ((HERE/"explorer.template").read_text().replace("@@HEADER@@",header)
                .replace("@@ROUTE@@","\n".join(route)).replace("@@INDEX@@",data)
                .replace("@@SOURCES@@",sources).replace("@@PIN@@",escape(replay.PIN)))
