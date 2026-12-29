"""Convert the two REVTeX sources into linked, offline MathML readers."""
from hashlib import sha256
from html import escape as esc
import json
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "paper"
LABEL = r"\\label\{([^}]+)\}"
DISPLAY = r"\\begin\{(equation|align\*?|multline\*?|gather\*?|table\*?|figure\*?)\}.*?\\end\{\1\}"
TOKENS = re.compile(DISPLAY + r"|\\\[.*?\\\]|\\(?:section\*?|subsection)\{[^{}]*\}(?:\s*" + LABEL + r")?",re.S)
CLAIM = r"(theorem|proposition|lemma|corollary)"
ALT = {
    "profile":"Lapse and enclosed mass through the charged core, matter layer and Schwarzschild exterior.",
    "responses":"Spherical power slope and lapse response at the outer layer and close to the horizon."
}
EXAMPLES = {
    "geometry": "fig-profile sec-mass-lapse sec-cold-realization prop-cold-rigidity eq-geometry eq-einstein eq-pair eq-cold-slope-root",
    "luminosity": "thm-main eq-main tab-coefficients tab-slopes fig-response thm-spectrum eq-width prop-width sec-outer-layer sec-quantiles sec-ode-check eq-rn eq-expansion",
    "transmission": "sec-trace prop-trace cor-gap eq-log-trace eq-trace-defect eq-defect sec-dipole-families sec-dipole-match eq-dip-wave tab-dipole dipole-bound dipole-value gap-question two-exteriors",
}
DEMO = {s:k for k,items in EXAMPLES.items() for s in items.split()}
RELATED = {
    "sec-dipole-families": ("supplement.html#sec-dipole-match","Proof in the supplement"),
    "sec-dipole-match": ("letter.html#sec-dipole-families","Dipole result in the article"),
    "cor-gap": ("supplement.html#dipole-bound","Evaluate the gap at τ = 0.9"),
    "thm-hot": ("supplement.html#tab-layer-bands","Inspect the interval bounds"),
    "eq-outer-comparisons": ("supplement.html#tab-layer-bands","Inspect the interval bounds"),
    "eq-endpoint-sign": ("supplement.html#sec-endpoint-proof","Endpoint calculation"),
    "eq-all-temperatures": ("supplement.html#eq-uniform","Read the uniform estimate"),
    "tab-dipole": ("letter.html#sec-dipole-families","Dipole formula"),
    "sec-discussion": ("lean.html#scope","Scope of the proofs"),
    "data-availability": ("README.md","Reproduction commands"),
    "formal": ("lean.html#replay","How to replay the proofs"),
    "eq-endpoint-tangent": ("lean.html#VerifiedEndpoint","Lean proof of the limiting sign"),
    "tab-layer-bands": ("letter.html#eq-outer-comparisons","Compare the article intervals"),
    "sec-outer-layer": ("supplement.html#tab-layer-bands","Inspect the interval bounds"),
    "sec-counterexample": ("supplement.html#sec-hot-proof","Verify the smooth example"),
    "sec-ode-check": ("checks/scattering.csv","Download the numerical samples"),
    "sec-endpoint-proof": ("letter.html#eq-endpoint-sign","Endpoint sign in the paper"),
    "dipole-bound": ("#dipole-value","Numerical bound at τ = 0.9"),
    "dipole-value": ("letter.html#cor-gap","Return to Corollary 1"),
    "gap-question": ("supplement.html#sec-dipole-match","Cold dipole calculation"),
    "two-exteriors": ("#thm-hot","The spherical comparison"),
    "quantum-scale": ("#sec-results","Physical assumptions"),
    "eq-uniform": ("letter.html#tab-temperature","Temperature ranges in the article"),
    "sec-hot-proof": ("letter.html#thm-hot","Theorem 3 in the article"),
}

# Selected unnumbered passages start on these pages in the distributed PDFs.
LANDMARKS = {
    "article": {
        "gap-question": (r"\emph{How far apart are the infima?}",31),
        "two-exteriors": (r"\emph{Comparing two exteriors.}",31),
        "quantum-scale": (r"\emph{Scale of quantum corrections.}",31),
        "formal": (r"\emph{Formal verification.}",31),
    },
    "supplement": {
        "dipole-bound": (r"\emph{Dipole.}",2),
        "dipole-value": (r"At $\tau=0.9$, even $y=11.3$",3),
        "spherical-bound": (r"\emph{Spherical mode.}",3),
    },
}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def pandoc(content, source, target, *opts):
    job = sp.run(["pandoc","-f",source,"-t",target,"--wrap=none",*opts],
                 input=content, capture_output=True, text=True, encoding="utf-8")
    require(not job.returncode and not job.stderr.strip(), job.stderr[:2000])
    return job.stdout


def references(cited):
    bib = (PAPER / "refs.bib").read_text()
    entries = json.loads(pandoc(re.sub(r"(?m)^@CONTROL.*","",bib), "biblatex","csljson"))
    rows = {r["id"]:r for r in entries}
    refs = []
    for key,n in sorted(cited.items(),key=lambda x:x[1]):
        rec=rows[key]
        authors = ", ".join(a.get("literal") or " ".join(
            a[s] for s in ("given","dropping-particle","non-dropping-particle","family") if a.get(s))
            for a in rec.get("author",[]))
        year = rec["issued"]["date-parts"][0][0]
        if "DOI" in rec:
            url = "https://doi.org/"+rec["DOI"]
            vol = rec["volume"]+(" ("+rec["issue"]+")" if "issue" in rec else "")
            extra = esc(f'{rec["container-title"]} {vol}, {rec["page"].replace("-", "–")}')
        elif key=="Binet":
            url = rec["URL"]
            extra = 'Eqs. <a href="https://dlmf.nist.gov/5.7.E6">5.7.6</a> and <a href="https://dlmf.nist.gov/5.9.E15">5.9.15</a>, accessed 28 December 2026'
        elif key=="FLINT":
            url,extra=rec["URL"],"Version 3.6.0"
        else:
            number=re.search(r"eprint\s*=\s*\{([^}]+)\}",bib.split("{"+key+",")[1].split("\n}")[0])[1]
            url,extra="https://arxiv.org/abs/"+number,"arXiv "+number
        refs.append(f'<li id="ref-{n}">{esc(authors)} ({year}). <a href="{esc(url)}">{esc(rec["title"])}</a>. {extra}.</li>')
    return '<section id="references"><h2>References</h2><ol>'+"\n".join(refs)+'</ol></section>'


def article_source(name):
    """Expand local inputs, keeping the EOS punctuation of each display."""
    src = (PAPER / (name+".tex")).read_text()
    if name in ("article","supplement"):
        src=src.replace(r"\input{mainrefs}","")
    return re.sub(r"\\input\{([^}]+)\}",lambda m:"\n"+article_source(m[1])+"\n",src)


def labels(aux):
    return {key:(n.replace(r"\,"," "),p) for key,n,p in
            re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}",aux,re.M) if ":" in key}


def anchor(name):
    return name.replace(":","-")


def eq_map(d):
    return {n:anchor(k) for k,(n,p) in d.items() if k.startswith("eq:")}


class Reader:
    def __init__(self, work, stem, notes, library):
        self.stem = stem
        self.supp = stem=="supplement"
        self.file = "supplement.html" if self.supp else "letter.html"
        self.pdf = "Hawking-Radiation"+("-Supplement" if self.supp else "")+".pdf"
        self.tex=article_source(stem)
        self.name,self.email,self.date=[re.search(r"\\"+k+r"\{([^}]+)\}",self.tex)[1]
                                      for k in ("author","email","date")]
        self.title=re.search(r"\\title\{([^}]+)\}",(PAPER/"article.tex").read_text())[1]
        if self.supp:
            self.title = "Supplemental Material for "+self.title
        aux = (work / (stem+".aux")).read_text()
        self.labels = labels(aux)
        self.other = labels((work / ("article.aux" if self.supp else "supplement.aux")).read_text())
        self.cited = {k:int(n) for k,n in re.findall(r"^\\bibcite\{([^}]+)\}\{\{(\d+)\}",aux,re.M)}
        self.notes,self.library=notes,library
        self.used, self.topics, self.data, self.images = set(),{},{},{}
        self.units,self.links,self.toc,self.menu,self.eqs=[],[],[],[],[]
        self.appendix=False
        self.claims,self.par,self.sub=0,0,0
        self.section=self.topic="abstract"
        self.heading=self.number="Overview" if self.supp else "Abstract"

    def protect(self,html):
        self.links.append(html)
        return f"ZZLINK{len(self.links)-1}ZZ"

    def unit(self,source):
        def link(m):
            name=m[2]
            main=m[1]=="mainref"
            number=(self.other if main else self.labels)[name][0]
            prefix="letter.html" if main else ""
            return self.protect(f'<a href="{prefix}#{anchor(name)}">{esc(number)}</a>')

        def cite(m):
            nums=[self.cited[s.strip()] for s in m[1].split(",")]
            return self.protect('<span class="citation">['+", ".join(
                f'<a href="#ref-{n}" aria-label="Reference {n}">{n}</a>' for n in nums)+']</span>')

        s=re.sub(r"\n\s*\n", "\n", re.sub(LABEL,"",source))
        s=re.sub(r"\\eqref\{([^}]+)\}",r"(\\ref{\1})",s)
        s=re.sub(r"\\(mainref|ref)\{([^}]+)\}",link,s)
        s=re.sub(r"\\cite\{([^}]+)\}",cite,s)
        s=re.sub(r"\\rm\s+([a-zA-Z]+)",r"\\mathrm{\1}",s)
        s=re.sub(r"\\hspace\{\d+mm\}",r"\\qquad ",s)
        s=re.sub(r"\\\\\[-?\d+pt\]",r"\\\\",s)
        s=s.replace(r"\nonumber","").replace(r"\noindent","")
        if s.startswith((r"\begin{equation}",r"\begin{multline",r"\begin{align",r"\begin{gather")):
            kind=re.match(r"\\begin\{([^}]+)\}",s)[1]
            s=s[len(r"\begin{"+kind+"}"):-len(r"\end{"+kind+"}")].strip()
            if kind.startswith(("align","gather","multline")):
                nested="aligned" if "align" in kind else "gathered"
                s=r"\begin{"+nested+"}"+s+r"\end{"+nested+"}"
            s=r"\["+s+r"\]"
        if s.startswith(r"\["):
            s=s.replace(r"\hline","")
        self.units.append(s.strip())
        return f"ZZUNIT{len(self.units)-1}ZZ"

    def mathml(self,doc):
        marker="ZZFIELDBREAKZZ"
        tex="\n\\begin{document}\n"+("\n\n"+marker+"\n\n").join(self.units)
        html=pandoc(tex+"\n\\end{document}", "latex","html5","--math-method=mathml")
        parts=html.strip().split(f"<p>{marker}</p>")
        require(len(parts)==len(self.units),f"Converted {len(parts)}/{len(self.units)} blocks")
        result=[]
        for part,raw in zip(parts,self.units):
            txt=part.strip()
            require(txt.startswith("<p>") and txt.endswith("</p>") and txt.count("<p>")==1,
                    f"Unexpected layout in {raw[:140]} / {txt[:140]}")
            require(txt.count('<math display="inline"')==raw.count("$")//2,"Inline math "+raw[:140])
            require(txt.count('<math display="block"')==int(raw.startswith(r"\[")), "Display math "+raw[:120])
            require('class="math ' not in txt and "data-reference=" not in txt,"Unconverted "+raw)
            txt=txt[3:-4].replace("<mtable>",'<mtable displaystyle="true">')
            txt=re.sub(r"ZZLINK(\d+)ZZ",lambda m:self.links[int(m[1])],txt)
            result.append(txt)
        return re.sub(r"ZZUNIT(\d+)ZZ",lambda m:result[int(m[1])],doc)

    def table(self,src,loc):
        raw=src.split(r"\begin{tabular}",1)[1].split("\n",1)[1].split(r"\end{tabular}")[0]
        raw=re.sub(r"\\cline\{[^}]+\}","",raw)
        head,body=raw.split(r"\hline",1)
        def rows(chunk):
            return [r.strip().split("&") for r in chunk.replace(r"\hline","").split(r"\\") if r.strip()]
        columns=len(rows(body)[0])
        def render(chunk,header):
            items=[]
            for row in rows(chunk):
                width,cells=0,[]
                for item in row:
                    span=re.fullmatch(r"\\multicolumn\{(\d+)\}\{c\}\{(.*)\}",item.strip())
                    width+=int(span[1]) if span else 1
                    value=self.unit(span[2] if span else item) if item.strip() else ""
                    if not header:
                        cells.append(f"<td>{value}</td>")
                    elif span:
                        cells.append(f'<th scope="colgroup" colspan="{span[1]}">{value}</th>')
                    else:
                        cells.append(f'<th scope="col">{value}</th>')
                require(width==columns,f"{loc} column count in {row}")
                items.append("<tr>"+"".join(cells)+"</tr>")
            return "".join(items)
        return (f'<div class="table" tabindex="0" role="region" aria-label="{loc}"><table><thead>'
                +render(head,True)+'</thead><tbody>'+render(body,False)+'</tbody></table></div>')

    def note_for(self,slug):
        prefix="sup/" if self.supp else ""
        return prefix+slug

    def new_section(self,text):
        title=" ".join(re.sub(LABEL,"",text).strip().split("{",1)[1][:-1].split())
        label=re.search(LABEL,text)
        if text.startswith(r"\section"):
            self.section=self.topic=anchor(label[1]) if label else "data-availability"
            n=self.labels[label[1]][0] if label else ""
            self.number=(("Appendix " if self.appendix else "Section ")+n) if n else title
            self.sub=0
            name=self.note_for(self.section)
            self.toc.append((self.section,n,self.notes[name][0]))
            self.menu.append((self.section,(self.number+" · " if n else "")+title))
            self.heading=title
            lead=f'<span>{self.number}</span>' if n else ''
            return f'<h2 id="{self.section}">{lead}{esc(title)}</h2>'
        self.sub+=1
        slug=anchor(label[1]) if label else f"{self.section}-sub{self.sub}"
        self.topic=slug if self.note_for(slug) in self.notes else self.section
        self.heading=title
        self.menu.append((slug,"　"+title))
        return f'<h3 id="{slug}">{esc(title)}</h3>'

    def passage(self,src):
        label=re.search(LABEL,src)
        which=anchor(label[1]) if label else None
        page=self.labels[label[1]][1] if label else None
        require(len(re.findall(LABEL,src))<=1,"Multiple labels in "+src[:140])
        category="prose"
        if src.startswith((r"\begin{table",r"\begin{figure")):
            tab=src.startswith(r"\begin{table")
            loc=("Table " if tab else "Figure ")+self.labels[label[1]][0]
            text=src.split(r"\caption{",1)[1]
            end=r"\begin{ruledtabular}" if tab else r"\end{figure"
            caption=text.split(end,1)[0].strip()[:-1]
            if tab:
                category="caption"
                content=self.table(src,loc)+f'<p><strong>{loc}.</strong> {self.unit(caption)}</p>'
            else:
                category="figure"
                plate=re.search(r"\\includegraphics\[[^\]]+\]\{(\w+)\.pdf\}",src)[1]
                site=f"guide/{plate}.png"
                self.images[site]=plate+".pdf"
                content=(f'<figure><a href="paper/{plate}.pdf"><img src="{site}" alt="{esc(ALT[plate])}"></a>'
                         f'<figcaption><strong>{loc}.</strong> {self.unit(caption)} '
                         f'<a href="index.html#{DEMO[which]}">Explore →</a></figcaption></figure>')
            self.menu.append((which,"　"+loc+" · "+self.notes[self.note_for(which)][0]))
        elif src.startswith((r"\begin{equation}",r"\begin{multline",r"\begin{align",r"\begin{gather",r"\[")):
            number=self.labels[label[1]][0] if label else ""
            if number:
                self.eqs.append(number)
            loc=f"Equation ({number})" if number else "Formula · "+self.heading
            counter=f'<span class="num">({number})</span>' if number else ""
            content=(f'<div class="formula"><div class="display" tabindex="0" role="group" '
                     f'aria-label="{esc(loc)}">{self.unit(src)}</div>{counter}</div>')
            category="equation"
        else:
            claim=re.match(r"\\begin\{"+CLAIM+r"\}(?:\[([^\]]+)\])?",src)
            if claim:
                loc=claim[1].title()+" "+self.labels[label[1]][0]
                title=self.notes[self.note_for(which)][0]
                src=r"\emph{"+loc+(" ("+claim[2]+")" if claim[2] else "")+".} "+src[claim.end():]
                self.claims+=1
                category="claim"
                self.menu.append((which,"　"+loc+" · "+title))
            elif self.section=="abstract":
                which="abstract"
                category="summary"
                loc,page=self.number,"1"
            else:
                self.par+=1
                loc=self.number+" · Passage "+str(self.par)
            content="<p>"+self.unit(src)+"</p>"
        if not which:
            which="p-"+sha256((self.section+" "+" ".join(src.split())).encode()).hexdigest()[:12]
            if which in self.data:
                which+="-"+str(len(self.data))
        require(which not in self.data,"Duplicate anchor "+which)
        if which in LANDMARKS[self.stem]:
            self.topic=which
            self.menu.append((which,"　"+self.notes[self.note_for(which)][0]))
        key=which if self.note_for(which) in self.notes else self.topic
        if key not in self.topics:
            title,note,target=self.notes[self.note_for(key)]
            self.used.add(key)
            topic=dict(title=title,note=note)
            if target.startswith("checks/"):
                require((HERE.parent/target).is_file(),"Unknown computation "+target)
                topic["certificate"]=target[7:]
            elif target!="-":
                topic["module"],topic["direct"]=self.library.target(target)
            self.topics[key]=topic
        item=dict(label=loc,topic=key,section=self.section)
        if key in DEMO:
            item["demo"]=DEMO[key]
        if key in RELATED:
            item["extra"]=RELATED[key]
        if page:
            item["page"]=page
        self.data[which]=item
        return (f'<div id="{which}" class="passage {category}"><button type="button" class="annotate" '
                f'aria-label="Review {esc(loc)}" title="Explain or annotate"><svg width="20" height="20" '
                f'aria-hidden="true"><use href="#bubble"/></svg></button>{content}</div>')

    def body(self):
        src=self.tex.split(r"\maketitle")[1].split("% Explicitly request")[0]
        if not self.supp:
            src=self.tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]+"\n\n"+src
        src=src.replace(r"\bookmarksetup{startatroot}","").replace(r"\appendix","\n\nAPPENDIX\n\n")
        src=src.replace(r"\(", "$").replace(r"\)", "$")
        # Give each number its own inspectable equation in the two multi-label displays.
        for key in ("units","finite-coeff"):
            mark=r"\label{eq:"+key+"}"
            src=src.replace(mark+r"\\",mark+r"\end{align}"+"\n"+r"\begin{align}")
        src=re.sub(r"(?=\\begin\{"+CLAIM+r"\})","\n\n",src)
        src=re.sub(r"\\end\{(?:theorem|lemma|proposition|corollary|proof)\}","\n\n",src)
        src=src.replace(r"\begin{proof}","\n\n"+r"\emph{Proof.} ")
        src=re.sub(r"\\paragraph\*\{([^}]+)\}",r"\n\n\\emph{\1} ",src)
        for key,(marker,page) in LANDMARKS[self.stem].items():
            require(src.count(marker)==1,"Review unnumbered anchor "+key)
            src=src.replace(marker,marker+r"\label{"+key+"}",1)
            self.labels[key]=("",str(page))
        self.raw_count=src.count("$")//2
        chunks=[]
        def prose(raw):
            for par in re.split(r"\n\s*\n",raw.strip()):
                if par.strip()=="APPENDIX":
                    self.appendix=True
                elif par.strip():
                    chunks.append(self.passage(par.strip()))
        end=0
        for match in TOKENS.finditer(src):
            prose(src[end:match.start()])
            text=match[0]
            if text.startswith((r"\section",r"\subsection")):
                chunks.append(self.new_section(text))
            else:
                chunks.append(self.passage(text))
            end=match.end()
        prose(src[end:])
        expected=[f"S{i}" for i in range(1,24)] if self.supp else [str(i) for i in range(1,91)]+["A1"]
        require(self.eqs==expected,"Numbering mismatch "+str(self.eqs))
        require(self.claims==(1 if self.supp else 22),"Claim mismatch "+str(self.claims))
        require(len(self.toc)==(4 if self.supp else 17),"Section mismatch "+str(self.toc))
        require(len(self.cited)==(2 if self.supp else 18),"Citation mismatch")
        content=self.mathml("\n".join(chunks))
        require(content.count('<math display="inline"')==self.raw_count, "Lost inline math")
        require(content.count('<math display="block"')==sum(s.startswith(r"\[") for s in self.units),"Lost display math")
        return content+"\n"+references(self.cited)

    def render(self,header):
        start=self.heading
        body=self.body()
        toc=f'<a href="#abstract">{start}</a>'+''.join(
            f'<a href="#{tag}"><span>{num}</span>{esc(txt)}</a>' for tag,num,txt in self.toc)
        toc+='<a href="#references">References</a>'
        menu=''.join(f'<option value="{key}">{esc(title)}</option>' for key,title in self.menu)
        template=(HERE/"reader.template").read_text()
        otherfile="letter.html" if self.supp else "supplement.html"
        other={n:otherfile+"#"+slug for n,slug in eq_map(self.other).items()}
        payload=json.dumps(dict(items=self.data,topics=self.topics,file=self.file,pdf=self.pdf,other=other),
                           ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c")
        intro = ("""<h2>How are the bounds checked?</h2>
<p>Interval estimates control whole bands of frequencies. Matching a dipole wave at the horizon and at infinity gives a separate result for two cold families.</p>
<a href="#eq-uniform">The uniform bound →</a><a href="#tab-layer-bands">Four smooth comparisons →</a>
<a href="#sec-endpoint-proof">The limiting sign →</a><a href="#sec-dipole-match">The cold dipole →</a>""" if self.supp else
"""<h2>Why can matter dim a black hole?</h2>
<p>Holding area and temperature fixed leaves one way to change the power. The geometry outside the horizon can alter which waves escape.</p>
<a href="#thm-main">Start with Theorem 1 →</a><a href="#fig-profile">Find the optimal layer →</a>
<a href="#eq-log-trace">Explore the transmission bound →</a><a href="#cor-gap">Compare the infima →</a>
<a href="#formal">See what Lean checks →</a>""")
        othername="Read article" if self.supp else "Read supplement"
        editions=f'<a href="{self.pdf}">Open PDF</a><a href="{otherfile}">{othername}</a><a href="paper/{self.stem}.tex">LaTeX source</a>'
        values={"HEADER":header,"BODY":body,"TITLE":esc(self.title),"NAME":esc(self.name),
                "DATE":esc(self.date),"EMAIL":esc(self.email),"START":start,"SOURCE":self.stem,
                "TOC":toc,"MENU":menu,"COUNT":str(len(self.eqs)),"MAP":payload,
                "EXAMPLE":"S12" if self.supp else "76","INTRO":intro,"EDITIONS":editions}
        for key,thing in values.items():
            template=template.replace("@@"+key+"@@",thing)
        ids=set(re.findall(r' id="([^"]+)"',template))
        keys={anchor(k) for k in self.labels}
        require(keys<=ids, "Missing anchor "+str(keys-ids))
        require(all(self.note_for(k) in self.notes for k in keys),"Missing reading notes")
        print(f"{self.file} · {len(self.data)} passages, {len(self.eqs)} equations, "
              f"{self.claims} result{'s' if self.claims!=1 else ''}, {len(self.cited)} references.")
        return template
