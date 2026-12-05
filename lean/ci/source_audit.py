#!/usr/bin/env python3
"""Conservative lexical audit. Not a Lean parser or kernel check."""
import argparse, collections, json, pathlib, re, subprocess, sys
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=pathlib.Path)
parser.add_argument("--strict", action="store_true")
parser.add_argument("--production", action="store_true",
                    help="Require the production Brent root; still scan every tracked Lean source")
args = parser.parse_args()
root = pathlib.Path(__file__).resolve().parents[2]
files = sorted(x for x in subprocess.check_output(["git","ls-files","-z","--","lean"],cwd=root).decode().split("\0") if x.endswith(".lean"))
mods = {f[5:-5].replace("/","."):f for f in files}
def mask(s):
    o=list(s); i=d=0
    while i<len(s):
        if d:
            if s.startswith("/-",i): o[i:i+2]="  "; d+=1; i+=2
            elif s.startswith("-/",i): o[i:i+2]="  "; d-=1; i+=2
            else:
                if s[i]!="\n": o[i]=" "
                i+=1
        elif s.startswith("/-",i): o[i:i+2]="  "; d=1; i+=2
        elif s.startswith("--",i):
            j=s.find("\n",i)
            if j<0: j=len(s)
            o[i:j]=" "*(j-i); i=j
        elif s[i]=='"':
            o[i]=" "; i+=1
            while i<len(s):
                c=s[i]
                if c!="\n": o[i]=" "
                i+=1
                if c=='"': break
                if c=="\\" and i<len(s):
                    if s[i]!="\n": o[i]=" "
                    i+=1
        else: i+=1
    return "".join(o)
graph={}; missing=[]; external=set(); findings=[]; audit_commands=[]; dupimports=[]; decl=collections.defaultdict(list)
tokens=re.compile(r"\b(?:sorry|admit|sorryAx|axiom|axioms|native_decide|unsafe|decide|ring|ring_nf|norm_num)\b|set_option\s+maxHeartbeats\s+0\b|set_option\s+maxRecDepth\s+(?:0|[0-9]{5,})\b")
for m,f in mods.items():
    s=mask((root/f).read_text())
    im=[i for l in re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import[ \t]+([^\n]+)",s,re.M) for i in l.split()]
    graph[m]=sorted(set(i for i in im if i in mods))
    dupimports.extend([m,i] for i,n in collections.Counter(im).items() if n>1)
    for i in im:
        if i not in mods:
            if i=="Brent" or i.startswith("Brent."): missing.append([m,i])
            else: external.add(i)
    scopes=[]
    for n,l in enumerate(s.splitlines(),1):
        t=l.strip()
        ns=re.match(r"namespace\s+(\S+)",t)
        if ns: scopes.append(("ns",ns[1]))
        elif re.match(r"(?:noncomputable\s+)?section(?:\s|$)",t): scopes.append(("section",""))
        elif re.match(r"end(?:\s|$)",t) and scopes: scopes.pop()
        x=re.match(r"(?:(?:protected|noncomputable|unsafe|partial|private)\s+)*(?:theorem|lemma|def|abbrev|axiom|opaque|structure|class|inductive)\s+([^\s(:{]+)",t)
        if x and not t.startswith("private "):
            decl[".".join([v for k,v in scopes if k=="ns"]+[x[1]])].append([f,n])
        # An axiom dependency query is not an axiom declaration. Exempt only
        # the exact `axioms` token of the command, never the file or line.
        query=re.match(r"^\s*#print[ \t]+(axioms)\b",l)
        # The production kernel audit reads the existing Lean collector field;
        # this exact field access is not a declaration or a trust-gate bypass.
        collector_field = (re.match(r"^\s*for dependency in state\.(axioms) do\s*$", l)
                           if f in {
                               "lean/AnchorGeometryAxiomAudit.lean",
                               "lean/AnchorRankAxiomAudit.lean",
                               "lean/BrentAxiomAudit.lean",
                               "lean/GraphCoordinateAxiomAudit.lean",
                               "lean/FormalCoordinateFoundationsAudit.lean",
                               "lean/LocalGeometryFoundationsAxiomAudit.lean",
                               "lean/GermFamilyAudit.lean",
                               "lean/FormalSliceGeometryAxiomAudit.lean",
                               "lean/ResidualOperatorAxiomAudit.lean",
                               "lean/SpectralGraphReductionAxiomAudit.lean",
                               "lean/SpectralDescentAxiomAudit.lean",
                               "lean/MatrixCertificateAudit.lean",
                               "lean/WeightedReferenceMinorsAudit.lean",
                           } else None)
        for x in tokens.finditer(l):
            if collector_field and x.span()==collector_field.span(1):
                continue
            if query and x.span()==query.span(1):
                audit_commands.append([f,n,x[0]])
            else:
                findings.append([f,n,x[0]])
sys.setrecursionlimit(10000)
color={}; stack=[]; cycles=[]; order=[]
def visit(m):
    color[m]=1; stack.append(m)
    for d in graph[m]:
        if not color.get(d): visit(d)
        elif color[d]==1: cycles.append(stack[stack.index(d):]+[d])
    stack.pop(); color[m]=2; order.append(m)
for m in graph:
    if not color.get(m): visit(m)
def closure(m):
    seen=set(); todo=[m]
    while todo:
        x=todo.pop()
        if x in graph and x not in seen: seen.add(x); todo.extend(graph[x])
    return sorted(seen)
roots=(["Brent"] if args.production else
       ["Brent","Brent.Paper2.Nonlinear.MarkedReceivingFrontier","Brent.Paper2.DPS48Closure"])
closures={m:closure(m) for m in roots}
blocked=[x for x in findings if x[2] in {"sorry","admit","sorryAx","axiom","axioms"}]
report={"root_profile":"production" if args.production else "development","required_roots":roots,"commit":subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip(),"files":len(files),"bytes":sum((root/f).stat().st_size for f in files),"graph":graph,"topological_order":order if not cycles else None,"closures":closures,"outside_closure":{m:sorted(set(mods)-set(c)) for m,c in closures.items()},"missing_project_imports":missing,"external_imports":sorted(external),"cycles":cycles,"duplicate_imports":dupimports,"duplicate_declaration_candidates":{k:v for k,v in decl.items() if len(v)>1},"findings":findings,"axiom_query_commands":audit_commands,"blocking_candidates":blocked,"counts":dict(collections.Counter(x[2] for x in findings))}
out=args.output; out.parent.mkdir(parents=True,exist_ok=True); out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({k:report[k] for k in ["commit","files","bytes","counts","missing_project_imports","cycles","blocking_candidates"]},indent=2))
print("Closure sizes:",{m:len(c) for m,c in closures.items()})
print("Duplicate declaration candidates:",len(report["duplicate_declaration_candidates"]))
if args.strict and (missing or cycles or blocked or any(m not in mods for m in roots)): sys.exit(1)
