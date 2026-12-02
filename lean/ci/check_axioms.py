#!/usr/bin/env python3
import pathlib,re,sys
mod,log=map(pathlib.Path,sys.argv[1:3])
expected=re.findall(r"^#print axioms\s+(\S+)",mod.read_text(),re.M)
# Lean permits apostrophes inside declaration names.  The closing quote is the
# one followed by the receipt phrase, not the first apostrophe in the name.
pat=re.compile(r"'([^\r\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
records={}
for name,items in pat.findall(log.read_text()):
    if name in records: raise SystemExit("Duplicate axiom receipt: "+name)
    records[name]={x.strip() for x in items.split(",") if x.strip()}
if not expected or set(records)!=set(expected): raise SystemExit(f"Missing/unexpected receipt: expected={expected}, observed={list(records)}")
allow={"propext","Classical.choice","Quot.sound"}
for name,items in records.items():
    print(name,sorted(items))
    if items-allow: raise SystemExit(f"UNAPPROVED AXIOMS: {name}: {sorted(items-allow)}")
print("Axiom receipts passed:",len(records))
