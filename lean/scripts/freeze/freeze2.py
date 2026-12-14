#!/usr/bin/env python3
"""Second pass, after the frozen modules build: ABI hashes, file hashes, manifest.
The ABI string is `repr` of the type (and a definition's value) rendered at width 10^9: `reprStr`
(width 120) is quadratic in Lean's pretty printer and did not finish in 10 min on a 180k-node type
(found in an earlier freeze).  The normal form collapses all whitespace, so both widths give
the same hash (checked on declarations small enough for `reprStr`)."""
import hashlib, json, re, subprocess, sys
import os; os.makedirs(".lake/freeze", exist_ok=True); S=".lake/freeze/"
spec=json.load(open(sys.argv[1])); st=json.load(open(S+"freeze-stage1.json")); lib=spec["library"]
sha=lambda b: hashlib.sha256(b).hexdigest()
def norm(s):
    """whitespace, hygienic binder names and auxiliary proof names are not part of the ABI"""
    s=re.sub(r"declaration uses `sorry`","",re.sub(r"\s+"," ",s)).strip()
    s=re.sub(r'\(Lean\.Name\.mkNum \(Lean\.Name\.mkStr \(Lean\.Name\.mkStr \(Lean\.Name\.mkNum `[^ ]+ \d+\) "_hygCtx"\) "_hyg"\) \d+\)','HYG',s)
    return re.sub(r'`\w+\.\w+\._proof_\d+','PROOF',s)
man=json.load(open("frozen-anchors.json")); known={a["export"]:a for a in man["anchors"]}
names=[a["export"] for a in st["anchors"]]
lean="module\n"+"".join(f"public import {m}\n" for m in st["mods"].values())+"public import Lean\nopen Lean Meta in\n#eval show MetaM Unit from do\n  let env ← getEnv\n  for n in ["+", ".join(f"`{n}" for n in names)+"] do\n    match env.find? n with\n    | none => throwError n\n    | some ci =>\n      let va := match ci with | .defnInfo di => ((repr di.value).pretty 1000000000) | _ => \"\"\n      IO.println s!\"@@{n}\\n{ci.levelParams}\\n{((repr ci.type).pretty 1000000000)}\\n:=\\n{va}\"\n"
open(S+"abi.lean","w").write(lean)
out=subprocess.run(["lake","lean",S+"abi.lean"],capture_output=True,text=True)
if "@@" not in out.stdout: sys.exit(out.stdout[-3000:]+out.stderr[-2000:])
abi={}
for part in out.stdout.split("@@")[1:]:
    n,rest=part.split("\n",1); abi[n]=sha(norm(rest).encode())
fsha={a["_name"]:sha(open(a["path"],"rb").read()) for a in st["anchors"]}
paths={a["_name"]:a["path"] for a in st["anchors"]}
for n,m in spec.get("prior",{}).items():
    paths[n]=m.replace(".","/")+".lean"; fsha[n]=sha(open(paths[n],"rb").read())
# Transitive definition closure: follow the closures of earlier manifest anchors;
# theorem anchors are not part of a definition closure.
byp={a["path"]:a for a in man["anchors"]}; newp={a["path"]:a["_name"] for a in st["anchors"]}; kinds={a["path"]:a["kind"] for a in st["anchors"]}
def full_closure(n):
    todo=[paths[x] for x in st["closure"][n]]; seen=set()
    while todo:
        q=todo.pop()
        if q in seen: continue
        if q in byp:
            if byp[q]["kind"]!="definition":   # a theorem used by a definition: its statement's definitions belong to the closure, the theorem does not
                todo+=[e["path"] for e in byp[q].get("definition_closure",[])]; continue
            seen.add(q); todo+=[e["path"] for e in byp[q].get("definition_closure",[])]
        else:
            if kinds[q]!="definition": continue
            seen.add(q); todo+=[paths[x] for x in st["closure"][newp[q]]]
    return [{"path":x,"sha256":sha(open(x,"rb").read())} for x in sorted(seen)]
closures={a["_name"]:full_closure(a["_name"]) for a in st["anchors"]}
for a in st["anchors"]:
    n=a.pop("_name"); data=open(a["path"],"rb").read(); text=data.decode()
    a["abi_sha256"]=abi[a["export"]]
    a["definition_closure"]=closures[n]
    if a["kind"]=="theorem":
        a["state"]="DRAFT_SORRY"
        pb=text.index("FROZEN_ANCHOR_PROOF_BEGIN"); bs=text.index("\n",pb)+1; pe=text.index("FROZEN_ANCHOR_PROOF_END"); be=text.rfind("\n",0,pe)+1
        a["prefix_sha256"]=sha(text[:bs].encode()); a["suffix_sha256"]=sha(text[be:].encode()); a["draft_allowlist"]={"frozen_paths":[],"audit_paths":[]}
    else:
        a["state"]="SEALED"; a["full_file_sha256"]=sha(data)
    assert a["export"] not in known, a["export"]
    man["anchors"].append(a)
json.dump(man,open("frozen-anchors.json","w"),indent=1,ensure_ascii=False); open("frozen-anchors.json","a").write("\n")
print(len(st["anchors"]),"anchors added")
