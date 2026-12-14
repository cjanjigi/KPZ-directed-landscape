#!/usr/bin/env python3
"""Recompute `abi_sha256` of every manifest anchor from the built modules and compare.
usage: abi_check.py [MANIFEST]  (package directory; the frozen modules must be built).  Exit 1 on a mismatch."""
import hashlib, json, os, re, subprocess, sys
man = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "frozen-anchors.json"))["anchors"]
def norm(s):  # same normal form and rendering width as freeze2.py (see its docstring)
    s = re.sub(r"declaration uses `sorry`", "", re.sub(r"\s+", " ", s)).strip()
    s = re.sub(r'\(Lean\.Name\.mkNum \(Lean\.Name\.mkStr \(Lean\.Name\.mkStr \(Lean\.Name\.mkNum `[^ ]+ \d+\) "_hygCtx"\) "_hyg"\) \d+\)', "HYG", s)
    return re.sub(r"`\w+\.\w+\._proof_\d+", "PROOF", s)
mods = [a["path"][:-5].replace("/", ".") for a in man]; names = [a["export"] for a in man]
src = ("module\n" + "".join(f"public import {m}\nimport all {m}\n" for m in mods) + "public import Lean\nopen Lean Meta in\n#eval show MetaM Unit from do\n"
       "  let env ← getEnv\n  for n in [" + ", ".join(f"`{n}" for n in names) + "] do\n    match env.find? n with\n    | none => throwError n\n"
       "    | some ci =>\n      let va := match ci with | .defnInfo di => ((repr di.value).pretty 1000000000) | _ => \"\"\n"
       "      let kind := match ci with | .defnInfo _ => \"def\" | .thmInfo _ => \"theorem\" | .axiomInfo _ => \"axiom\" | _ => \"other\"\n"
       "      IO.println s!\"@@{n}|{kind}\\n{ci.levelParams}\\n{((repr ci.type).pretty 1000000000)}\\n:=\\n{va}\"\n")
os.makedirs(".lake/freeze", exist_ok=True); open(".lake/freeze/abi_check.lean", "w").write(src)
out = subprocess.run(["lake", "lean", ".lake/freeze/abi_check.lean"], capture_output=True, text=True)
if "@@" not in out.stdout: sys.exit(out.stdout[-3000:] + out.stderr[-2000:])
got, kinds = {}, {}
for part in out.stdout.split("@@")[1:]:
    head, rest = part.split("\n", 1); n, kind = head.split("|"); kinds[n] = kind; got[n] = hashlib.sha256(norm(rest).encode()).hexdigest()
want = {"definition": "def", "theorem": "theorem"}
bad = [a["id"] for a in man if got.get(a["export"]) != a["abi_sha256"] or (kinds.get(a["export"]) != want.get(a["kind"], "other") and not (a["kind"] == "definition" and kinds.get(a["export"]) == "other"))]
print(f"{len(man) - len(bad)}/{len(man)} ABI hashes match")
for b in bad: print("MISMATCH", b)
sys.exit(bool(bad))
