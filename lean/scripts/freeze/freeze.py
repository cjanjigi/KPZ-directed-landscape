#!/usr/bin/env python3
"""Split an author-approved draft into one-declaration frozen files and write the manifest entries.
usage: freeze.py SPEC.json   (run in the package directory of an orchestrator worktree)
SPEC: {draft, source_revision, approval{approved_by,approved_at,approval_ref,approval_version}, library, imports: [[regex, module]...],
       decls: {name: {file, range, contract, kind}}}  kind in def|theorem"""
import hashlib, json, os, re, subprocess, sys
spec = json.load(open(sys.argv[1])); lib = spec["library"]
text = open(spec["draft"], encoding="utf-8").read()
opens = "\n".join(l for l in text.splitlines() if l.startswith("open ") and not l.startswith("open scoped Classical"))
body = text[text.index("variable {d : ℕ}") + len("variable {d : ℕ}"):text.rindex("end " + lib)]
body = re.sub(r"/-!.*?-/", "", body, flags=re.S)
chunks = [c.strip() for c in re.split(r"\n(?=/-- )|\n(?=open scoped Classical in\n)", "\n" + body) if c.strip()]
DECL = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|def|abbrev|structure)\s+(\S+)")
items = {}
for c in chunks:
    m = DECL.search(c); assert m, c[:80]
    items[m.group(2)] = (m.group(1), c)
missing = set(items) - set(spec["decls"]); extra = set(spec["decls"]) - set(items)
assert not missing and not extra, (missing, extra)
prior = spec.get("prior", {})           # name -> module already frozen
mods = {n: f"{lib}.Frozen." + d["file"].replace("/", ".") for n, d in spec["decls"].items()}
code = lambda c: re.sub(r"/--.*?-/", "", c, flags=re.S)
OPENS = [("MeasureTheory", r"\bvolume\b|\bMeasure\b|IsProbabilityMeasure|eLpNorm|MemLp|IntegrableOn|AEStronglyMeasurable|MeasurableSpace|∂"), ("ProbabilityTheory", r"\bIndep\b"), ("Filter", r"\bTendsto|atTop")]
SCOPED = [("ENNReal", r"ℝ≥0∞"), ("Topology", r"𝓝")]
def opens_for(c):
    c = code(c); a = [n for n, rx in OPENS if re.search(rx, c)]; b = [n for n, rx in SCOPED if re.search(rx, c)]
    out = ("open " + " ".join(a) + "\n" if a else "") + ("open scoped " + " ".join(b) + "\n" if b else "")
    return out + "\n" if out else ""
def deps(n):
    t = set(re.findall(r"[A-Za-z_][A-Za-z_0-9'₀₁]*", code(items[n][1])))
    return [x for x in list(items) + list(prior) if x != n and x in t]
def closure(n):
    seen = []
    def go(k):
        for x in deps(k) if k in items else []:
            if x not in seen: go(x); seen.append(x)
    go(n); return seen
os.makedirs(f"{lib}/Frozen/Defs", exist_ok=True); os.makedirs(f"{lib}/Provider", exist_ok=True)
anchors = []
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
for n, (kind, chunk) in items.items():
    d = spec["decls"][n]; path = f"{lib}/Frozen/{d['file']}.lean"
    imps = [m for rx, m in spec["imports"] if re.search(rx, code(chunk))]
    imps += [mods.get(x) or prior[x] for x in deps(n)]
    imps = list(dict.fromkeys(imps))
    head = "module\n"
    uni = "universe u\n\n" if re.search(r"Type u\b", chunk) else ""
    var = "variable {d : ℕ}\n\n" if kind != "theorem" else ""
    if kind == "theorem":
        prov = f"{lib}.Provider." + d["file"].split("/")[-1]; pp = prov.replace(".", "/") + ".lean"
        if not os.path.exists(pp):
            open(pp, "w").write(f"module\n\n/-! Provider slot for `{lib}.{n}` (intentionally empty until the proof lands). -/\n")
        assert re.search(r":=\s*by\s+sorry\s*$", chunk), n
        stmt = re.sub(r":=\s*by\s+sorry\s*$", ":=\n", chunk)
        out = (head + "-- FROZEN_ANCHOR_PREFIX_BEGIN\n\nimport " + prov + "\n" + "".join(f"public import {m}\n" for m in imps) +
               f"\npublic section\n\n{opens_for(chunk)}{uni}namespace {lib}\n\n{stmt}-- FROZEN_ANCHOR_PROOF_BEGIN\n  by sorry\n-- FROZEN_ANCHOR_PROOF_END\n"
               f"-- FROZEN_ANCHOR_SUFFIX_BEGIN\n\nend {lib}\n\nend\n-- FROZEN_ANCHOR_SUFFIX_END\n")
    else:
        out = (head + "\n" + "".join(f"public import {m}\n" for m in imps) +
               f"\n@[expose] public section\n\n{opens_for(chunk)}{uni}namespace {lib}\n\n{var}{chunk}\n\nend {lib}\n\nend\n")
    os.makedirs(os.path.dirname(path), exist_ok=True); open(path, "w", encoding="utf-8").write(out)
    entry = {"id": d["id"], "kind": "theorem" if kind == "theorem" else "definition", "author_approval": spec["approval"],
             "source": {"revision": spec["source_revision"], "range": d["range"]},
             "contract": {"id": d["contract"], "version": "1"}, "path": path, "export": f"{lib}.{n}"}
    if kind == "theorem":
        entry["implementation"] = {"module": prov, "export": f"{lib}.Provider.{n}"}
    entry["split_policy"] = {"source_group": d["contract"], "mode": "NOT_SPLIT", "ruling_ref": spec["approval"]["approval_ref"]}
    entry["_name"] = n; anchors.append(entry)
os.makedirs(".lake/freeze", exist_ok=True)
json.dump({"anchors": anchors, "closure": {n: closure(n) for n in items}, "mods": mods}, open(".lake/freeze/freeze-stage1.json", "w"))
print("wrote", len(anchors), "files")
