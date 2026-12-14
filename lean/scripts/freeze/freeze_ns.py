#!/usr/bin/env python3
"""Like freeze.py, for drafts with nested namespaces and section variables (keys are names relative to the library namespace).
usage: freeze_ns.py SPEC.json  (package directory of an orchestrator worktree). SPEC as for freeze.py plus prior {name: module}, skip [names]."""
import hashlib, json, os, re, sys
spec = json.load(open(sys.argv[1])); lib = spec["library"]; skip = set(spec.get("skip", []))
text = open(spec["draft"], encoding="utf-8").read()
start = text.index(f"namespace {lib}\n") + len(f"namespace {lib}\n"); end = text.rindex(f"end {lib}")
DECL = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|def|abbrev|structure)\s+(\S+)")
items, order = {}, []     # full name -> (kind, text, namespace, variables)
ns, vars_, cur, docs = [], [[]], [], False
def flush():
    global cur
    body = "\n".join(cur).strip(); cur = []
    if not body: return
    m = DECL.search(body); assert m, body[:120]
    full = ".".join(ns + [m.group(2)])
    items[full] = (m.group(1), body, ".".join(ns), [v for lvl in vars_ for v in lvl if v.strip() != "variable {d : ℕ}"])
    order.append(full)
in_doc = in_sec = False
for line in text[start:end].splitlines():
    if in_sec:
        in_sec = "-/" not in line; continue
    if line.startswith("/-!"):
        flush(); in_sec = "-/" not in line; continue
    if not in_doc:
        m = re.match(r"namespace (\S+)\s*$", line)
        if m: flush(); ns.append(m.group(1)); vars_.append([]); continue
        m = re.match(r"end (\S+)\s*$", line)
        if m and ns and ns[-1] == m.group(1): flush(); ns.pop(); vars_.pop(); continue
        if line.startswith("variable "): flush(); vars_[-1].append(line.strip()); continue
        if line.startswith("open scoped Classical in"): flush(); cur = [line]; continue
        if line.startswith("/-- ") and cur and cur[-1].startswith("open scoped Classical in"): cur.append(line); in_doc = "-/" not in line; continue
        if line.startswith("/-- "): flush(); cur = [line]; in_doc = "-/" not in line; continue
    else:
        in_doc = "-/" not in line
    cur.append(line)
flush()
for n in list(items):
    if n in skip: del items[n]; order.remove(n)
missing = set(items) - set(spec["decls"]); extra = set(spec["decls"]) - set(items)
assert not missing and not extra, (missing, extra)
prior = spec.get("prior", {})
mods = {n: f"{lib}.Frozen." + d["file"].replace("/", ".") for n, d in spec["decls"].items()}
code = lambda c: re.sub(r"/--.*?-/", "", c, flags=re.S)
OPENS = [("MeasureTheory", r"\bvolume\b|\bMeasure\b|IsProbabilityMeasure|eLpNorm|MemLp|IntegrableOn|AEStronglyMeasurable|MeasurableSpace|∂|Integrable"), ("ProbabilityTheory", r"\bIndep\b"), ("Filter", r"\bTendsto|atTop"), ("Set", r"\bSet\.Ioo\b"), ]
SCOPED = [("ENNReal", r"ℝ≥0∞"), ("Topology", r"𝓝")]
def opens_for(c):
    c = code(c); a = [n for n, rx in OPENS[:3] if re.search(rx, c)]; b = [n for n, rx in SCOPED if re.search(rx, c)]
    out = ("open " + " ".join(a) + "\n" if a else "") + ("open scoped " + " ".join(b) + "\n" if b else "")
    return out + "\n" if out else ""
def refs(n):
    kind, txt, nsp, vs = items[n]; return code(txt) + "\n" + "\n".join(vs)
def uses(n, x):
    if x == n: return False
    t = refs(n); last = x.split(".")[-1]
    if "." not in x: return re.search(r"(?<![\w.])" + re.escape(x) + r"(?![\w'])", t) is not None
    if re.search(r"(?<![\w])" + re.escape(x) + r"(?![\w'])", t): return True
    owner = x.rsplit(".", 1)[0]
    same = items[n][2] == owner
    return re.search(r"\w\." + re.escape(last) + r"(?![\w'])", t) is not None and any(o in t for o in (owner,)) if not same else \
        re.search(r"(?<![\w])(?:\w+\.)?" + re.escape(last) + r"(?![\w'])", t) is not None
def deps(n): return [x for x in list(items) + list(prior) if uses(n, x)]
def closure(n):
    seen = []
    def go(k):
        for x in deps(k) if k in items else []:
            if x not in seen: seen.append(x); go(x) if False else None
            if x in items and x not in visited: visited.add(x); go(x)
    visited = set(); go(n)
    return sorted(seen, key=lambda s: (s in items, order.index(s) if s in items else 0))
os.makedirs(f"{lib}/Frozen/Defs", exist_ok=True); os.makedirs(f"{lib}/Provider", exist_ok=True)
anchors = []
for n in order:
    kind, chunk, nsp, vs = items[n]; d = spec["decls"][n]; path = f"{lib}/Frozen/{d['file']}.lean"
    imps = [m for rx, m in spec["imports"] if re.search(rx, refs(n))]
    imps += [mods[x] if x in mods else prior[x] for x in deps(n)]
    imps = list(dict.fromkeys(imps))
    uni = "universe u\n\n" if re.search(r"Type u\b", chunk) else ""
    full_ns = lib + ("." + nsp if nsp else "")
    var = "" if kind == "theorem" else "variable {d : ℕ}" + "".join("\n" + v for v in vs) + "\n\n"
    head = "module\n"
    if kind == "theorem":
        prov = f"{lib}.Provider." + d["file"].split("/")[-1]; pp = prov.replace(".", "/") + ".lean"
        if not os.path.exists(pp): open(pp, "w").write(f"module\n\n/-! Provider slot for `{lib}.{n}` (intentionally empty until the proof lands). -/\n")
        assert re.search(r":=\s*by\s+sorry\s*$", chunk), n
        stmt = re.sub(r":=\s*by\s+sorry\s*$", ":=\n", chunk)
        out = (head + "-- FROZEN_ANCHOR_PREFIX_BEGIN\n\nimport " + prov + "\n" + "".join(f"public import {m}\n" for m in imps) +
               f"\npublic section\n\n{opens_for(chunk)}{uni}namespace {full_ns}\n\n" + ("variable {d : ℕ}\n\n" if d.get("var") else "") + f"{stmt}-- FROZEN_ANCHOR_PROOF_BEGIN\n  by sorry\n-- FROZEN_ANCHOR_PROOF_END\n"
               f"-- FROZEN_ANCHOR_SUFFIX_BEGIN\n\nend {full_ns}\n\nend\n-- FROZEN_ANCHOR_SUFFIX_END\n")
    else:
        out = (head + "\n" + "".join(f"public import {m}\n" for m in imps) +
               f"\n@[expose] public section\n\n{opens_for(chunk)}{uni}namespace {full_ns}\n\n{var}{chunk}\n\nend {full_ns}\n\nend\n")
    open(path, "w", encoding="utf-8").write(out)
    entry = {"id": d["id"], "kind": "theorem" if kind == "theorem" else "definition", "author_approval": spec["approval"],
             "source": {"revision": spec["source_revision"], "range": d["range"]}, "contract": {"id": d["contract"], "version": "1"}, "path": path, "export": f"{lib}.{n}"}
    if kind == "theorem": entry["implementation"] = {"module": prov, "export": f"{lib}.Provider.{n}"}
    entry["split_policy"] = {"source_group": d["contract"], "mode": "NOT_SPLIT", "ruling_ref": spec["approval"]["approval_ref"]}
    entry["_name"] = n; anchors.append(entry)
os.makedirs(".lake/freeze", exist_ok=True)
json.dump({"anchors": anchors, "closure": {n: closure(n) for n in items}, "mods": {n: mods[n] for n in items}}, open(".lake/freeze/freeze-stage1.json", "w"))
print("wrote", len(anchors), "files")
