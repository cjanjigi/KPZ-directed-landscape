#!/usr/bin/env python3
"""Stage 1 of a freeze from audited split drafts: one `module` file per declaration -> frozen files.

usage: freeze_split.py SPEC.json   (run in the package directory of an orchestrator worktree; then build the
frozen modules and run freeze2.py SPEC.json, which computes the ABI hashes, file hashes and closures)

Each draft file holds exactly one declaration.  The declaration text (docstring, statement, binders, body) is
copied byte for byte.  Only the frame changes: draft-module imports are re-pointed to the frozen modules, and a
theorem gets the FROZEN_ANCHOR_* markers, the import of its (empty) provider slot and its `by sorry` body on its own
line inside the proof region.  `--check` re-reads the written files and compares every declaration block with the
draft, byte for byte (after removing the import lines and the markers), and exits 1 on any difference.

SPEC: {drafts: DIR, draft_module_prefix: "F1", source_revision, library,
       approval: {approved_by, approved_at, approval_ref, approval_version},
       decls: {name: {draft: "X.lean", file: "Defs/X" | "X", kind: "definition" | "theorem", id, contract,
                      range, split_policy: {source_group, mode, ruling_ref}}},
       prior: {name: frozen module} (optional; earlier batches, as for freeze2.py),
       prior_imports: {draft module of an earlier batch, e.g. "F1.ShellLaw": name} (optional),
       extra_imports: {name: [module]} (optional; frame only: imports a split draft lacks for an instance that the
                       batch's single-file draft (All.lean) has in scope; appended after the draft's last import)}
"""
import hashlib, json, os, re, sys

MARK = "-- FROZEN_ANCHOR_"
DECL = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure)\s+(\S+)")
SORRY_TAIL = re.compile(r":=\s*by sorry\n\nend (?P<ns>\S+)\n\Z")


def strip_comments(text):
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))


def load(spec_path):
    spec = json.load(open(spec_path, encoding="utf-8"))
    lib, prefix = spec["library"], spec["draft_module_prefix"]
    decls = spec["decls"]
    by_draft = {d["draft"][:-5]: n for n, d in decls.items()}         # draft module stem -> declaration
    module = {n: f"{lib}.Frozen." + d["file"].replace("/", ".") for n, d in decls.items()}
    prior, prior_imports = spec.get("prior", {}), spec.get("prior_imports", {})
    assert set(prior_imports.values()) <= set(prior) and not set(prior) & set(decls)
    return spec, lib, prefix, decls, by_draft, module


def draft_imports(text, prefix):
    return re.findall(rf"(?m)^public import {re.escape(prefix)}\.(\S+)$", text)


def repoint(text, spec, prefix, by_draft, module):
    """Re-point this batch's draft imports to its frozen modules and an earlier batch's to theirs."""
    prior, prior_imports = spec.get("prior", {}), spec.get("prior_imports", {})
    def new(m):
        mod = m.group(1)
        if mod.startswith(prefix + "."):
            return "public import " + module[by_draft[mod[len(prefix) + 1:]]]
        return "public import " + prior[prior_imports[mod]] if mod in prior_imports else m.group(0)
    return re.sub(r"(?m)^public import (\S+)$", new, text)


def frozen_text(name, d, text, spec, lib, prefix, by_draft, module):
    found = DECL.findall(strip_comments(text))
    assert len(found) == 1 and found[0][1] == name, (name, found)
    assert (found[0][0] in ("theorem", "lemma")) == (d["kind"] == "theorem"), (name, found)
    assert MARK not in text and text.startswith("module\n\n"), name
    out = repoint(text, spec, prefix, by_draft, module)
    assert not re.search(r"(?m)^public import F1?\.", out), f"{name}: an unmapped draft import is left"
    extra = spec.get("extra_imports", {}).get(name, [])
    if extra:
        last = list(re.finditer(r"(?m)^public import \S+\n", out))[-1].end()
        out = out[:last] + "".join(f"public import {m}\n" for m in extra) + out[last:]
    if d["kind"] == "theorem":
        tail = SORRY_TAIL.search(out)
        assert tail and tail.group("ns") == lib, f"{name}: the draft must end with `:= by sorry` and `end {lib}`"
        prov = provider(lib, d)
        first = out.index("\npublic import ") + 1
        out = ("module\n" + MARK + "PREFIX_BEGIN\n" + out[len("module\n"):first] + f"import {prov}\n" + out[first:tail.start()]
               + ":=\n" + MARK + "PROOF_BEGIN\n  by sorry\n" + MARK + "PROOF_END\n" + MARK + "SUFFIX_BEGIN\n\n"
               + f"end {lib}\n" + MARK + "SUFFIX_END\n")
    return out


def provider(lib, d):
    return f"{lib}.Provider." + d["file"].split("/")[-1]


def body(text):
    """The text with import lines, frozen markers and the theorem's `by sorry` removed (`:=` kept)."""
    text = re.sub(r"(?m)^(?:public )?import \S+\n", "", text)
    text = re.sub(r"(?m)^-- FROZEN_ANCHOR_\w+\n", "", text)
    return re.sub(r":=\s*by sorry\n", ":=\n", text)


def main(argv):
    check = "--check" in argv
    args = [a for a in argv if a != "--check"]
    spec, lib, prefix, decls, by_draft, module = load(args[0])
    sha = lambda b: hashlib.sha256(b).hexdigest()
    anchors, closure, bad = [], {}, []
    for name, d in decls.items():
        src_path = os.path.join(spec["drafts"], d["draft"])
        text = open(src_path, encoding="utf-8").read()
        path = f"{lib}/Frozen/{d['file']}.lean"
        closure[name] = [by_draft[m] for m in draft_imports(text, prefix)] + \
            [spec["prior_imports"][m] for m in re.findall(r"(?m)^public import (\S+)$", text)
             if m in spec.get("prior_imports", {})]
        if check:
            got = open(path, encoding="utf-8").read()
            same = body(got) == body(text)
            print(f"{'MATCH' if same else 'DIFFER'} {name}  draft {sha(text.encode())[:12]}  frozen {sha(got.encode())[:12]}")
            bad += [] if same else [name]
            continue
        out = frozen_text(name, d, text, spec, lib, prefix, by_draft, module)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w", encoding="utf-8").write(out)
        entry = {"id": d["id"], "kind": d["kind"], "author_approval": spec["approval"],
                 "source": {"revision": spec["source_revision"], "range": d["range"]},
                 "contract": {"id": d["contract"], "version": "1"}, "path": path, "export": f"{lib}.{name}"}
        if d["kind"] == "theorem":
            prov = provider(lib, d)
            pp = prov.replace(".", "/") + ".lean"
            os.makedirs(os.path.dirname(pp), exist_ok=True)
            if not os.path.exists(pp):
                open(pp, "w", encoding="utf-8").write(
                    f"module\n\n/-! Provider slot for `{lib}.{name}` (intentionally empty until the proof lands). -/\n")
            entry["implementation"] = {"module": prov, "export": f"{lib}.Provider.{name}"}
        entry["split_policy"] = d["split_policy"]
        entry["_name"] = name
        anchors.append(entry)
    if check:
        print(f"{len(decls) - len(bad)}/{len(decls)} declaration blocks identical to the drafts")
        return 1 if bad else 0
    # The closure follows the draft imports.  Cross-check: they cover every declaration the text names.
    words = {n: set(re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*", strip_comments(re.sub(r"(?m)^(?:public )?import .*$", "",
             open(os.path.join(spec["drafts"], d["draft"]), encoding="utf-8").read())))) for n, d in decls.items()}
    known = list(decls) + list(spec.get("prior", {}))
    used = {n: [m for m in known if m != n and any(w == m or w.endswith("." + m) for w in words[n])] for n in decls}
    # an earlier batch's declarations: their definition closures from the manifest
    by_path = {a["path"]: a["export"].rsplit(".", 1)[-1] for a in json.load(open("frozen-anchors.json"))["anchors"]}
    for p, m in spec.get("prior", {}).items():
        anchor = [a for a in json.load(open("frozen-anchors.json"))["anchors"] if a["export"] == f"{lib}.{p}"]
        assert len(anchor) == 1, p
        closure[p] = used[p] = [by_path[e["path"]] for e in anchor[0]["definition_closure"]]
    def trans(graph, n):
        seen, todo = set(), list(graph[n])
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x); todo += graph[x]
        return seen
    for n in decls:
        assert trans(closure, n) >= trans(used, n), (n, trans(used, n) - trans(closure, n))
        if trans(closure, n) != trans(used, n):
            print(f"note: {n} imports but does not name {sorted(trans(closure, n) - trans(used, n))}")
    os.makedirs(".lake/freeze", exist_ok=True)
    closure = {n: c for n, c in closure.items() if n in decls}
    json.dump({"anchors": anchors, "closure": closure, "mods": module}, open(".lake/freeze/freeze-stage1.json", "w"))
    print("wrote", len(anchors), "frozen files")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
