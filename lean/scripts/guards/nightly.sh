#!/usr/bin/env bash
# Verify a committed Lean package in a fresh clone with a private Lake cache.
set -euo pipefail
usage() {
    cat <<'EOF'
Usage: nightly.sh [--root LEAN_PACKAGE] [--ref REF] [--deps PACKAGES_DIR]
Builds the default target, runs the static layers, builds each Comparator Solution and checks its
axioms in a separate process, then sweeps and replays the default target's modules.
Uses GUARD_RUN_DIR (or TMPDIR) for its scratch clone. When dependencies are
present, requires bubblewrap to make the existing dependency tree read-only.
EOF
}
fail() { echo "NIGHTLY_FAILED: $1"; exit 1; }
root=$PWD
ref=HEAD
deps=
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --root|--ref|--deps)
            (( $# >= 2 )) || fail arguments
            case $1 in --root) root=$2;; --ref) ref=$2;; --deps) deps=$2;; esac
            shift 2 ;;
        *) usage >&2; fail arguments ;;
    esac
done
root=$(cd "$root" && pwd -P) || fail arguments
if [[ -n $deps ]]; then
    deps=$(cd "$deps" && pwd -P) || fail dependencies
fi
top=$(git -C "$root" rev-parse --show-toplevel) || fail clone
prefix=$(git -C "$root" rev-parse --show-prefix) || fail clone
commit=$(git -C "$root" rev-parse --verify --end-of-options "$ref^{commit}") || fail clone
work=$(mktemp -d "${GUARD_RUN_DIR:-${TMPDIR:-/tmp}}/nightly.XXXXXX") || fail clone
work=$(cd "$work" && pwd -P) || fail clone
trap 'rm -rf "$work"' EXIT
git clone -q --no-checkout -- "$top" "$work/repo" || fail clone
git -C "$work/repo" checkout -q --detach "$commit" || fail clone
package="$work/repo/${prefix%/}"
cd "$package" || fail clone

# Use the manifest's package directory, and fail before Lake can fetch missing packages.
pkg_dir=$(python3 -E -s -B -c '
import json
from pathlib import Path
m = json.loads(Path("lake-manifest.json").read_text())
d = Path(m.get("packagesDir", ".lake/packages"))
if d.is_absolute() or ".." in d.parts or d == Path("."):
    raise SystemExit("invalid packagesDir")
print(d)
') || fail dependencies
runner=()
if [[ -n $deps || -d $root/$pkg_dir ]]; then
    deps=$(cd "${deps:-$root/$pkg_dir}" && pwd -P) || fail dependencies
    mkdir -p "$(dirname "$pkg_dir")" || fail dependencies
    ln -s "$deps" "$pkg_dir" || fail dependencies
    command -v bwrap >/dev/null || fail dependencies
    runner=(bwrap --ro-bind / / --dev /dev --proc /proc --bind "$work" "$work")
    if [[ -n ${LEAN_GATE_DIR:-} ]]; then
        runner+=(--bind "$LEAN_GATE_DIR" "$LEAN_GATE_DIR")
    elif [[ -d /run/lean-compile-slots ]]; then
        runner+=(--bind /run/lean-compile-slots /run/lean-compile-slots)
    fi
    runner+=(--ro-bind "$deps" "$deps" --)
fi
python3 -E -s -B -c '
import json
from pathlib import Path
m = json.loads(Path("lake-manifest.json").read_text())
d = Path(m.get("packagesDir", ".lake/packages"))
for p in m["packages"]:
    if not (d / p["name"]).is_dir():
        raise SystemExit("missing dependency: " + p["name"])
' || fail dependencies

mkdir "$work/cache" "$work/tmp" || fail clone
export TMPDIR="$work/tmp"
export LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true
export LAKE_CACHE_DIR="$work/cache"

# Lake gives an explicit package setting precedence over the workspace environment.
# Disable that setting only for the clone's build, then restore the committed bytes.
cp lakefile.lean "$work/lakefile.original" || fail build
python3 -E -s -B - <<'PYTHON' || fail build
import re
import sys
from pathlib import Path
sys.path.insert(0, str(Path("scripts/guards").resolve()))
from lint_forbidden import mask

lakefile = Path("lakefile.lean")
text = lakefile.read_bytes().decode()
code = mask(text)
settings = list(re.finditer(r"\benableArtifactCache\s*:=\s*(\S+)", code))
for setting in reversed(settings):
    if setting[1] not in {"true", "false"}:
        raise SystemExit("nightly needs a literal enableArtifactCache setting")
    if setting[1] == "true":
        text = text[:setting.start(1)] + "false" + text[setting.end(1):]
lakefile.write_bytes(text.encode())
PYTHON
# NIGHTLY_TIME=<file>: also record wall, CPU and peak memory of the build (elaboration test); empty by default
timer=()
[[ -z ${NIGHTLY_TIME:-} ]] || timer=(/usr/bin/time -v -o "$NIGHTLY_TIME")
"${timer[@]}" "${runner[@]}" nice -n 5 lake build || fail build
mv "$work/lakefile.original" lakefile.lean || fail build
"${runner[@]}" bash scripts/guards/static_checks.sh "$package" || fail static
# The sweep and replay exclude the six fixed Comparator modules. Build and check each Solution
# separately to keep the shared FPPFluctuationsChallenge vocabulary in separate Lean environments.
if grep -q 'lean_lib «Comparator»' lakefile.lean || [[ -e Comparator ]]; then
    for key in WhiteNoise Poisson; do
        "${runner[@]}" nice -n 5 lake build "Comparator.$key.Solution" || fail comparator
    done
    for key in WhiteNoise Poisson; do
        "${runner[@]}" python3 -E -s -B scripts/guards/comparator_axioms.py --root "$package" --key "$key" || fail comparator
    done
fi
"${runner[@]}" python3 -E -s -B scripts/guards/axiom_sweep.py --root "$package" --full || fail axiom_sweep
"${runner[@]}" python3 -E -s -B scripts/guards/kernel_replay.py --root "$package" --full || fail kernel_replay
echo "NIGHTLY_PASSED $commit"
