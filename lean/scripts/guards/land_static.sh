#!/usr/bin/env bash
# Export the base revision's guards, pin the package inputs, and check the candidate.
set -euo pipefail
usage() { echo 'Usage: land_static.sh --base REF [--root LEAN_PACKAGE]'; }
fail() { echo "STATIC_FAILED: $1"; exit 1; }
root=$PWD
base=
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --base|--root)
            (( $# >= 2 )) || fail arguments
            if [[ $1 == --base ]]; then base=$2; else root=$2; fi
            shift 2 ;;
        *) usage >&2; fail arguments ;;
    esac
done
[[ -n $base ]] || { usage >&2; fail arguments; }
root=$(cd "$root" && pwd -P) || fail arguments
base=$(git -C "$root" rev-parse --verify --end-of-options "$base^{commit}") || fail trusted_export
top=$(git -C "$root" rev-parse --show-toplevel) || fail trusted_export
prefix=$(git -C "$root" rev-parse --show-prefix) || fail trusted_export
work=$(mktemp -d "${GUARD_RUN_DIR:-${TMPDIR:-/tmp}}/land-static.XXXXXX") || fail trusted_export
trap 'rm -rf "$work"' EXIT
mkdir "$work/guards"
if ! git -C "$top" archive "$base:${prefix}scripts/guards" | tar -xf - -C "$work/guards"; then
    fail trusted_export
fi
if ! git -C "$root" diff --no-ext-diff --quiet "$base" -- scripts/guards ||
    [[ -n $(git -C "$root" ls-files --others --exclude-standard -- scripts/guards) ]]; then
    fail guard_integrity
fi
# Byte-for-byte pins come from Git, including the draft authorization manifest.
for input in lean-toolchain lakefile.lean lake-manifest.json frozen-anchors.json; do
    if ! git -C "$top" show "$base:$prefix$input" >"$work/input" ||
        [[ -L $root/$input ]] || ! cmp -s "$work/input" "$root/$input"; then
        echo "Expected base revision's $input" >&2
        fail check_pins
    fi
done
[[ -f $work/guards/static_checks.sh ]] || fail trusted_export
bash "$work/guards/static_checks.sh" "$root" --changed "$base"
