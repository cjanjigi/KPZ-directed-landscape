#!/usr/bin/env bash
# Run the static layers from this trusted directory against a Lean package.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [[ ${1:-} == --help || ${1:-} == -h ]]; then
    echo 'Usage: static_checks.sh LEAN_PACKAGE [--changed BASE]'
    exit 0
fi
[[ $# -gt 0 ]] || { echo 'STATIC_FAILED: arguments'; exit 1; }
root=$1
shift
manifest="$root/frozen-anchors.json"
python=(python3 -E -s -B)
layers=(lint_forbidden check_lakefile check_imports check_lean_modules check_duplicate_names check_frozen_anchors)
pids=()
launch() {
    "${python[@]}" "$here/$1.py" --root "$root" "${@:2}" &
    pids+=("$!")
}
launch lint_forbidden --manifest "$manifest" "$@"
launch check_lakefile
launch check_imports --manifest "$manifest" "$@"
launch check_lean_modules "$@"
launch check_duplicate_names
if (( $# )); then
    launch frozen_check --manifest "$manifest" "$@"
    layers+=(interface_check)
    launch interface_check "$@"
else
    launch check_frozen_anchors --manifest "$manifest"
fi
failed=
for i in "${!pids[@]}"; do
    if ! wait "${pids[i]}" && [[ -z $failed ]]; then
        failed=${layers[i]}
    fi
done
if [[ -n $failed ]]; then
    echo "STATIC_FAILED: $failed"
    exit 1
fi
echo STATIC_PASSED
