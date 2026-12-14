#!/usr/bin/env bash
# Run the guard mutation fixtures with the configured Lean toolchain.
set -euo pipefail
exec python3 -E -s -B "$(dirname "${BASH_SOURCE[0]}")/run_mutations.py" "$@"
