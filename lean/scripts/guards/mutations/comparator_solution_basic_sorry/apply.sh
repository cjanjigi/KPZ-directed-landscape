set -euo pipefail
cat >> Comparator/Poisson/SolutionBasic.lean <<'EOF_FX'

theorem cmpExtra : (1 : Nat) = 2 := by
  sorry
EOF_FX
