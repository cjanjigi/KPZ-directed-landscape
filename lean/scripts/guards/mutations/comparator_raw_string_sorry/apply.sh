set -euo pipefail
cat >> Comparator/WhiteNoise/Challenge.lean <<'EOF_FX'

def cmpRaw : String := r"\"
theorem cmpExtra : False := by
  sorry
EOF_FX
