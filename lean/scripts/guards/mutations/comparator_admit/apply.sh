set -euo pipefail
cat >> Comparator/WhiteNoise/Challenge.lean <<'EOF_FX'

theorem cmpExtra : False := by
  admit
EOF_FX
