set -euo pipefail
cat >> Comparator/WhiteNoise/Challenge.lean <<'EOF_FX'

def cmpInterp : String := s!"{(sorry : Nat)}"
EOF_FX
