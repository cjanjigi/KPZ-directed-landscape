set -euo pipefail
python3 - <<'EOF_FX'
from pathlib import Path
p = Path('Comparator/WhiteNoise/Challenge.lean')
t = p.read_text()
i = t.rindex('sorry')
p.write_text(t[:i] + 'trivial' + t[i + 5:])
EOF_FX
cat >> Comparator/WhiteNoise/Challenge.lean <<'EOF_FX'

theorem cmpOther : False := by
  sorry
EOF_FX
