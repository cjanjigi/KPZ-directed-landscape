set -euo pipefail
sed -i 's/"challenge_module": "Comparator.WhiteNoise.Challenge"/"challenge_module": "Comparator.Poisson.Challenge"/' Comparator/WhiteNoise/comparator.json
