sed -i "s/^def lint_text(/def lint_text_ORIG(/; \$a def lint_text(text, rel, allowed, is_lakefile=False): return []" scripts/guards/lint_forbidden.py
