python3 - <<'PY'
t = open("lakefile.lean", encoding="utf-8").read()
new = t.replace("leanOptions := #[", "leanOptions := #[\n    ⟨`maxHeartbeats, (0 : Nat)⟩,", 1)
assert new != t, "lakefile has no leanOptions"
open("lakefile.lean", "w", encoding="utf-8").write(new)
PY
