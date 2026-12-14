python3 -c "
print(\"\\n\".join(f\"theorem mut_big_{i} : (1 : Nat) = 1 := rfl\" for i in range(10100)))" >> Proj/Mut.lean
