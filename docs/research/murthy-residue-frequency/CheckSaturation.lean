import ResidueSaturation
#print axioms all_residue_shifts_unobstructed

/-- The general translation argument applies to cyclic coordinates of different sizes. -/
theorem cyclic_residue_shifts_unobstructed
    {ι : Type*} [Fintype ι] (q : ι → ℕ) (hq : ∀ i, 3 ≤ q i)
    (A : Finset ((i : ι) → ZMod (q i))) (hA : A.Nonempty)
    (stateNonzero : ∀ s ∈ A, ∀ i, s i ≠ 0)
    (saturated : ∀ s ∈ A, ∀ d : (i : ι) → ZMod (q i),
      (∀ i, s i + d i ≠ 0) → ∃ x ∈ A, ∃ y ∈ A, ∀ i, x i + d i = y i)
    (r : (i : ι) → ZMod (q i)) :
    ∃ s ∈ A, ∀ i, s i + r i ≠ 0 := by
  classical
  refine all_residue_shifts_unobstructed (G := fun i => ZMod (q i))
    ?_ A hA stateNonzero saturated r
  intro i a b
  let inst : NeZero (q i) := ⟨by have := hq i; omega⟩
  by_contra! h
  have hall : ({a, b} : Finset (ZMod (q i))) = Finset.univ := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hc : c = a
    · exact Or.inl hc
    · exact Or.inr (h c hc)
  have hcard : q i ≤ 2 := by
    rw [← ZMod.card (q i), ← Finset.card_univ, ← hall]
    exact Finset.card_le_two
  exact (not_le_of_gt (hq i)) hcard

#print axioms cyclic_residue_shifts_unobstructed
