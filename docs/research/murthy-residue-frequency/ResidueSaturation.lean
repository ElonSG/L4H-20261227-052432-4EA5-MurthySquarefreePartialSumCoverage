import Mathlib

open Finset

/-- Coordinates at which adding the displacement produces zero. -/
noncomputable def residueBlockers {ι : Type*} {G : ι → Type*} [Fintype ι] [∀ i, AddMonoid (G i)]
    (s r : (i : ι) → G i) : Finset ι := by
  classical
  exact univ.filter fun i => s i + r i = 0

private theorem mem_residueBlockers {ι : Type*} {G : ι → Type*} [Fintype ι] [∀ i, AddMonoid (G i)]
    {s r : (i : ι) → G i} {i : ι} :
    i ∈ residueBlockers s r ↔ s i + r i = 0 := by
  classical
  simp [residueBlockers]

/-- A finite set of nonzero-coordinate states with the stated translation property
has a state at which any fixed displacement avoids zero on every coordinate. -/
theorem all_residue_shifts_unobstructed
    {ι : Type*} {G : ι → Type*} [Fintype ι] [∀ i, AddGroup (G i)]
    (spare : ∀ i : ι, ∀ a b : G i, ∃ c : G i, c ≠ a ∧ c ≠ b)
    (A : Finset ((i : ι) → G i)) (hA : A.Nonempty)
    (stateUnit : ∀ s ∈ A, ∀ i, s i ≠ 0)
    (saturated : ∀ s ∈ A, ∀ d : (i : ι) → G i,
      (∀ i, s i + d i ≠ 0) → ∃ x ∈ A, ∃ y ∈ A, ∀ i, x i + d i = y i)
    (r : (i : ι) → G i) :
    ∃ s ∈ A, ∀ i, s i + r i ≠ 0 := by
  classical
  by_contra! hNoR
  have hNoNeg : ∀ s ∈ A, ∃ i, s i + (-r) i = 0 := by
    intro s hs
    by_contra! hsafe
    obtain ⟨x, hx, y, hy, hxy⟩ := saturated s hs (-r) hsafe
    obtain ⟨i, hi⟩ := hNoR y hy
    have hzero : x i = 0 := by
      rw [← hxy i] at hi
      simpa using hi
    exact stateUnit x hx i hzero
  let signs := ({r, -r} : Finset ((i : ι) → G i))
  let pairs := A ×ˢ signs
  have hpairs : pairs.Nonempty := hA.product ⟨r, by simp [signs]⟩
  obtain ⟨⟨s, w⟩, hsw, hmin⟩ := pairs.exists_min_image
    (fun p => (residueBlockers p.1 p.2).card) hpairs
  obtain ⟨hs, hw⟩ := mem_product.mp hsw
  let K := residueBlockers s w
  have wchoice : w = r ∨ w = -r := by simpa [signs] using hw
  have hnegw : -w ∈ signs := by
    rcases wchoice with rfl | rfl <;> simp [signs]
  have hK : K.Nonempty := by
    rcases wchoice with rfl | rfl
    · obtain ⟨i, hi⟩ := hNoR s hs
      exact ⟨i, mem_residueBlockers.mpr hi⟩
    · obtain ⟨i, hi⟩ := hNoNeg s hs
      exact ⟨i, mem_residueBlockers.mpr hi⟩
  choose c hc using (fun i => spare i (w i) (w i + w i))
  let d : (i : ι) → G i := fun i => if i ∈ K then c i else w i
  have hsafe : ∀ i, s i + d i ≠ 0 := by
    intro i h
    by_cases hi : i ∈ K
    · have hblock : s i + w i = 0 := mem_residueBlockers.mp hi
      have hz : s i + c i = 0 := by simpa [d, hi] using h
      have heq : s i + c i = s i + w i := hz.trans hblock.symm
      exact (hc i).1 (add_left_cancel heq)
    · have hn : s i + w i ≠ 0 := fun he => hi (mem_residueBlockers.mpr he)
      exact hn (by simpa [d, hi] using h)
  obtain ⟨x, hx, y, hy, hxy⟩ := saturated s hs d hsafe
  have hxsub : residueBlockers x w ⊆ K := by
    intro i hi
    by_contra! hn
    have hzero : x i + w i = 0 := mem_residueBlockers.mp hi
    exact stateUnit y hy i (by rw [← hxy i]; simpa [d, hn] using hzero)
  have hysub : residueBlockers y (-w) ⊆ K := by
    intro i hi
    by_contra! hn
    have hzero : y i + (-w) i = 0 := mem_residueBlockers.mp hi
    rw [← hxy i] at hzero
    exact stateUnit x hx i (by simpa [d, hn, add_assoc] using hzero)
  have hxc : K.card ≤ (residueBlockers x w).card :=
    hmin (x, w) (mem_product.mpr ⟨hx, hw⟩)
  have hyc : K.card ≤ (residueBlockers y (-w)).card :=
    hmin (y, -w) (mem_product.mpr ⟨hy, hnegw⟩)
  obtain ⟨i, hi⟩ := hK
  have hxmem : i ∈ residueBlockers x w := (eq_of_subset_of_card_le hxsub hxc).symm ▸ hi
  have hymem : i ∈ residueBlockers y (-w) := (eq_of_subset_of_card_le hysub hyc).symm ▸ hi
  have hx0 := mem_residueBlockers.mp hxmem
  have hy0 := mem_residueBlockers.mp hymem
  have hxeq : x i = -(w i) := eq_neg_of_add_eq_zero_left hx0
  have hyeq : y i = w i := by simpa using eq_neg_of_add_eq_zero_left hy0
  have hc_eq : -(w i) + c i = w i := by simpa [d, hi, hxeq, hyeq] using hxy i
  apply (hc i).2
  apply add_left_cancel (a := -(w i))
  simpa [add_assoc, ← add_assoc (-(w i)) (w i) (w i)] using hc_eq
