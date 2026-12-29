import SquarefreeWindow
import Target

open Finset

namespace Murthy

/-- When the sum is at most `2*n*(n+1)`, a prefix of length `n` leaves
a squarefree offset available among the first `4*(n+1)` positive integers. -/
private theorem next_spec_of_sum_le (xs : List ℕ)
    (hs : xs.sum ≤ 2 * xs.length * (xs.length + 1)) :
    murthyNext xs ≤ 4 * (xs.length + 1) ∧
      1 ≤ murthyNext xs ∧ murthyNext xs ∉ xs ∧ Squarefree (xs.sum + murthyNext xs) := by
  let n := xs.length
  let width := 4 * (n + 1)
  have hbound : xs.sum + width ≤ (2*(n+1))^2 := by
    change xs.sum ≤ 2*n*(n+1) at hs
    have hn : 0 ≤ (n : ℤ) * (n+1) := by positivity
    zify at hs ⊢
    unfold width
    push_cast
    nlinarith
  have hbad := bad_offsets_card xs.sum width n hbound
  let bad := {x ∈ Icc 1 width | ¬Squarefree (xs.sum+x)}
  have hbadInt : #bad ≤ 3*(n+1) := by
    have h : (#bad : ℚ) ≤ ((3*(n+1) : ℕ) : ℚ) := by
      change (#bad : ℚ) ≤ (width : ℚ)/2 + n + 1 at hbad
      push_cast
      dsimp [width] at hbad
      push_cast at hbad
      linarith
    exact_mod_cast h
  have hcount : #(xs.toFinset ∪ bad) < #(Icc 1 width) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h := (card_union_le xs.toFinset bad).trans
      (Nat.add_le_add (List.toFinset_card_le xs) hbadInt)
    change #(xs.toFinset ∪ bad) ≤ n + 3*(n+1) at h
    dsimp [width]
    omega
  obtain ⟨k, hk, hknot⟩ := not_subset.mp (fun sub => (not_le_of_gt hcount) (card_le_card sub))
  obtain ⟨hkpos, hkle⟩ := mem_Icc.mp hk
  have hfresh : k ∉ xs := fun h => hknot (mem_union_left _ (List.mem_toFinset.mpr h))
  have hsq : Squarefree (xs.sum+k) := by
    by_contra hn
    exact hknot (mem_union_right _ (mem_filter.mpr ⟨hk, hn⟩))
  let candidates := {k : ℕ | 1 ≤ k ∧ k ∉ xs ∧ Squarefree (xs.sum+k)}
  have hmem : k ∈ candidates := ⟨hkpos, hfresh, hsq⟩
  exact ⟨(Nat.sInf_le hmem).trans hkle, Nat.sInf_mem ⟨k, hmem⟩⟩

theorem prefix_length (n : ℕ) : (murthyPrefix n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [murthyPrefix, ih]

/-- The accumulated sum of the first `n` terms has a quadratic upper bound. -/
theorem prefix_sum_le (n : ℕ) : (murthyPrefix n).sum ≤ 2*n*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := (next_spec_of_sum_le (murthyPrefix n) (by simpa [prefix_length] using ih)).1
    rw [prefix_length] at h
    change murthyNext (murthyPrefix n) + (murthyPrefix n).sum ≤ 2*(n+1)*(n+1+1)
    have he : 2*n*(n+1) + 4*(n+1) = 2*(n+1)*(n+1+1) := by ring
    omega

/-- With zero-based indexing, the term at index `n` is at most `4*(n+1)`. -/
theorem term_le (n : ℕ) : murthyTerm n ≤ 4*(n+1) := by
  simpa [murthyTerm, prefix_length] using
    (next_spec_of_sum_le (murthyPrefix n) (by simpa [prefix_length] using prefix_sum_le n)).1

private theorem prefix_nodup (n : ℕ) : (murthyPrefix n).Nodup := by
  induction n with
  | zero => simp [murthyPrefix]
  | succ n ih =>
    have h := next_spec_of_sum_le (murthyPrefix n) (by simpa [prefix_length] using prefix_sum_le n)
    exact List.nodup_cons.mpr ⟨h.2.2.1, ih⟩

private theorem prefix_subset_interval (n : ℕ) :
    (murthyPrefix n).toFinset ⊆ Icc 1 (4*n) := by
  induction n with
  | zero => simp [murthyPrefix]
  | succ n ih =>
    have h := next_spec_of_sum_le (murthyPrefix n) (by simpa [prefix_length] using prefix_sum_le n)
    intro x hx
    have hx' := List.mem_toFinset.mp hx
    change x ∈ murthyNext (murthyPrefix n) :: murthyPrefix n at hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact mem_Icc.mpr ⟨h.2.1, by simpa [prefix_length] using h.1⟩
    · obtain ⟨hxpos, hxle⟩ := mem_Icc.mp (ih (List.mem_toFinset.mpr hx'))
      exact mem_Icc.mpr ⟨hxpos, by omega⟩

private theorem occurs_of_mem_prefix {x : ℕ} (n : ℕ) (hx : x ∈ murthyPrefix n) :
    ∃ j < n, murthyTerm j = x := by
  induction n with
  | zero => simp [murthyPrefix] at hx
  | succ n ih =>
    change x ∈ murthyNext (murthyPrefix n) :: murthyPrefix n at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · obtain ⟨j, hj, he⟩ := ih hx
      exact ⟨j, hj.trans (Nat.lt_succ_self n), he⟩

/-- Among the first `B` positive integers at least `B / 4` occur. -/
theorem occurs_card_lower (B : ℕ) :
    letI := Classical.propDecidable
    B / 4 ≤ #{k ∈ Icc 1 B | ∃ j, murthyTerm j = k} := by
  classical
  let n := B / 4
  have hcount : #((murthyPrefix n).toFinset) = n := by
    rw [List.toFinset_card_of_nodup (prefix_nodup n), prefix_length]
  have hs : (murthyPrefix n).toFinset ⊆ {k ∈ Icc 1 B | ∃ j, murthyTerm j = k} := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp (prefix_subset_interval n hx)
    obtain ⟨j, _, he⟩ := occurs_of_mem_prefix n (List.mem_toFinset.mp hx)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans ?_⟩, ⟨j, he⟩⟩
    simpa [n, Nat.mul_comm] using Nat.div_mul_le_self B 4
  exact hcount.ge.trans (card_le_card hs)

#print axioms bad_offsets_card
#print axioms prefix_sum_le
#print axioms term_le
#print axioms occurs_card_lower

end Murthy
