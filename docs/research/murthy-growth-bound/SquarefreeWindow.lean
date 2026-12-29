import Mathlib

open Finset

namespace Murthy

/-- At most `width / q + 1` offsets can give a multiple of `q`. -/
private theorem multiples_count (s width q : ℕ) :
    #{x ∈ Icc 1 width | q ∣ s + x} ≤ width / q + 1 := by
  rw [← card_range (width / q + 1)]
  apply card_le_card_of_injOn (fun x => x / q) (t := range (width / q + 1))
  · intro x hx
    have hx := (mem_Icc.mp (mem_filter.mp hx).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx))
  · intro x hx y hy hxy
    change x / q = y / q at hxy
    have hdx := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2
    have hdy := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2
    have hmod : x % q = y % q := (hdx.trans hdy.symm).add_left_cancel' s
    have h1 := Nat.div_add_mod x q
    have h2 := Nat.div_add_mod y q
    rw [hxy, hmod] at h1
    exact h1.symm.trans h2

/-- The reciprocals of the squares of the first `n` odd integers starting at 3. -/
private theorem odd_reciprocals (n : ℕ) :
    (∑ j ∈ range n, (1 : ℚ) / ((2 : ℚ) * j + 3)^2)
      ≤ 1/4 - 1/(4*((n : ℚ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h1 : 0 < ((n : ℚ)+1) := by positivity
    have h2 : 0 < ((n : ℚ)+2) := by positivity
    have hp : 4*((n : ℚ)+1)*((n : ℚ)+2) ≤ (2*(n : ℚ)+3)^2 := by nlinarith
    have hle : (1 : ℚ) / (2*(n : ℚ)+3)^2 ≤ 1/(4*((n : ℚ)+1)*((n : ℚ)+2)) :=
      one_div_le_one_div_of_le (by positivity) hp
    calc
      _ ≤ (1/4 - 1/(4*((n : ℚ)+1))) + 1/(4*((n : ℚ)+1)*((n : ℚ)+2)) :=
        add_le_add ih hle
      _ = _ := by field_simp; ring

/-- Each indicated offset can be ruled out only by 2² or by an odd square
whose base appears among the first `n` odd integers starting at 3. -/
theorem bad_offsets_card (s width n : ℕ) (hbound : s + width ≤ (2*(n+1))^2) :
    (#{x ∈ Icc 1 width | ¬Squarefree (s+x)} : ℚ) ≤
      (width : ℚ)/2 + n + 1 := by
  let multiples (q : ℕ) := {x ∈ Icc 1 width | q^2 ∣ s+x}
  let oddMultiples (j : ℕ) := multiples (2*j+3)
  have hsub : {x ∈ Icc 1 width | ¬Squarefree (s+x)} ⊆
      multiples 2 ∪ (range n).biUnion oddMultiples := by
    intro x hx
    obtain ⟨hx, hbad⟩ := mem_filter.mp hx
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p, hp, hdiv⟩ := hbad
    have hxpos : 0 < s+x := by have := (mem_Icc.mp hx).1; omega
    by_cases he : p = 2
    · subst p
      exact mem_union_left _ (mem_filter.mpr ⟨hx, by simpa [pow_two] using hdiv⟩)
    · have hpodd : p % 2 = 1 := by
        obtain ⟨j, hj⟩ := hp.odd_of_ne_two he
        omega
      have hpl : 2 ≤ p := hp.two_le
      have hps : p*p ≤ (2*(n+1))^2 :=
        (Nat.le_of_dvd hxpos hdiv).trans ((Nat.add_le_add_left (mem_Icc.mp hx).2 s).trans hbound)
      have hpmax : p ≤ 2*(n+1) := by
        apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
        simpa [pow_two] using hps
      let j := (p-3)/2
      have hj : j < n := by dsimp [j]; omega
      have hrep : 2*j+3 = p := by dsimp [j]; omega
      apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨hx, by
        simpa [hrep, pow_two] using hdiv⟩⟩
  have hcard : #{x ∈ Icc 1 width | ¬Squarefree (s+x)} ≤
      #(multiples 2) + ∑ j ∈ range n, #(oddMultiples j) :=
    (card_le_card hsub).trans (card_union_le _ _ |>.trans <|
      Nat.add_le_add_left card_biUnion_le _)
  have hmult (q : ℕ) (hq : 0 < q) :
      (#(multiples q) : ℚ) ≤ (width : ℚ)/(q : ℚ)^2 + 1 := by
    have hd := multiples_count s width (q^2)
    have hcast : ((width / q^2 : ℕ) : ℚ) ≤ (width : ℚ)/(q : ℚ)^2 := by
      rw [le_div_iff₀ (show 0 < (q : ℚ)^2 by positivity)]
      have h' : width / q^2 * q^2 ≤ width := Nat.div_mul_le_self _ _
      exact_mod_cast h'
    exact (show (#(multiples q) : ℚ) ≤ ((width / q^2 : ℕ) : ℚ) + 1 by exact_mod_cast hd).trans
      (add_le_add_left hcast 1)
  have hsum : (∑ j ∈ range n, (#(oddMultiples j) : ℚ)) ≤ (width : ℚ)/4 + n := by
    calc
      _ ≤ ∑ j ∈ range n, ((width : ℚ)/(2*(j : ℚ)+3)^2 + 1) := by
        apply sum_le_sum
        intro j _
        simpa [oddMultiples, Nat.cast_add, Nat.cast_mul] using
          hmult (2*j+3) (by omega)
      _ = (width : ℚ)*(∑ j ∈ range n, 1/(2*(j : ℚ)+3)^2) + n := by
        simp [sum_add_distrib, mul_sum, div_eq_mul_inv]
      _ ≤ _ := by
        rw [show (width : ℚ)/4 = (width : ℚ)*(1/4) by ring]
        gcongr
        exact (odd_reciprocals n).trans
          (sub_le_self _ (show (0 : ℚ) ≤ 1/(4*((n : ℚ)+1)) by positivity))
  have htwo : (#(multiples 2) : ℚ) ≤ (width : ℚ)/4 + 1 := by
    simpa [pow_two, show (2 : ℚ) * 2 = 4 by norm_num] using hmult 2 (by decide)
  have ht : (#{x ∈ Icc 1 width | ¬Squarefree (s+x)} : ℚ) ≤
      (#(multiples 2) : ℚ) + ∑ j ∈ range n, (#(oddMultiples j) : ℚ) := by
    exact_mod_cast hcard
  linarith

end Murthy
