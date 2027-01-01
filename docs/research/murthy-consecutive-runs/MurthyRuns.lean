import Target
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

namespace MurthyRuns

private theorem next_spec (xs : List ℕ) :
    1 ≤ murthyNext xs ∧ murthyNext xs ∉ xs ∧ Squarefree (xs.sum + murthyNext xs) := by
  have bounded : ∀ k ∈ xs, k ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · simp
      · simp only [List.sum_cons]
        exact (ih k hk).trans (Nat.le_add_left _ _)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * xs.sum + 1)
  let candidates := {k : ℕ | 1 ≤ k ∧ k ∉ xs ∧ Squarefree (xs.sum + k)}
  have hmem : p - xs.sum ∈ candidates := by
    refine ⟨by omega, fun h => ?_, ?_⟩
    · have := bounded _ h
      omega
    · have he : xs.sum + (p - xs.sum) = p := by omega
      rw [he]
      exact hprime.squarefree
  exact Nat.sInf_mem ⟨_, hmem⟩

private theorem next_of_used (xs : List ℕ) (k : ℕ) (hpos : 1 ≤ k)
    (hnew : k ∉ xs) (hsq : Squarefree (xs.sum + k))
    (hused : ∀ j, 1 ≤ j → j < k → j ∈ xs) : murthyNext xs = k := by
  apply le_antisymm (Nat.sInf_le (s := {k : ℕ | 1 ≤ k ∧ k ∉ xs ∧
    Squarefree (xs.sum + k)}) ⟨hpos, hnew, hsq⟩)
  by_contra! h
  exact (next_spec xs).2.1 (hused _ (next_spec xs).1 h)

private theorem squarefree_of_small (m : ℕ) (hm : 0 < m) (h21 : m ≤ 21)
    (h4 : m % 4 ≠ 0) (h9 : m % 9 ≠ 0) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have hp2 := hp.two_le
  have hle := Nat.le_of_dvd hm hdiv
  have hp4 : p ≤ 4 := by
    by_contra! h
    have h25 : 25 ≤ p*p := Nat.mul_le_mul h h
    omega
  interval_cases p
  · exact h4 (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  · exact h9 (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  · exact (by decide : ¬Nat.Prime 4) hp

private theorem first_prefixes (j : ℕ) (hj : j ≤ 6) :
    murthyPrefix j = (List.range' 1 j).reverse := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjBound : j ≤ 5 := by omega
    have hprev := ih (by omega : j ≤ 6)
    have hnext : murthyNext (murthyPrefix j) = j+1 := by
      rw [hprev]
      apply next_of_used _ _ (by omega)
      · simp [List.mem_range'_1, Nat.add_comm]
      · apply squarefree_of_small <;> interval_cases j <;> decide
      · intro k hk hlt
        simp only [List.mem_reverse, List.mem_range'_1]
        omega
    change murthyNext (murthyPrefix j) :: murthyPrefix j = _
    rw [hnext, hprev]
    interval_cases j <;> rfl

theorem initial_six (i : ℕ) (hi : i < 6) : murthyTerm i = i+1 := by
  have h := first_prefixes (i+1) (by omega)
  have hprev := first_prefixes i (by omega)
  change murthyTerm i :: murthyPrefix i = _ at h
  rw [hprev] at h
  interval_cases i <;> exact (List.cons.inj h).1

private noncomputable def prefixSum (n : ℕ) : ℕ := (murthyPrefix n).sum

private theorem prefix_sum_step (n : ℕ) :
    prefixSum (n+1) = prefixSum n + murthyTerm n := by
  change murthyTerm n + prefixSum n = prefixSum n + murthyTerm n
  exact Nat.add_comm _ _

private theorem prefix_squarefree (n : ℕ) (hn : 0 < n) : Squarefree (prefixSum n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  rw [prefix_sum_step]
  exact (next_spec (murthyPrefix j)).2.2

private theorem progression_sum (n a d t : ℕ)
    (h : ∀ i < t, murthyTerm (n+i) = a+d*i) :
    2 * prefixSum (n+t) + d*t = 2 * prefixSum n + 2*t*a + d*t*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have prev := ih (fun i hi => h i (by omega))
    have ht := h t (by omega)
    change 2 * prefixSum ((n+t)+1) + d*(t+1) = 2 * prefixSum n + 2*(t+1)*a + d*(t+1)*(t+1)
    rw [prefix_sum_step, ht]
    calc
      _ = (2 * prefixSum (n+t) + d*t) + (2*a + 2*d*t + d) := by ring
      _ = _ := by rw [prev]; ring

private theorem residue_witness :
    ∀ s a d : Fin 4, d.val % 2 = 1 →
      ∃ j : Fin 8, 4 ∣ (s.val + j.val*a.val + (j.val*(j.val-1)/2)*d.val) := by
  decide

private theorem progression_hits_four (n a d : ℕ) (hd : d % 2 = 1)
    (h : ∀ i < 7, murthyTerm (n+i) = a+d*i) :
    ∃ j ≤ 7, 4 ∣ prefixSum (n+j) := by
  let s := prefixSum n
  obtain ⟨j, hj⟩ := residue_witness ⟨s%4, Nat.mod_lt _ (by decide)⟩
    ⟨a%4, Nat.mod_lt _ (by decide)⟩ ⟨d%4, Nat.mod_lt _ (by decide)⟩ (by
      change (d%4)%2 = 1
      omega)
  have hmax : j.val ≤ 7 := by omega
  have total := progression_sum n a d j.val (fun i hi => h i (by omega))
  refine ⟨j.val, hmax, ?_⟩
  change 4 ∣ (s%4 + j.val*(a%4) + (j.val*(j.val-1)/2)*(d%4)) at hj
  change 2*prefixSum (n+j.val)+d*j.val = 2*s+2*j.val*a+d*j.val*j.val at total
  generalize hval : j.val = k at hj total ⊢
  have hk : k ≤ 7 := by omega
  rw [Nat.dvd_iff_mod_eq_zero] at hj ⊢
  interval_cases k <;> omega

private theorem not_squarefree_of_four_dvd (m : ℕ) (h : 4 ∣ m) :
    ¬ Squarefree m := by
  intro hsq
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two) (by simpa using h)

/-- A block of seven terms cannot be an arithmetic progression with odd step. -/
theorem no_seven_odd_progression (n a d : ℕ) (hd : d % 2 = 1) :
    ¬ (∀ i < 7, murthyTerm (n+i) = a+d*i) := by
  intro h
  by_cases hn : n = 0
  · subst n
    have ha : a = 1 := by
      have hzero := h 0 (by decide)
      have initial := initial_six 0 (by decide)
      simpa using hzero.symm.trans initial
    have hs : prefixSum 0 = 0 := rfl
    rcases (show d % 4 = 1 ∨ d % 4 = 3 by omega) with h1 | h3
    · have hsum := progression_sum 0 a d 7 h
      have hfour : 4 ∣ prefixSum 7 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        simp [ha, hs] at hsum
        omega
      exact not_squarefree_of_four_dvd _ hfour (prefix_squarefree 7 (by decide))
    · have hsum := progression_sum 0 a d 3 (fun i hi => h i (by omega))
      have hfour : 4 ∣ prefixSum 3 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        simp [ha, hs] at hsum
        omega
      exact not_squarefree_of_four_dvd _ hfour (prefix_squarefree 3 (by decide))
  · obtain ⟨j, _, hj⟩ := progression_hits_four n a d hd h
    exact not_squarefree_of_four_dvd _ hj (prefix_squarefree (n+j) (by omega))

/-- The length-six increasing run in the source is optimal. -/
theorem no_seven_consecutive (n a : ℕ) :
    ¬ (∀ i < 7, murthyTerm (n+i) = a+i) := by
  simpa using no_seven_odd_progression n a 1 (by decide)

end MurthyRuns
