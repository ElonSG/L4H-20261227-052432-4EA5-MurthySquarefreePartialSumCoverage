import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Lattice.Nat

noncomputable def murthyNext (xs : List ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ∉ xs ∧ Squarefree (xs.sum + k)}

noncomputable def murthyPrefix : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let xs := murthyPrefix n
    murthyNext xs :: xs

noncomputable def murthyTerm (n : ℕ) : ℕ :=
  murthyNext (murthyPrefix n)

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, murthyTerm n = k
