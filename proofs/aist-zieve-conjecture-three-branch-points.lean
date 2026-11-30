/-!
# Counterexample to Zieve's conjecture for three branch points (d = 11)

Discovered computationally by Axel Bas Davies and Gemini 4 Neon.
-/

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.GCDMonoid.Multiset
import Mathlib.Data.Rat.Defs

namespace OMA.S_aist_zieve_conjecture_three_branch_points

def Branch (d : ℕ) (l : Multiset ℕ) : Prop :=
  (∀ n ∈ l, 0 < n) ∧ l.sum = d ∧ (∃ n ∈ l, 1 < n) ∧ l.gcd = 1

def fullCycleType {d : ℕ} (p : Equiv.Perm (Fin d)) : Multiset ℕ :=
  p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1

def Transitive {d : ℕ} (x y z : Equiv.Perm (Fin d)) : Prop :=
  ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin d))), g i = j

theorem main : ∀ (d : ℕ), 2 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    (∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  sorry

end OMA.S_aist_zieve_conjecture_three_branch_points

open OMA.S_aist_zieve_conjecture_three_branch_points

-- 1. Define the counterexample multisets discovered via Numba
def a_bad : Multiset ℕ := {4, 3, 2, 2}
def b_bad : Multiset ℕ := {2, 2, 2, 2, 2, 1}
def c_bad : Multiset ℕ := {4, 4, 3}

-- 2. State the negation of the theorem
theorem zieve_is_false : ¬ OMA.S_aist_zieve_conjecture_three_branch_points.main := by
  intro h_main
  have h_spec := h_main 11 (by decide) a_bad b_bad c_bad 
    (by decide) (by decide) (by decide) 
    (by use 0; decide) (by decide)
  revert h_spec
  decide