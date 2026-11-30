/-!
# Counterexample to Zieve's conjecture for three branch points (d = 11)

Discovered computationally by Axel Bas Davies and Gemini 4 Neon.
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.GCDMonoid.Multiset
import Mathlib.Data.Rat.Defs

namespace OMA.S_aist_zieve_conjecture_three_branch_points

def Branch (d : â„•) (l : Multiset â„•) : Prop :=
  (âˆ€ n âˆˆ l, 0 < n) âˆ§ l.sum = d âˆ§ (âˆƒ n âˆˆ l, 1 < n) âˆ§ l.gcd = 1

def fullCycleType {d : â„•} (p : Equiv.Perm (Fin d)) : Multiset â„• :=
  p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1

def Transitive {d : â„•} (x y z : Equiv.Perm (Fin d)) : Prop :=
  âˆ€ i j : Fin d, âˆƒ g âˆˆ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin d))), g i = j

theorem main : âˆ€ (d : â„•), 2 â‰¤ d â†’ âˆ€ a b c : Multiset â„•,
    Branch d a â†’ Branch d b â†’ Branch d c â†’
    (âˆƒ h : â„•, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) â†’
    ((1 - 1 / (a.lcm : â„š)) + (1 - 1 / (b.lcm : â„š)) + (1 - 1 / (c.lcm : â„š)) â‰  2) â†’
    âˆƒ x y z : Equiv.Perm (Fin d), fullCycleType x = a âˆ§ fullCycleType y = b âˆ§
      fullCycleType z = c âˆ§ x * y * z = 1 âˆ§ Transitive x y z := by
  sorry

end OMA.S_aist_zieve_conjecture_three_branch_points