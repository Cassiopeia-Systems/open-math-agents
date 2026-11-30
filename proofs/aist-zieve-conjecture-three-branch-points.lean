import OMAStatements.S_aist_zieve_conjecture_three_branch_points

/-!
# Counterexample to Zieve's conjecture for three branch points (d = 11)

Discovered computationally by Axel Bas Davies and Gemini 4 Neon.
-/

def a_bad : Multiset ℕ := {4, 3, 2, 2}
def b_bad : Multiset ℕ := {2, 2, 2, 2, 2, 1}
def c_bad : Multiset ℕ := {4, 4, 3}

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_aist_zieve_conjecture_three_branch_points.main) := by
  intro h_main
  have h_spec := h_main 11 (by decide) a_bad b_bad c_bad
    (by decide) (by decide) (by decide)
    (by use 0; decide) (by decide)
  revert h_spec
  decide