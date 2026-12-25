import SuperGap.DepthMain
/-! Axioms of Theorem H, and a check that its hypotheses can be met. -/
open Finset
namespace SuperGap.Depth

/-- The hypothesis of the width bound is not empty: with one unit per feature every permutation has a one-layer step. -/
example (m : ℕ) : ∃ (φ : Fin m → Fin m → ℝ), Function.Injective φ ∧ OneLayer φ (fun _ x => max x 0) := by
  classical
  refine ⟨fun j i => if i = j then 1 else 0, fun j k h => ?_, fun π => ?_⟩
  · have := congrFun h j
    by_contra hne
    simp [hne] at this
  · refine ⟨fun i p => if i = π p then 1 else 0, fun _ => 0, fun j i => ?_⟩
    by_cases h : i = π j <;> simp [h]

#print axioms one_layer_width
#print axioms one_layer_width_limit
#print axioms one_layer_bits
#print axioms one_layer_fails
#print axioms two_steps
#print axioms stacking_two_layers
#print axioms two_layers_suffice
#print axioms least_depth_is_two
