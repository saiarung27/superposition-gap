import SuperGap.TypicalMain
import SuperGap.AndMain
/-! Checks for Theorems I and J: the notions are not empty, and the axioms used. -/
open Finset
namespace SuperGap.Typ

/-- With one neuron per feature every permutation has an exact one-layer step, so also a noisy one: `Exact` and `Noisy` can be met. -/
example (m : ℕ) : ∃ φ : Fin m → Fin m → ℤ, Range φ 1 ∧ Function.Injective φ ∧ ∀ π, Exact φ φ π ∧ Noisy φ φ π := by
  have h : ∀ π : Equiv.Perm (Fin m), Exact (fun j i : Fin m => if j = i then (1 : ℤ) else 0) (fun j i => if j = i then 1 else 0) π := by
    intro π
    refine ⟨fun _ x => x, fun i p => if π p = i then 1 else 0, fun _ => 0, fun _ => monotone_id, fun j i => ?_⟩
    simp
  refine ⟨fun j i => if j = i then 1 else 0, fun j k i => ?_, fun j k hjk => ?_, fun π => ⟨h π, (h π).noisy⟩⟩
  · simp only; split_ifs <;> simp
  · have := congrFun hjk j; simp at this; exact this.symm

end SuperGap.Typ

#print axioms SuperGap.Typ.fraction_le
#print axioms SuperGap.Typ.most_permutations_fail
#print axioms SuperGap.Typ.chain
#print axioms SuperGap.Typ.changing_formats
#print axioms SuperGap.And2.and_step
#print axioms SuperGap.And2.and_two_layers
