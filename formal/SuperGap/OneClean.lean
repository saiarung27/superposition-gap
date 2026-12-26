import SuperGap.OneMain
/-!
# Two layers per step remove errors of constant size

Every number of the state is a whole number. So a layer that rounds every number removes all errors of size up to `1 / 4`, and the next layer does the step.
-/
open Finset
noncomputable section
namespace SuperGap.One
variable {m C P : ℕ}

/-- The linear map after the rounding layer. -/
def RC {I : Type*} [DecidableEq I] (B : ℕ) (p : I) (u : I × Fin B × Bool) : ℝ := if p = u.1 then sg u.2.2 else 0

/-- A layer that rounds every number to the nearest whole number. -/
lemma round_step {I : Type*} [Fintype I] [DecidableEq I] (B : ℕ) (N : I → ℕ) (hN : ∀ p, N p ≤ B) (x e : I → ℝ) (hx : ∀ p, x p = N p) (he : ∀ p, |e p| ≤ 1 / 4) :
    layerOut (RC B) (fun u q => if q = u.1 then 1 else 0) (fun u => -((u.2.1 : ℕ) + 1 : ℝ) + bias u.2.2) (fun p => x p + e p) = x := by
  funext p
  have h1 : |x p + e p - (N p : ℝ)| ≤ 1 / 4 := by rw [hx p]; simpa using he p
  calc _ = ∑ i : Fin B, ramp (x p + e p - ((i : ℕ) + 1)) := by
        rw [layerOut, Fintype.sum_prod_type, sum_eq_single p]
        · rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => ?_
          rw [ramp_eq]
          refine sum_congr rfl fun b _ => ?_
          simp only [RC, if_true, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ]
          congr 2; ring
        · intro p' _ hp'; exact sum_eq_zero fun u _ => by simp [RC, Ne.symm hp']
        · intro h; exact absurd (mem_univ _) h
    _ = ∑ i : Fin B, (if (i : ℕ) < N p then (1 : ℝ) else 0) := sum_congr rfl fun i _ => ramp_count h1 i
    _ = x p := by
        rw [hx p, Fin.sum_univ_eq_sum_range (fun i => if i < N p then (1 : ℝ) else 0) B, ← sum_filter]
        have : (range B).filter (· < N p) = range (N p) := by
          ext i; simp only [mem_filter, mem_range]; have := hN p; omega
        rw [this]; simp

/-- The states of the gate network are whole numbers. -/
lemma ideal_nat {v : ℕ} (K : Fin C → Fin m → Fin P) (L : ℕ → GLayer m) {A : Finset (Fin m)} (hA : A.card ≤ v) (i : ℕ) :
    ∃ N : Fin C × Fin P → ℕ, (∀ p, N p ≤ v + 16) ∧ ∀ p, ideal K L A i p = N p := by
  cases i with
  | zero =>
    refine ⟨deg K A, fun p => ?_, fun p => st_eq K A p⟩
    have : deg K A p ≤ A.card := card_filter_le _ _
    omega
  | succ i =>
    have h : ∀ p (τ : Tab), ∃ n : ℕ, n ≤ 1 ∧ tv τ (min (cnt K (L i) (runs L A i) τ p) 3) - tv τ 0 = n := by
      intro p τ
      by_cases h0 : τ false false = true
      · have hz : cnt K (L i) (runs L A i) τ p = 0 := by
          have : ∀ b, srcG K (L i) τ p b = ∅ := fun b => by
            rw [srcG, filter_eq_empty_iff.mpr, image_empty]
            rintro k - ⟨-, hk⟩
            have := (L i).h0 k
            rw [hk, h0] at this; exact absurd this (by simp)
          simp [cnt, this]
        exact ⟨0, by omega, by rw [hz]; simp⟩
      · have ht : tv τ 0 = 0 := by simp [tv, h0]
        rw [ht, sub_zero]
        unfold tv; split_ifs
        · exact ⟨1, le_rfl, by simp⟩
        · exact ⟨0, by omega, by simp⟩
    choose f hf1 hf2 using h
    refine ⟨fun p => ∑ τ, f p τ, fun p => ?_, fun p => ?_⟩
    · calc ∑ τ, f p τ ≤ ∑ _τ : Tab, 1 := sum_le_sum fun τ _ => hf1 p τ
        _ = 16 := by simp [Tab]
        _ ≤ v + 16 := by omega
    · change outG K (L i) (runs L A i) p = _
      rw [outG]; push_cast; exact sum_congr rfl fun τ _ => hf2 p τ

/-- The states of a network with two layers per step: the first layer rounds, the second one computes. -/
def traj2 {I U : Type*} [Fintype I] [Fintype U] [DecidableEq I] (B : ℕ) (R : I → U → ℝ) (W : ℕ → U → I → ℝ) (c : ℕ → U → ℝ) (e : ℕ → I → ℝ) (x : I → ℝ) : ℕ → I → ℝ
  | 0 => x
  | t + 1 => layerOut R (W t) (c t) (layerOut (RC B) (fun u q => if q = u.1 then 1 else 0) (fun u => -((u.2.1 : ℕ) + 1 : ℝ) + bias u.2.2)
      fun p => traj2 B R W c e x t p + e t p)

/-- **Two layers per step.** In the format of `one_layer_per_step`, a layer that rounds (with `2 (v + 16)` units for each number of the state) and a layer that
computes run every program of gates, even if before every step an error of size up to `1 / 4` is added to every number of the state. -/
theorem two_layers_per_step (v F : ℕ) (hv : 0 < v) (hF : 0 < F) : ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∃ (C P : ℕ) (φ : Fin m → Fin C × Fin P → ℝ)
    (R₂ : Fin C × Fin P → UG C P → ℝ),
    0 < C ∧ C * P ≤ c * (Nat.sqrt m + 1) * (Nat.log 2 m + 3) ∧ (∀ j p, φ j p = 0 ∨ φ j p = 1) ∧ (∀ j, ∑ p, φ j p = C) ∧ (∀ p u, |R₂ p u| ≤ 2) ∧
    ∀ L : ℕ → GLayer m, (∀ t, (L t).Fan F) → ∃ (W : ℕ → UG C P → Fin C × Fin P → ℝ) (b : ℕ → UG C P → ℝ),
      (∀ t u p, |W t u p| ≤ 6 / C) ∧ (∀ t u, |b t u| ≤ 3) ∧
      ∀ A : Finset (Fin m), (∀ t, (runs L A t).card ≤ v) → ∀ e : ℕ → Fin C × Fin P → ℝ, (∀ t p, |e t p| ≤ 1 / 4) →
        ∀ t, ∑ p, |traj2 (v + 16) R₂ W b e (fun p => ∑ j ∈ A, φ j p) t p - ∑ j ∈ runs L A t, φ j p| ≤ C / 96 ∧
          ∀ k, (k ∈ runs L A t → 3 / 4 * (C : ℝ) ≤ ∑ p, φ k p * traj2 (v + 16) R₂ W b e (fun p => ∑ j ∈ A, φ j p) t p) ∧
            (k ∉ runs L A t → ∑ p, φ k p * traj2 (v + 16) R₂ W b e (fun p => ∑ j ∈ A, φ j p) t p ≤ 1 / 4 * (C : ℝ)) := by
  have hvF : 0 < v * F := Nat.mul_pos hv hF
  have hD1 := DD_ge (v := v) hF
  refine ⟨cc v F, by unfold cc TT; omega, fun m hm => ?_⟩
  obtain ⟨K, hE, hdeg⟩ := setup (DD v F) (v * F + 2) m (by omega) (by omega) hm
  have hr1 : 1 ≤ Nat.sqrt m + 1 := by omega
  have hdeg' : ∀ p, deg K univ p ≤ TT v F * (Nat.sqrt m + 1) := fun p => (hdeg p).le
  have hs1 : 2 * (TT v F * (Nat.sqrt m + 1)) + 1 ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by unfold TT; nlinarith
  have hs2 : v * F ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by nlinarith
  have hs3 : 2 ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by nlinarith
  have hC : 0 < DD v F * (Nat.log 2 m + 3) := Nat.mul_pos (by omega) (by omega)
  refine ⟨_, _, vec K, RG, hC, ?_, fun j p => ?_, fun j => ?_, RG_abs, fun L hL => ?_⟩
  · calc _ = DD v F * (6 * DD v F * (2 * TT v F + (v * F + 2))) * (Nat.sqrt m + 1) * (Nat.log 2 m + 3) := by unfold TT; ring
      _ ≤ _ := by gcongr; unfold cc; omega
  · unfold vec; split_ifs <;> simp
  · have := sum_vec K (fun _ => 1) j; simpa [val] using this
  · obtain ⟨W, b, h1, h2, h3⟩ := core_gate hv hF hC hE hs1 hs2 hdeg' (β := 1 / 36) le_rfl L hL
    refine ⟨W, b, h1, h2, fun A hA e he t => ?_⟩
    have e1 : ∀ t, traj2 (v + 16) RG W b e (st K A) t = ideal K L A t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        obtain ⟨N, hN1, hN2⟩ := ideal_nat (A := A) K L (hA 0) t
        rw [traj2, ih, round_step (v + 16) N hN1 _ _ hN2 (he t)]
        simpa using h3 A hA t _ (fun _ => 0) rfl (harmless_of_le le_rfl (by norm_num) (by simp))
    have hx := ideal_err hv hF hE hs2 hL hA t
    change ∑ p, |traj2 (v + 16) RG W b e (st K A) t p - st K (runs L A t) p| ≤ _ ∧
      ∀ k, (k ∈ runs L A t → _ ≤ ∑ p, vec K k p * traj2 (v + 16) RG W b e (st K A) t p) ∧ (k ∉ runs L A t → ∑ p, vec K k p * traj2 (v + 16) RG W b e (st K A) t p ≤ _)
    rw [e1]
    exact ⟨hx, fun k => read hE hs3 hD1 hv (hA t) hx k⟩

end SuperGap.One
