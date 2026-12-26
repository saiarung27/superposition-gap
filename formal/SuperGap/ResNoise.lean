import SuperGap.ResAny
/-!
# Small errors in the state are removed completely

With four ReLUs in place of three the bump is flat around every integer: `flat y = 1` for `|y| ≤ 1/4` and `flat y = 0` for `y` within `1/4` of any
other integer. So a step maps every real vector close enough to a state to the exact next state.
-/
set_option linter.deprecated false
open Finset
namespace SuperGap.Res
open SuperGap.Depth SuperGap.Edge SuperGap.And2
set_option linter.unusedSectionVars false

variable {m P Q v r κ : ℕ} {K : Bool → Fin m → Fin P}

/-- The rectified linear unit on real numbers. -/
noncomputable def rl (z : ℝ) : ℝ := max z 0

/-- Offsets and output weights of the four units. -/
noncomputable def off : Fin 4 → ℝ := ![3 / 4, 1 / 4, -1 / 4, -3 / 4]
noncomputable def cf4 : Fin 4 → ℝ := ![2, -2, -2, 2]

lemma flat_eq {y : ℝ} {k : ℤ} (h : |y - k| ≤ 1 / 4) : ∑ t, cf4 t * rl (y + off t) = if k = 0 then 1 else 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [Fin.sum_univ_four]
  simp only [cf4, off, rl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    rw [if_neg hk.ne, max_eq_right, max_eq_right, max_eq_right, max_eq_right] <;> linarith
  · subst hk; simp only [Int.cast_zero, sub_zero] at h1 h2
    rw [if_pos rfl, max_eq_left, max_eq_left, max_eq_right, max_eq_right] <;> linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [if_neg hk.ne', max_eq_left, max_eq_left, max_eq_left, max_eq_left] <;> linarith

/-- One layer of `h` ReLU units followed by a linear map, with input weights at most `W` and output weights at most `2`. -/
def Block (h : ℕ) (W : ℝ) (f : (V Q P → ℝ) → V Q P → ℝ) : Prop :=
  ∃ (A : V Q P → Fin h → ℝ) (B : Fin h → V Q P → ℝ) (c : Fin h → ℝ), (∀ x i, |A x i| ≤ 2) ∧ (∀ i y, |B i y| ≤ W) ∧
    ∀ x i, f x i = ∑ t, A i t * rl (∑ y, B t y * x y + c t)

/-- The largest error that is removed. -/
noncomputable def eps (Q P r : ℕ) : ℝ := 1 / (24 * Q * P * ((P : ℝ) ^ 2) ^ (r + 1))

/-- **A good step cleans its input.** -/
theorem clean_step (hvQ : v ≤ Q) (hK : ∀ j k : Fin m, (∀ b, K b j = K b k) → j = k) (sl : Fin Q ≃ (Fin (r + 1) → Fin v))
    (L : Layer (Fin m) (r + 1)) (hL : Good K κ L) :
    ∃ f : (V Q P → ℝ) → V Q P → ℝ, Block (16 * (Q * 2 ^ Q) * κ * P) (3 * ((P : ℝ) ^ 2) ^ (r + 1)) f ∧
      ∀ g : Fin Q → Option (Fin m), Distinct g → (active g).card ≤ v → ∃ g' : Fin Q → Option (Fin m), Distinct g' ∧ active g' = gate L (active g) ∧
        ∀ x : V Q P → ℝ, (∀ y, |x y - st K g y| ≤ eps Q P r) → ∀ i, f x i = st K g' i := by
  classical
  obtain ⟨rk, hrk⟩ := exists_rk (v := v) hvQ
  obtain ⟨T, hT, hT1, hT2⟩ := exists_T hL
  have hc : Fintype.card (V Q P × U Q κ × Fin 4) = 16 * (Q * 2 ^ Q) * κ * P := by simp [V, U, Fintype.card_prod]; ring
  let e : V Q P × U Q κ × Fin 4 ≃ Fin (16 * (Q * 2 ^ Q) * κ * P) := Fintype.equivFinOfCardEq hc
  let y₀ : (V Q P → ℝ) → V Q P → U Q κ → ℝ := fun x i z => bi sl rk i z + ∑ y, (wt K sl rk L T i z y : ℝ) * x y
  refine ⟨fun x i => ∑ z : U Q κ, ∑ t, cf4 t * rl (y₀ x i z + off t), ?_, ?_⟩
  · refine ⟨fun i t => if (e.symm t).1 = i then cf4 (e.symm t).2.2 else 0, fun t y => wt K sl rk L T (e.symm t).1 (e.symm t).2.1 y,
      fun t => bi sl rk (e.symm t).1 (e.symm t).2.1 + off (e.symm t).2.2, ?_, ?_, ?_⟩
    · intro i t; dsimp only; split_ifs
      · generalize (e.symm t).2.2 = s; fin_cases s <;> simp [cf4]
      · simp
    · intro t y
      have := wt_abs (sl := sl) (rk := rk) hT (e.symm t).1 (e.symm t).2.1 y
      dsimp only; exact_mod_cast this
    · intro x i
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply]
      symm
      rw [Fintype.sum_prod_type, sum_eq_single i]
      · rw [Fintype.sum_prod_type (γ := ℝ)]
        refine sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_
        simp only [if_true, y₀]; congr 2; ring
      · intro j _ hj; exact sum_eq_zero fun z _ => by simp [hj]
      · intro h; exact absurd (mem_univ _) h
  · intro g hg hv
    obtain ⟨a, b⟩ := out'_spec (sl := sl) (L := L) hrk hg hv
    refine ⟨_, a, b, fun x hx i => ?_⟩
    have hP : 0 < P := by have := i.2.2.isLt; omega
    have hQ : 0 < Q := by have := i.1.isLt; omega
    have key : ∀ z, |y₀ x i z - rdg K sl rk L T i z g| ≤ 1 / 4 := by
      intro z
      have e1 : y₀ x i z - rdg K sl rk L T i z g = ∑ y, (wt K sl rk L T i z y : ℝ) * (x y - st K g y) := by
        simp only [y₀, rdg, mul_sub, sum_sub_distrib]; push_cast; ring
      rw [e1]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _y : V Q P, 3 * ((P : ℝ) ^ 2) ^ (r + 1) * eps Q P r := sum_le_sum fun y _ => by
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast wt_abs (sl := sl) (rk := rk) hT i z y) (hx y) (abs_nonneg _) (by positivity)
        _ = 1 / 4 := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            have : (Fintype.card (V Q P) : ℝ) = 2 * Q * P := by simp [V, Fintype.card_prod]; ring
            have hP' : (P : ℝ) ≠ 0 := by positivity
            have hQ' : (Q : ℝ) ≠ 0 := by positivity
            rw [this, eps]; field_simp; norm_num
    have h2 := hidden_step (sl := sl) (rk := rk) hK hT hT1 hT2 g i
    simp only [tent] at h2
    calc _ = ∑ z : U Q κ, (if rdg K sl rk L T i z g = 0 then (1 : ℝ) else 0) := sum_congr rfl fun z _ => flat_eq (key z)
      _ = _ := by rw [← h2]; push_cast; rfl

/-- **Stacks with noise.** Before every step an error of size at most `eps` may be added to every number of the state. The state after every
step is exact. -/
theorem clean_stack (hvQ : v ≤ Q) (hK : ∀ j k : Fin m, (∀ b, K b j = K b k) → j = k) (sl : Fin Q ≃ (Fin (r + 1) → Fin v)) :
    ∀ Ls : List (Layer (Fin m) (r + 1)), (∀ L ∈ Ls, Good K κ L) →
    ∃ fs : List ((V Q P → ℝ) → V Q P → ℝ), fs.length = Ls.length ∧ (∀ f ∈ fs, Block (16 * (Q * 2 ^ Q) * κ * P) (3 * ((P : ℝ) ^ 2) ^ (r + 1)) f) ∧
      ∀ noise : ℕ → V Q P → ℝ, (∀ t y, |noise t y| ≤ eps Q P r) → ∀ g : Fin Q → Option (Fin m), Distinct g → Fits v Ls (active g) →
        ∃ g' : Fin Q → Option (Fin m), Distinct g' ∧ active g' = run Ls (active g) ∧
          (fs.zipIdx.foldl (fun x p => p.1 (x + noise p.2)) fun y => (st K g y : ℝ)) = fun y => (st K g' y : ℝ) := by
  intro Ls
  induction Ls using List.reverseRecOn with
  | nil => intro _; exact ⟨[], rfl, by simp, fun noise _ g hg _ => ⟨g, hg, rfl, rfl⟩⟩
  | append_singleton Ls L ih =>
    intro hgood
    obtain ⟨fs, h1, h2, h3⟩ := ih fun M hM => hgood M (by simp [hM])
    obtain ⟨f, hf, hf'⟩ := clean_step hvQ hK sl L (hgood L (by simp))
    refine ⟨fs ++ [f], by simp [h1], ?_, fun noise hn g hg hfit => ?_⟩
    · intro f' hf''
      rcases List.mem_append.mp hf'' with h | h
      · exact h2 _ h
      · rw [List.mem_singleton.mp h]; exact hf
    · obtain ⟨g', a, b, c⟩ := h3 noise hn g hg (fits_snoc hfit)
      obtain ⟨g'', a', b', c'⟩ := hf' g' a (by rw [b]; exact (fits_snoc hfit).stop)
      refine ⟨g'', a', by rw [b', b, run_snoc], ?_⟩
      rw [List.zipIdx_append, List.foldl_append, c]
      simp only [List.zipIdx_singleton, List.foldl_cons, List.foldl_nil]
      funext i
      refine c' _ (fun y => ?_) i
      simp only [Pi.add_apply, add_sub_cancel_left]; exact hn _ y
end SuperGap.Res
