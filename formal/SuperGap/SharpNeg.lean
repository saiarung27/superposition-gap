import SuperGap.SignedLimit
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Below the threshold every network fails

* `sparse_fails`: 0/1 codes with `p n ≤ a log m`, `a < 1`: everything fails in the limit.
* `thresholdCS_upper`: for ±1 codes, no nonnegative output (so no ReLU network) is read
  correctly with probability above `(1 - (1 - p/2)ⁿ)^m`.
* `sparseS_fails`: for ±1 codes with `p n ≤ a log m`, `a < 2`, every network fails in the limit.
-/

/-- `(1 - (1-p)ⁿ)^m → 0` when `p n ≤ a log m` with `a < 1` and `p` is small. -/
lemma est_sparse_gen {x p a : ℝ} (m n : ℕ) (hm : (m : ℝ) = Real.exp x) (hx : 0 ≤ x)
    (ha0 : 0 < a) (ha : a < 1) (hp0 : 0 ≤ p) (hp : p ≤ (1 - a) / 2) (hL : p * n ≤ a * x) :
    (1 - (1 - p) ^ n) ^ m ≤ 1 * x ^ 0 * Real.exp (-((1 - a) / 2 * x)) := by
  have hp1 : 0 < 1 - p := by linarith
  have h1 : Real.exp (-(p / (1 - p))) ≤ 1 - p := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hp1]
    have := Real.add_one_le_exp (p / (1 - p))
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have h2 : Real.exp (-((1 + a) / 2 * x)) ≤ (1 - p) ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 n)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h3 : (n : ℝ) * (p / (1 - p)) ≤ (1 + a) / 2 * x := by
      rw [← mul_div_assoc, div_le_iff₀ hp1]
      have h4 : a ≤ (1 + a) / 2 * (1 - p) := by nlinarith
      calc (n : ℝ) * p = p * n := by ring
        _ ≤ a * x := hL
        _ ≤ (1 + a) / 2 * (1 - p) * x := mul_le_mul_of_nonneg_right h4 hx
        _ = _ := by ring
    linarith
  set b := (1 - p) ^ n
  have hb1 : b ≤ 1 := pow_le_one₀ hp1.le (by linarith)
  have h4 : (1 - b) ^ m ≤ Real.exp (-(m * b)) := by
    have := Real.add_one_le_exp (-b)
    refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 - b ≤ Real.exp (-b)) m).trans
      (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine h4.trans ?_
  rw [pow_zero, mul_one, one_mul]
  apply Real.exp_le_exp.mpr
  have h5 : Real.exp ((1 - a) / 2 * x) ≤ m * b := by
    rw [hm]
    calc _ = Real.exp x * Real.exp (-((1 + a) / 2 * x)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have := Real.add_one_le_exp ((1 - a) / 2 * x)
  linarith

/-- **0/1 codes below `log m`: every network, and every function, fails.** -/
theorem sparse_fails {a : ℝ} (ha0 : 0 < a) (ha : a < 1) : ∀ η > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (n : ℕ) (p q : ℝ), 0 ≤ p → p ≤ (1 - a) / 2 → 0 ≤ q → q ≤ 1 → p * n ≤ a * Real.log m →
      ∀ (π : Equiv.Perm (Fin m)) (v : ℕ), 1 ≤ v →
      Pr2 p q (fun c h : Fin m → Fin n → Bool => ∃ y : Finset (Fin m) → Fin n → ℤ,
        ∀ A : Finset (Fin m), A.card ≤ v → ∀ j, thr (y A) (c j) ↔ j ∈ A.image π) ≤ η := by
  intro η hη
  obtain ⟨X, hX⟩ := ev_poly_le 1 0 (a := (1 - a) / 2) (η := η) (by linarith) hη
  refine ⟨⌈Real.exp (max X 0)⌉₊, fun m hm n p q hp0 hp hq0 hq1 hL π v hv => ?_⟩
  have hm0 : Real.exp (max X 0) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm0
  have hx : max X 0 ≤ Real.log m := by rw [Real.le_log_iff_exp_le hmpos]; exact hm0
  have h1 := thresholdD_upper (n := n) (κ := Fin m) (q := q) hp0 (by linarith) hq0 hq1 π hv
  rw [Fintype.card_fin] at h1
  exact h1.trans ((est_sparse_gen m n (Real.exp_log hmpos).symm ((le_max_right _ _).trans hx)
    ha0 ha hp0 hp hL).trans (hX _ ((le_max_left _ _).trans hx)))

section SignedNeg
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- A ±1 column without a `+1` entry is never read from a nonnegative output. -/
theorem no_plus_unreadable (x g : δ → Bool) (y : δ → ℤ) (hy : ∀ i, 0 ≤ y i)
    (h : ones (fun i => x i && g i) = 0) : ¬ thrS y x g := by
  rintro ⟨h1, h2⟩
  have hz := (ones_eq_zero _).mp h
  have hs : ∑ i, sgnv x g i * y i ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    have hi : (x i && g i) = false := congrFun hz i
    unfold sgnv
    cases hxi : x i <;> cases hgi : g i <;> simp_all
  omega
end SignedNeg

section SignedUpper
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
open Classical

/-- **±1 codes: no nonnegative output does better than `(1 - (1 - p/2)ⁿ)^m`.** -/
theorem thresholdCS_upper {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (π : Equiv.Perm κ) {v : ℕ} (hv : 1 ≤ v) :
    Pr3 p q (fun c g h : κ → Fin n → Bool => ∃ y : Finset κ → Fin n → ℤ, (∀ A i, 0 ≤ y A i) ∧
        ∀ A : Finset κ, A.card ≤ v → ∀ j, thrS (y A) (c j) (g j) ↔ j ∈ A.image π)
      ≤ (1 - (1 - p * (1 / 2)) ^ n) ^ Fintype.card κ := by
  refine (Pr3_mono hp0 hp1 hq0 hq1
    (S := fun c g _ => ¬ ∃ j, ones (meet c g j) = 0) ?_).trans ?_
  · rintro c g h ⟨y, hy0, hy⟩ ⟨j, hj⟩
    have h1 : thrS (y {π.symm j}) (c j) (g j) :=
      (hy {π.symm j} (by simpa using hv) j).mpr (by simp)
    exact no_plus_unreadable (c j) (g j) _ (hy0 _) hj h1
  · have h0 := Pr_no_zero (κ := κ) (δ := Fin n) (p * (1 / 2))
    rw [Fintype.card_fin] at h0
    refine le_of_eq (Eq.trans ?_ h0)
    rw [Pr_eq, ← meet_code_law p (1 / 2)
      (fun d : κ → Fin n → Bool => if ¬ ∃ j, ones (d j) = 0 then (1 : ℝ) else 0)]
    unfold Pr3 Pr2
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun g _ => ?_
    rw [Pr_const' q (¬ ∃ j, ones (meet c g j) = 0), mul_assoc]

/-- The outputs of a ReLU network with at least one layer are nonnegative. -/
lemma net_eval_nonneg {D w : ℕ} (hD : 0 < D) (N : Net D w) (z : Fin w → ℤ) (i : Fin w) :
    0 ≤ N.eval z i := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  unfold Net.eval
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact le_max_right _ _

/-- So no ReLU network, of any depth `D ≥ 1`, width and size, beats that probability on ±1 codes. -/
theorem thresholdCS_upper_net {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (π : Equiv.Perm κ) {v D w : ℕ} (hv : 1 ≤ v) (hD : 0 < D) (rd : Fin n → Fin w)
    (enc : (κ → Fin n → Bool) → Finset κ → Fin w → ℤ) :
    Pr3 p q (fun c g h : κ → Fin n → Bool => ∃ N : Net D w,
        ∀ A : Finset κ, A.card ≤ v → ∀ j,
          thrS (fun i => N.eval (enc h A) (rd i)) (c j) (g j) ↔ j ∈ A.image π)
      ≤ (1 - (1 - p * (1 / 2)) ^ n) ^ Fintype.card κ :=
  (Pr3_mono hp0 hp1 hq0 hq1 fun c g h ⟨N, hN⟩ =>
    ⟨fun A i => N.eval (enc h A) (rd i), fun A i => net_eval_nonneg hD N _ _, hN⟩).trans
    (thresholdCS_upper hp0 hp1 hq0 hq1 π hv)
end SignedUpper

/-- **±1 codes below `2 log m`: every nonnegative output fails.** -/
theorem sparseS_fails {a : ℝ} (ha0 : 0 < a) (ha : a < 2) : ∀ η > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (n : ℕ) (p q : ℝ), 0 ≤ p → p ≤ (2 - a) / 2 → 0 ≤ q → q ≤ 1 → p * n ≤ a * Real.log m →
      ∀ (π : Equiv.Perm (Fin m)) (v : ℕ), 1 ≤ v →
      Pr3 p q (fun c g h : Fin m → Fin n → Bool => ∃ y : Finset (Fin m) → Fin n → ℤ,
        (∀ A i, 0 ≤ y A i) ∧
        ∀ A : Finset (Fin m), A.card ≤ v → ∀ j, thrS (y A) (c j) (g j) ↔ j ∈ A.image π) ≤ η := by
  intro η hη
  obtain ⟨X, hX⟩ := ev_poly_le 1 0 (a := (1 - a / 2) / 2) (η := η) (by linarith) hη
  refine ⟨⌈Real.exp (max X 0)⌉₊, fun m hm n p q hp0 hp hq0 hq1 hL π v hv => ?_⟩
  have hm0 : Real.exp (max X 0) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm0
  have hx : max X 0 ≤ Real.log m := by rw [Real.le_log_iff_exp_le hmpos]; exact hm0
  have h1 := thresholdCS_upper (n := n) (κ := Fin m) (q := q) hp0 (by linarith) hq0 hq1 π hv
  rw [Fintype.card_fin] at h1
  exact h1.trans ((est_sparse_gen (a := a / 2) m n (Real.exp_log hmpos).symm
    ((le_max_right _ _).trans hx) (by linarith) (by linarith) (by positivity) (by linarith)
    (by linarith)).trans (hX _ ((le_max_left _ _).trans hx)))

end SuperGap
