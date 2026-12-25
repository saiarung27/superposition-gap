import SuperGap.SharpNet
open Finset
namespace SuperGap
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Theorem D, part 5: numerical estimates

Write `x = log m`, so `m = exp x`, and `L = p·n`. Every error term of `thresholdD_main` is
bounded by `C · x^k · exp(-a x)` with `a > 0`, uniformly over `0.9 x ≤ L ≤ x²`.
Constants: `V = v + 1`, `ε = 1/100`, `β = 4`, `r₀ = r₁ = 2V`, `r = 3`, `s = 1600 V`.
-/

open Real in
/-- `C · x^k · exp(-a x) → 0`. -/
lemma poly_exp_zero (C : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x : ℝ => C * x ^ k * Real.exp (-(a * x))) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Filter.Tendsto (fun x : ℝ => a * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop ha
  have h3 := (h1.comp h2).const_mul (C / a ^ k)
  rw [mul_zero] at h3
  refine h3.congr fun x => ?_
  simp only [Function.comp, mul_pow]
  field_simp

lemma ev_poly_le (C : ℝ) (k : ℕ) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ X : ℝ, ∀ x ≥ X, C * x ^ k * Real.exp (-(a * x)) ≤ η := by
  have := (poly_exp_zero C k ha).eventually (gt_mem_nhds hη)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp this
  exact ⟨X, fun x hx => (hX x hx).le⟩

lemma log4_gt : (1.386 : ℝ) < Real.log 4 := by
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]; linarith [Real.log_two_gt_d9]

lemma log100_lt : Real.log 100 < 4.86 := by
  have h1 : Real.log 100 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]

lemma pow_eq_exp {a : ℝ} (ha : 0 < a) (k : ℕ) : a ^ k = Real.exp (k * Real.log a) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log ha, Real.rpow_natCast]

lemma choose_mul_pow_le (M k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (M.choose k : ℝ) * p ^ k ≤ ((M : ℝ) * p) ^ k := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow M k) (pow_nonneg hp k)

/-- `C(R,K) q^K ≤ (e R q / K)^K`. -/
lemma choose_mul_pow_le_exp (R K : ℕ) (hK : 0 < K) {q : ℝ} (hq : 0 ≤ q) :
    (R.choose K : ℝ) * q ^ K ≤ (Real.exp 1 * (R * q / K)) ^ K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (R.choose K : ℝ) ≤ (R : ℝ) ^ K / K.factorial := Nat.choose_le_pow_div K R
  have h2 : (K : ℝ) ^ K / K.factorial ≤ Real.exp K := Real.pow_div_factorial_le_exp _ hK'.le _
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  have h3 : Real.exp (K : ℝ) = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul, mul_one]
  rw [h3, div_le_iff₀ hf] at h2
  calc (R.choose K : ℝ) * q ^ K ≤ (R : ℝ) ^ K / K.factorial * q ^ K :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hq _)
    _ ≤ (Real.exp 1 * (R * q / K)) ^ K := by
        rw [mul_pow, div_pow, mul_pow, div_mul_eq_mul_div, div_le_iff₀ hf, ← mul_div_assoc,
          div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 0 ≤ (R : ℝ) ^ K * q ^ K := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2 this]

/-- Term 1: some pattern has more than `4L` ones. -/
lemma est_hi {x L : ℝ} (hx : 0 ≤ x) (hL : 0.9 * x ≤ L) :
    Real.exp x * (Real.exp (L * (4 - 1)) / 4 ^ (⌊4 * L⌋₊ + 1)) ≤ Real.exp (-(1 * x)) := by
  have hf : 4 * L ≤ ((⌊4 * L⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one (4 * L)).le
  rw [pow_eq_exp (by norm_num : (0 : ℝ) < 4), ← Real.exp_sub, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h4 := log4_gt
  have : 4 * L * Real.log 4 ≤ ((⌊4 * L⌋₊ + 1 : ℕ) : ℝ) * Real.log 4 :=
    mul_le_mul_of_nonneg_right hf (by linarith)
  nlinarith

/-- The probability that a pattern is short. -/
lemma est_T {x L : ℝ} (hx : 0 ≤ x) (hL : 0.9 * x ≤ L) :
    Real.exp (L * (1 / 100 - 1)) / (1 / 100) ^ ⌈L / 100⌉₊ ≤ Real.exp (5 - 0.846 * x) := by
  have hc : ((⌈L / 100⌉₊ : ℕ) : ℝ) ≤ L / 100 + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h1 : ((1 : ℝ) / 100) ^ ⌈L / 100⌉₊ = Real.exp (-(⌈L / 100⌉₊ * Real.log 100)) := by
    rw [pow_eq_exp (by norm_num), one_div, Real.log_inv]; ring_nf
  rw [h1, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have h2 := log100_lt
  have h3 : 0 < Real.log 100 := Real.log_pos (by norm_num)
  have : ((⌈L / 100⌉₊ : ℕ) : ℝ) * Real.log 100 ≤ (L / 100 + 1) * 4.86 :=
    mul_le_mul hc h2.le h3.le (by linarith)
  nlinarith

/-- Term 2: too many short patterns. -/
lemma est_many {x T : ℝ} (hT : T ≤ Real.exp (5 - 0.846 * x)) :
    Real.exp x * T / (⌈Real.exp (x / 5)⌉₊ : ℕ) ≤ Real.exp 5 * x ^ 0 * Real.exp (-(0.046 * x)) := by
  have h0 := Real.exp_pos (x / 5)
  have h1 : Real.exp (x / 5) ≤ (⌈Real.exp (x / 5)⌉₊ : ℕ) := Nat.le_ceil _
  rw [div_le_iff₀ (lt_of_lt_of_le h0 h1)]
  calc Real.exp x * T ≤ Real.exp x * Real.exp (5 - 0.846 * x) :=
        mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le
    _ = Real.exp 5 * x ^ 0 * Real.exp (-(0.046 * x)) * Real.exp (x / 5) := by
        rw [pow_zero, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Term 3: two short patterns share a position. -/
lemma est_pair {x L N p T : ℝ} (hx : 0 ≤ x) (hL0 : 0 ≤ L) (hL2 : L ≤ x ^ 2)
    (hN : Real.exp (x / 2) ≤ N) (hp : p * N = L) (hT0 : 0 ≤ T)
    (hT : T ≤ Real.exp (5 - 0.846 * x)) :
    Real.exp x * Real.exp x * (N * (3 * p * T) ^ 2)
      ≤ 9 * Real.exp 10 * x ^ 4 * Real.exp (-(0.19 * x)) := by
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have h1 : N * (3 * p * T) ^ 2 = 9 * L ^ 2 * T ^ 2 / N := by
    rw [← hp]; field_simp; ring
  have h2 : L ^ 2 ≤ x ^ 4 := by nlinarith [pow_le_pow_left₀ hL0 hL2 2]
  have h3 : T ^ 2 ≤ Real.exp (10 - 1.692 * x) := by
    refine (pow_le_pow_left₀ hT0 hT 2).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, ← mul_div_assoc, div_le_iff₀ hNpos]
  calc Real.exp x * Real.exp x * (9 * L ^ 2 * T ^ 2)
      ≤ Real.exp x * Real.exp x * (9 * x ^ 4 * Real.exp (10 - 1.692 * x)) := by gcongr
    _ = 9 * Real.exp 10 * x ^ 4 * (Real.exp (-(0.192 * x)) * Real.exp (x / 2)) := by
        rw [show Real.exp 10 = Real.exp (10 - 1.692 * x) * Real.exp (1.692 * x) by
          rw [← Real.exp_add]; congr 1; ring]
        have : Real.exp x * Real.exp x
            = Real.exp (1.692 * x) * (Real.exp (-(0.192 * x)) * Real.exp (x / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [this]; ring
    _ ≤ 9 * Real.exp 10 * x ^ 4 * (Real.exp (-(0.19 * x)) * N) := by
        have : Real.exp (-(0.192 * x)) ≤ Real.exp (-(0.19 * x)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        gcongr
    _ = _ := by ring

/-- `p ≤ x² exp(-x/2)`. -/
lemma est_p {x L N p : ℝ} (hL2 : L ≤ x ^ 2) (hN : Real.exp (x / 2) ≤ N) (hp : p * N = L) :
    p ≤ x ^ 2 * Real.exp (-(x / 2)) := by
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have : p = L / N := by rw [← hp]; field_simp
  rw [this, div_le_iff₀ hNpos]
  have h1 : 1 ≤ Real.exp (-(x / 2)) * N := by
    calc (1 : ℝ) = Real.exp (-(x / 2)) * Real.exp (x / 2) := by rw [← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  nlinarith [sq_nonneg x]

/-- Size of the short-pattern threshold. -/
lemma est_tS {x L : ℝ} (hx : 1 ≤ x) (hL0 : 0 ≤ L) (hL2 : L ≤ x ^ 2) :
    ((⌈L / 100⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 2 := by
  have := Nat.ceil_lt_add_one (show 0 ≤ L / 100 by linarith)
  nlinarith

/-- Term 4: a pattern meets the reserved set in 4 or more positions. -/
lemma est_res {x L N p : ℝ} (hx : 1 ≤ x) (hL0 : 0 ≤ L) (hL2 : L ≤ x ^ 2) (hp0 : 0 ≤ p)
    (hN : Real.exp (x / 2) ≤ N) (hp : p * N = L) :
    Real.exp x * (((⌈Real.exp (x / 5)⌉₊ * ⌈L / 100⌉₊).choose (3 + 1) : ℝ) * p ^ (3 + 1))
      ≤ 256 * x ^ 16 * Real.exp (-(0.2 * x)) := by
  have h1 := choose_mul_pow_le (⌈Real.exp (x / 5)⌉₊ * ⌈L / 100⌉₊) (3 + 1) hp0
  have h2 : ((⌈Real.exp (x / 5)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (x / 5) := by
    have := Nat.ceil_lt_add_one (Real.exp_pos (x / 5)).le
    have := Real.one_le_exp (show 0 ≤ x / 5 by linarith)
    linarith
  have h3 := est_tS hx hL0 hL2
  have h4 := est_p hL2 hN hp
  have h5 : ((⌈Real.exp (x / 5)⌉₊ * ⌈L / 100⌉₊ : ℕ) : ℝ) * p
      ≤ 4 * x ^ 4 * Real.exp (-(0.3 * x)) := by
    push_cast
    calc _ ≤ (2 * Real.exp (x / 5)) * (2 * x ^ 2) * (x ^ 2 * Real.exp (-(x / 2))) := by gcongr
      _ = 4 * x ^ 4 * (Real.exp (x / 5) * Real.exp (-(x / 2))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  calc _ ≤ Real.exp x * (4 * x ^ 4 * Real.exp (-(0.3 * x))) ^ (3 + 1) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
        exact pow_le_pow_left₀ (by positivity) h5 _
    _ = 256 * x ^ 16 * (Real.exp x * Real.exp (-(0.3 * x)) ^ 4) := by ring
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring

/-- Terms 5 and 6: a wrong pattern shares too much with at most `M` other positions, where
`M ≤ H x²`. -/
lemma est_share {x L N p H a : ℝ} (v M : ℕ) (hx : 1 ≤ x) (hL0 : 0 ≤ L) (hL2 : L ≤ x ^ 2)
    (hp0 : 0 ≤ p) (hN : Real.exp (x / 2) ≤ N) (hp : p * N = L) (hH : (M : ℝ) ≤ H * x ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ (v + 1) * Real.exp (v * x)) :
    a * Real.exp x * ((M.choose (2 * (v + 1) + 1) : ℝ) * p ^ (2 * (v + 1) + 1))
      ≤ (v + 1) * H ^ (2 * v + 3) * x ^ (4 * (2 * v + 3)) * Real.exp (-(0.5 * x)) := by
  have h1 := choose_mul_pow_le M (2 * (v + 1) + 1) hp0
  have h4 := est_p hL2 hN hp
  have hH0 : 0 ≤ H * x ^ 2 := (Nat.cast_nonneg M).trans hH
  have h5 : (M : ℝ) * p ≤ H * x ^ 4 * Real.exp (-(x / 2)) := by
    calc _ ≤ (H * x ^ 2) * (x ^ 2 * Real.exp (-(x / 2))) := by gcongr
      _ = _ := by ring
  have e : 2 * (v + 1) + 1 = 2 * v + 3 := by ring
  rw [e] at h1 ⊢
  calc _ ≤ (v + 1) * Real.exp (v * x) * Real.exp x
          * (H * x ^ 4 * Real.exp (-(x / 2))) ^ (2 * v + 3) := by
        have := h1.trans (pow_le_pow_left₀ (by positivity) h5 (2 * v + 3))
        have h0 : (0 : ℝ) ≤ (M.choose (2 * v + 3) : ℝ) * p ^ (2 * v + 3) := by positivity
        gcongr
    _ = (v + 1) * H ^ (2 * v + 3) * x ^ (4 * (2 * v + 3))
          * (Real.exp (v * x) * Real.exp x * Real.exp (-(x / 2)) ^ (2 * v + 3)) := by
        rw [mul_pow, mul_pow, pow_mul]; ring
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 2; push_cast; ring

/-- Term 7: an overloaded position. -/
lemma est_load {x N : ℝ} (Fo G : ℕ) (hx : 0 ≤ x) (hN0 : 0 < N) (hN : N ≤ Real.exp (0.6 * x))
    (hF : Real.exp x / N ≤ Fo) (hG : 1 ≤ G) :
    N * (Real.exp (Fo * (G : ℕ)) / 2 ^ (3 * (Fo * G))) ≤ Real.exp (-(0.4 * x)) := by
  have h1 : Real.exp (0.4 * x) ≤ (Fo : ℝ) := by
    refine le_trans ?_ hF
    rw [le_div_iff₀ hN0]
    calc _ ≤ Real.exp (0.4 * x) * Real.exp (0.6 * x) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h2 : x ≤ Real.exp (0.4 * x) := by
    have := Real.add_one_le_exp (0.4 * x - 1)
    have e : Real.exp (0.4 * x) = Real.exp 1 * Real.exp (0.4 * x - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have := Real.exp_one_gt_d9
    rw [e]; nlinarith
  have hG' : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have h3 : (Fo : ℝ) ≤ Fo * G := by nlinarith [(Nat.cast_nonneg Fo : (0:ℝ) ≤ Fo)]
  rw [pow_eq_exp (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
  calc _ ≤ Real.exp (0.6 * x) * Real.exp (-x) := by
        refine mul_le_mul hN (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        push_cast
        have := Real.log_two_gt_d9
        have h5 : x ≤ (Fo : ℝ) * G := h2.trans (h1.trans h3)
        nlinarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Term 8: input patterns of atypical size. -/
lemma est_in {x : ℝ} (K : ℕ) (hK : 5 * x ≤ K) (hx : 0 ≤ x) :
    Real.exp x * (Real.exp (2 * K * (1 / 2 - 1)) / (1 / 2) ^ K
      + Real.exp (2 * K * (2 - 1)) / 2 ^ (4 * K + 1)) ≤ 2 * x ^ 0 * Real.exp (-(0.5 * x)) := by
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have h1 : Real.exp (2 * K * (1 / 2 - 1)) / (1 / 2) ^ K ≤ Real.exp (-(1.5 * x)) := by
    rw [pow_eq_exp (by norm_num : (0 : ℝ) < 1 / 2), ← Real.exp_sub, one_div, Real.log_inv]
    apply Real.exp_le_exp.mpr; nlinarith
  have h2 : Real.exp (2 * K * (2 - 1)) / 2 ^ (4 * K + 1) ≤ Real.exp (-(1.5 * x)) := by
    rw [pow_eq_exp (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
    apply Real.exp_le_exp.mpr; push_cast; nlinarith
  calc _ ≤ Real.exp x * (Real.exp (-(1.5 * x)) + Real.exp (-(1.5 * x))) := by gcongr
    _ = 2 * x ^ 0 * (Real.exp x * Real.exp (-(1.5 * x))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Term 9: a false positive. -/
lemma est_false {x N a q : ℝ} (v K Fo G : ℕ) (hx : 0 ≤ x) (hK0 : 0 < K)
    (hK : 5 * (v + 1) * x ≤ K) (ha0 : 0 ≤ a) (ha : a ≤ (v + 1) * Real.exp (v * x))
    (hN0 : 0 < N) (hN : N ≤ Real.exp x) (hq : q = 2 * K / N)
    (hsmall : 24 * v * Fo * G * K * 7.4 ≤ N) :
    a * N * (((v * (3 * (Fo * G) * (4 * K))).choose K : ℝ) * q ^ K)
      ≤ (v + 1) * x ^ 0 * Real.exp (-(1 * x)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have h1 := choose_mul_pow_le_exp (v * (3 * (Fo * G) * (4 * K))) K hK0 hq0
  have h2 : Real.exp 1 * (((v * (3 * (Fo * G) * (4 * K)) : ℕ) : ℝ) * q / K) ≤ Real.exp (-1) := by
    have e1 : ((v * (3 * (Fo * G) * (4 * K)) : ℕ) : ℝ) * q / K = 24 * v * Fo * G * K / N := by
      rw [hq]; push_cast; field_simp; ring
    have e2 : Real.exp 2 ≤ 7.4 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]
    have e3 : Real.exp 1 = Real.exp 2 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    rw [e1, e3, ← mul_div_assoc, div_le_iff₀ hN0]
    have h0 : (0 : ℝ) ≤ 24 * v * Fo * G * K := by positivity
    calc _ = Real.exp (-1) * (24 * v * Fo * G * K * Real.exp 2) := by ring
      _ ≤ Real.exp (-1) * (24 * v * Fo * G * K * 7.4) := by gcongr
      _ ≤ _ := by gcongr
  have h3 : ((v * (3 * (Fo * G) * (4 * K))).choose K : ℝ) * q ^ K ≤ Real.exp (-(K : ℝ)) := by
    refine h1.trans ((pow_le_pow_left₀ (by positivity) h2 K).trans (le_of_eq ?_))
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc _ ≤ (v + 1) * Real.exp (v * x) * Real.exp x * Real.exp (-(5 * (v + 1) * x)) := by
        have h4 : Real.exp (-(K : ℝ)) ≤ Real.exp (-(5 * (v + 1) * x)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h5 := h3.trans h4
        have h6 : (0:ℝ) ≤ ((v * (3 * (Fo * G) * (4 * K))).choose K : ℝ) * q ^ K := by positivity
        gcongr
    _ = (v + 1) * x ^ 0 * Real.exp (v * x + x + -(5 * (v + 1) * x)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by
        have : (0:ℝ) ≤ v * x := by positivity
        gcongr; nlinarith

/-- Too sparse: some pattern is all zeros with probability close to 1. -/
lemma est_sparse {x N p : ℝ} (m n : ℕ) (hm : (m : ℝ) = Real.exp x) (hx : 0 ≤ x) (hp0 : 0 ≤ p)
    (hp : p ≤ 0.04) (hL : p * n ≤ 0.9 * x) :
    (1 - (1 - p) ^ n) ^ m ≤ 1 * x ^ 0 * Real.exp (-(0.05 * x)) := by
  have hp1 : 0 < 1 - p := by linarith
  have h1 : Real.exp (-(p / (1 - p))) ≤ 1 - p := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hp1]
    have := Real.add_one_le_exp (p / (1 - p))
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have h2 : Real.exp (-(0.95 * x)) ≤ (1 - p) ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 n)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h3 : p / (1 - p) ≤ p * 1.05 := by
      rw [div_le_iff₀ hp1]; nlinarith
    have : (n : ℝ) * (p / (1 - p)) ≤ n * (p * 1.05) := by gcongr
    nlinarith
  set a := (1 - p) ^ n
  have ha1 : a ≤ 1 := pow_le_one₀ hp1.le (by linarith)
  have h4 : (1 - a) ^ m ≤ Real.exp (-(m * a)) := by
    have := Real.add_one_le_exp (-a)
    refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 - a ≤ Real.exp (-a)) m).trans
      (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine h4.trans ?_
  rw [pow_zero, mul_one, one_mul]
  apply Real.exp_le_exp.mpr
  have h5 : Real.exp (0.05 * x) ≤ m * a := by
    rw [hm]
    calc _ = Real.exp x * Real.exp (-(0.95 * x)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have := Real.add_one_le_exp (0.05 * x)
  linarith

end SuperGap
