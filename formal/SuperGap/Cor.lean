import SuperGap.Lower
open Finset Filter
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- The growth facts needed in Corollary 4, for all large `m`. -/
lemma growth {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) : ∀ᶠ m : ℕ in atTop,
    1 ≤ Real.logb 2 m ∧ 48 ≤ a * m * Real.logb 2 m ∧ 48 ≤ a * m * Real.logb 2 m ^ 2 ∧
    8 * a * β * Real.logb 2 m ≤ (m : ℝ) ^ (1 / 3 : ℝ) ∧ 1 ≤ m := by
  have hlog : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 := hlog.eventually_ge_atTop 1
  have h2 : ∀ᶠ m : ℕ in atTop, 48 / a ≤ (m : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ m : ℕ in atTop, 8 * a * β * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop (r := (1 / 3 : ℝ)) (by norm_num))
    have hc : 0 < Real.log 2 / (8 * a * β) := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
    have hb := (ho.def hc).and (eventually_ge_atTop (1 : ℝ))
    have hb' := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hb
    filter_upwards [hb'] with m hm
    obtain ⟨hm, hm1⟩ := hm
    rw [Real.norm_of_nonneg (Real.log_nonneg hm1), Real.norm_of_nonneg (by positivity)] at hm
    have hl2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    rw [Real.logb]
    calc 8 * a * β * (Real.log m / Real.log 2) ≤ 8 * a * β * (Real.log 2 / (8 * a * β) * (m : ℝ) ^ (1 / 3 : ℝ) / Real.log 2) := by
          gcongr
      _ = _ := by field_simp
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with m m1 m2 m3 m4
  have hm : (0 : ℝ) < m := by exact_mod_cast m4
  rw [div_le_iff₀ ha] at m2
  refine ⟨m1, by nlinarith, ?_, m3, m4⟩
  have : 1 ≤ Real.logb 2 m ^ 2 := by nlinarith
  nlinarith [mul_pos hm ha]

/-- The analytic step of Corollary 4. `M ≥ m/2` columns carry the information. -/
lemma cor_real {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {m n B : ℕ} {M : ℝ} (hn : 0 < n)
    (hg : 1 ≤ Real.logb 2 m ∧ 48 ≤ a * m * Real.logb 2 m ∧ 48 ≤ a * m * Real.logb 2 m ^ 2 ∧
      8 * a * β * Real.logb 2 m ≤ (m : ℝ) ^ (1 / 3 : ℝ) ∧ 1 ≤ m)
    (hM : (m : ℝ) / 2 ≤ M) (hp : a * Real.logb 2 m / n ≤ 1 / 2) (hB : (B : ℝ) ≤ β * n ^ 2)
    (hprob : 1 / 2 ≤ (2 : ℝ) ^ B * (a * Real.logb 2 m / n) ^ (a * Real.logb 2 m / n * n * M / 2)
      + Real.exp (-(a * Real.logb 2 m / n * n * M / 8))) :
    √(a / (48 * β)) * (√m * Real.logb 2 m) ≤ n := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  set x := Real.logb 2 m with hx
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmr : (0 : ℝ) < m := by exact_mod_cast g5
  have hx0 : 0 < x := by linarith
  set p := a * x / n with hpd
  have hp0 : 0 < p := by positivity
  have hpn : p * n = a * x := by rw [hpd]; field_simp
  rw [hpn] at hprob
  have hK : a * m * x / 4 ≤ a * x * M / 2 := by
    calc _ = a * x * (m / 2) / 2 := by ring
      _ ≤ _ := by gcongr
  set K := a * x * M / 2 with hKd
  -- the exponential term is at most 1/4
  have he : Real.exp (-(a * x * M / 8)) ≤ 1 / 4 := by
    have h3 : 3 ≤ a * x * M / 8 := by
      have : a * x * M / 8 = K / 4 := by rw [hKd]; ring
      rw [this]; nlinarith
    calc _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ 1 / 4 := by
          rw [one_div]; apply inv_anti₀ (by norm_num); linarith [Real.add_one_le_exp (3 : ℝ)]
  have hq : (1 / 4 : ℝ) ≤ 2 ^ B * p ^ K := by linarith
  -- take logarithms
  set y := Real.logb 2 (1 / p) with hy
  have hlogp : Real.logb 2 p = -y := by rw [hy, one_div, Real.logb_inv, neg_neg]
  have h1 : K * y ≤ B + 2 := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hq
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos hp0, hlogp] at h
    have : Real.logb 2 (1 / 4) = -2 := by
      rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by rw [Real.rpow_neg (by norm_num)]; norm_num]
      exact Real.logb_rpow (by norm_num) (by norm_num)
    rw [this] at h; linarith
  have hy1 : 1 ≤ y := by
    rw [hy, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one, le_div_iff₀ hp0]; linarith
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  -- first bound on n
  have b1 : a * m * x / 8 ≤ β * n ^ 2 := by nlinarith
  -- the density is small
  have hinv : (m : ℝ) ^ (1 / 3 : ℝ) ≤ 1 / p := by
    set t := (m : ℝ) ^ (1 / 3 : ℝ) with ht
    have ht0 : 0 < t := by positivity
    have ht3 : t ^ 3 = m := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; norm_num
    have e : 1 / p = n / (a * x) := by rw [hpd]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have : (t * (a * x)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have k1 : β * (t * (a * x)) ^ 2 ≤ a * m * x / 8 := by
        rw [← ht3]
        have k2 : 8 * a * β * x * (a * x * t ^ 2) ≤ t * (a * x * t ^ 2) := by gcongr
        nlinarith
      exact le_of_mul_le_mul_left (k1.trans b1) hβ
    exact le_of_sq_le_sq this hnr.le |> fun h => h
  have hy3 : x / 3 ≤ y := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hinv
    rw [Real.logb_rpow_eq_mul_logb_of_pos hmr] at h
    rw [hy]; linarith
  have b2 : a * m * x ^ 2 / 24 ≤ β * n ^ 2 := by
    have : a * m * x / 4 * (x / 3) ≤ K * y := mul_le_mul hK hy3 (by positivity) hKpos.le
    nlinarith
  have : (√(a / (48 * β)) * (√m * x)) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hmr.le]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact abs_le_of_sq_le_sq' this hnr.le |>.2

open Classical in
/-- Probability that some network of size at most `B` is correct, output code independent of the input code. -/
noncomputable def probIndep (m n D B : ℕ) (p : ℝ) (inp : Fin m → Fin n → ℤ) (π : Equiv.Perm (Fin m)) : ℝ :=
  ∑ c' ∈ univ.filter (fun c' : Fin m → Fin n → Bool => ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = fun i => if c' (π k) i then 1 else 0),
    Wt p c'

open Classical in
/-- The same with equal input and output code. -/
noncomputable def probSame (m n D B : ℕ) (p : ℝ) (π : Equiv.Perm (Fin m)) : ℝ :=
  ∑ c ∈ univ.filter (fun c : Fin m → Fin n → Bool =>
    ∃ N ∈ nets D n B, ∀ k, N.eval (fun i => if c k i then 1 else 0) = fun i => if c (π k) i then 1 else 0), Wt p c

lemma emb_bool_inj (n : ℕ) : Function.Injective fun (x : Fin n → Bool) (i : Fin n) => if x i then (1 : ℤ) else 0 := by
  intro x y h; funext i
  have := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at this ⊢

/-- **Corollary 4.** Codes with independent entries of density `a log₂ m / n ≤ 1/2`, networks of any depth `D`,
width `n` and size at most `β n²`. If a correct network exists with probability at least `1/2`, then
`n ≥ γ √m log₂ m`, for all large `m`. The input code is independent of the output code and `π` is arbitrary, or the
codes are equal and `π` has at most `m/2` cycles. -/
theorem corollary4 {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop, ∀ (n D B : ℕ),
    0 < n → a * Real.logb 2 m / n ≤ 1 / 2 → (B : ℝ) ≤ β * n ^ 2 → ∀ π : Equiv.Perm (Fin m),
      ((∃ inp, 1 / 2 ≤ probIndep m n D B (a * Real.logb 2 m / n) inp π) ∨
        (2 * cycles π ≤ m ∧ 1 / 2 ≤ probSame m n D B (a * Real.logb 2 m / n) π)) →
      γ * (√m * Real.logb 2 m) ≤ n := by
  refine ⟨√(a / (48 * β)), by positivity, ?_⟩
  filter_upwards [growth ha hβ] with m hg n D B hn hp hB π h
  have hx : 0 < Real.logb 2 (m : ℝ) := by linarith [hg.1]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 < a * Real.logb 2 m / n := by positivity
  rcases h with ⟨inp, h⟩ | ⟨hc, h⟩
  · refine cor_real ha hβ (M := m) hn hg (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]) hp hB (h.trans ?_)
    have := lower_c_indep (D := D) (n := n) hp0 (by linarith) B inp _ (emb_bool_inj n) π
    simp only [Fintype.card_fin] at this
    unfold probIndep; convert this
  · refine cor_real ha hβ (M := (m - cycles π : ℕ)) hn hg ?_ hp hB (h.trans ?_)
    · rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) * cycles π ≤ m := by exact_mod_cast hc
      linarith
    · have := lower_c_same (D := D) (n := n) hp0 (by linarith) B _ (emb_bool_inj n) π
      simp only [Fintype.card_fin] at this
      unfold probSame; convert this
end SuperGap
