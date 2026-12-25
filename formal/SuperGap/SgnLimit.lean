import SuperGap.SgnNet
open Finset
namespace SuperGap.Sgn
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# ±1 codes at the borderline, part 4: the limit theorem

`sgn_sharp`: at every density up to `(log m)²`, a network of depth 2 and width `O(√(m log m))` reads
a random ±1 code correctly with probability at least `(1 - (1 - p/2)ⁿ)^m - o(1)`, the probability that
every column has a `+1` entry. `sgn_upper`: no ReLU network does better.
-/

set_option maxHeartbeats 4000000 in
/-- Parameters for large `m`: a width `n` and an input size `K` with every inequality needed. -/
theorem exists_paramsQ (v : ℕ) (Qc : ℝ) (hQ : 1 ≤ Qc) : ∃ C : ℝ, ∀ X1 : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ n K : ℕ,
    (m : ℝ) = Real.exp (Real.log m) ∧ X1 ≤ Real.log m ∧ 200000 * ((v : ℝ) + 1) ≤ Real.log m ∧
    0 < n ∧ Real.exp (Real.log m / 2) ≤ n ∧ (n : ℝ) ≤ Real.exp (0.6 * Real.log m) ∧
    5 * ((v : ℝ) + 1) * Real.log m ≤ K ∧ 2 * K ≤ n ∧ Real.log m ^ 2 + 1 ≤ n ∧
    24 * v * (2 * m) * (1603 * ((v : ℝ) + 1) * Qc) * K * 7.4 ≤ (n : ℝ) * n ∧
    (n : ℝ) ≤ C * √(m * Real.log m) ∧
    ((3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n) : ℕ) : ℝ)
      ≤ C * (m * Real.log m) ∧ (2 * K / n : ℝ) ≤ 1 := by
  set V : ℝ := (v : ℝ) + 1 with hV
  have hV1 : 1 ≤ V := by have : (0:ℝ) ≤ v := Nat.cast_nonneg v; linarith
  set D : ℝ := 4000000 * (V ^ 3 * Qc) with hDdef
  have hV3 : 1 ≤ V ^ 3 * Qc := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hV1) hQ
  have hD1 : 1 ≤ D := by nlinarith
  refine ⟨176 * D, fun X1 => ?_⟩
  obtain ⟨X2, hX2⟩ := ev_poly_le (D + 1) 1 (a := 0.1) (η := 1) (by norm_num) one_pos
  obtain ⟨X3, hX3⟩ := ev_poly_le (12 * V) 1 (a := 0.5) (η := 1) (by norm_num) one_pos
  obtain ⟨X4, hX4⟩ := ev_poly_le 2 2 (a := 0.5) (η := 1) (by norm_num) one_pos
  set X := max (200000 * V) (max X1 (max X2 (max X3 X4)))
  refine ⟨⌈Real.exp X⌉₊, fun m hmX => ?_⟩
  have hm0 : Real.exp X ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hmX)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm0
  set x := Real.log m with hxdef
  have hm : (m : ℝ) = Real.exp x := (Real.exp_log hmpos).symm
  have hxX : X ≤ x := by rw [hxdef, Real.le_log_iff_exp_le hmpos]; exact hm0
  simp only [X, max_le_iff] at hxX
  obtain ⟨g0, g1, g2, g3, g4⟩ := hxX
  have hx : 1 ≤ x := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  have hmove : ∀ a b : ℝ, b * Real.exp (-(a * x)) ≤ 1 → b ≤ Real.exp (a * x) := by
    intro a b h
    calc b = b * Real.exp (-(a * x)) * Real.exp (a * x) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 1 * Real.exp (a * x) := by gcongr
      _ = _ := one_mul _
  have k2 := hmove 0.1 _ (hX2 x g2)
  have k3 := hmove 0.5 _ (hX3 x g3)
  have k4 := hmove 0.5 _ (hX4 x g4)
  rw [pow_one] at k2 k3
  have hhalf : Real.exp (0.5 * x) = Real.exp (x / 2) := by congr 1; ring
  rw [hhalf] at k3 k4
  have hDx : 1 ≤ D * x := by nlinarith
  have hmx0 : 0 ≤ D * (m * x) := by positivity
  set R := √(D * (m * x)) with hR
  have hRsq : R * R = D * (m * x) := Real.mul_self_sqrt hmx0
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRlo : Real.exp (x / 2) ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_nat_mul, hm]
    calc Real.exp (((2 : ℕ) : ℝ) * (x / 2)) = 1 * Real.exp x := by rw [one_mul]; congr 1; push_cast; ring
      _ ≤ (D * x) * Real.exp x := by gcongr
      _ = _ := by ring
  have hRhi : R ≤ D * x * Real.exp (x / 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have e : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, e, hm]
    calc D * (Real.exp x * x) = (D * x) * Real.exp x := by ring
      _ ≤ (D * x) ^ 2 * Real.exp x := by
          have : D * x ≤ (D * x) ^ 2 := by nlinarith
          gcongr
  have hE1 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
  set n := ⌈R⌉₊
  have hnR : R ≤ n := Nat.le_ceil _
  have hnR' : (n : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR0).le
  have hnlo : Real.exp (x / 2) ≤ n := hRlo.trans hnR
  have hn' : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hnlo
  have hn : 0 < n := by exact_mod_cast hn'
  have hnhi : (n : ℝ) ≤ Real.exp (0.6 * x) := by
    calc (n : ℝ) ≤ D * x * Real.exp (x / 2) + 1 := by linarith
      _ ≤ (D + 1) * x * Real.exp (x / 2) := by nlinarith
      _ ≤ Real.exp (0.1 * x) * Real.exp (x / 2) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hn2 : (n : ℝ) ≤ 2 * R := by linarith
  have hnn : (n : ℝ) * n ≤ 4 * (D * (m * x)) := by rw [← hRsq]; nlinarith
  set K := ⌈5 * V * x⌉₊
  have hK : 5 * V * x ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 6 * V * x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5 * V * x by positivity)
    nlinarith
  have hKn : 2 * K ≤ n := by
    have : (2 * K : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hw : x ^ 2 + 1 ≤ n := by nlinarith
  have hDn : 24 * v * (2 * m) * (1603 * ((v : ℝ) + 1) * Qc) * K * 7.4 ≤ (n : ℝ) * n := by
    have h1 : D * (m * x) ≤ n * n := by rw [← hRsq]; gcongr
    refine le_trans ?_ h1
    have hvV : (v : ℝ) ≤ V := by linarith
    have hG : 1603 * ((v : ℝ) + 1) ≤ 1603 * V := le_refl _
    calc _ ≤ 24 * V * (2 * m) * (1603 * V * Qc) * (6 * V * x) * 7.4 := by gcongr
      _ = 3416313.6 * (V ^ 3 * Qc * (m * x)) := by ring
      _ ≤ 4000000 * (V ^ 3 * Qc * (m * x)) := by gcongr; norm_num
      _ = _ := by rw [hDdef]; ring
  refine ⟨n, K, hm, g1, g0, hn, hnlo, hnhi, hK, hKn, hw, hDn, ?_, ?_, ?_⟩
  · refine hn2.trans ?_
    rw [hR, Real.sqrt_mul (by linarith)]
    have : √D ≤ D := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h0 : 0 ≤ √((m : ℝ) * x) := Real.sqrt_nonneg _
    nlinarith
  · have hl : (Nat.log 2 n : ℝ) ≤ n := by exact_mod_cast Nat.log_le_self 2 n
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    calc _ ≤ 3 * (2 * ((n : ℝ) + n) * (n + n + n)) + 4 * n * (2 * n) := by gcongr
      _ = 44 * (n * n) := by ring
      _ ≤ 44 * (4 * (D * (m * x))) := by gcongr
      _ = _ := by ring
  · rw [div_le_one hn']; exact_mod_cast hKn


section Conv
variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
open Classical

lemma PG_col {X : Type} [Fintype X] {μ : X → ℝ} (h1 : ∑ x, μ x = 1) (l : κ) (A : X → Prop) :
    PG μ (fun C : κ → X => A (C l)) = PC μ A := by
  unfold PG PC; exact Ex_col h1 l fun x => if A x then (1 : ℝ) else 0

lemma Ex_add {X : Type} [Fintype X] {μ : X → ℝ} (h1 : ∑ x, μ x = 1) (F : (κ → X) → ℝ) (e : ℝ) :
    Ex μ (fun C => F C + e) = Ex μ F + e := by
  have h3 := Ex_mul (κ := κ) (μ := μ) e fun _ => 1
  simp only [one_mul] at h3
  rw [Ex_one h1, one_mul] at h3
  conv_rhs => rw [← h3]
  unfold Ex; rw [← sum_add_distrib]; exact sum_congr rfl fun C _ => by ring

lemma conv (p : ℝ) (F : (κ → Col n) → ℝ) :
    ∑ c : κ → Fin n → Bool, Wt p c * ∑ g : κ → Fin n → Bool, Wt (1 / 2) g * F (fun k => (c k, g k))
      = Ex (mu n p) F := by
  unfold Ex
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow κ (fun _ => Fin n → Bool)
    (fun _ => Fin n → Bool)).symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun g _ => ?_
  have e : (Equiv.arrowProdEquivProdArrow κ (fun _ => Fin n → Bool)
      (fun _ => Fin n → Bool)).symm (c, g) = fun k => (c k, g k) := rfl
  rw [e]; simp only [mu, sgnLawC, prod_mul_distrib, Wt]; ring

/-- The pattern of `+1` entries. -/
def pl (x : Col n) : Fin n → Bool := fun i => x.1 i && x.2 i

lemma P_eq (x : Col n) : P x = univ.filter fun i => pl x i = true := by
  ext i; simp [P, pl]

lemma PG_plus (p : ℝ) (Q : (κ → Fin n → Bool) → Prop) :
    PG (mu n p) (fun C : κ → Col n => Q fun k => pl (C k)) = Pr (p * (1 / 2)) Q := by
  unfold PG
  rw [← conv, Pr_eq, ← meet_code_law p (1 / 2) fun d => if Q d then (1 : ℝ) else 0]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun g _ => ?_
  rw [mul_assoc]; rfl

lemma PG_zero (p : ℝ) : PG (mu n p) (fun C : κ → Col n => ∃ j, ¬ (P (C j)).Nonempty)
    = 1 - (1 - (1 - p * (1 / 2)) ^ n) ^ Fintype.card κ := by
  have h := Pr_zero (κ := κ) (δ := Fin n) (p * (1 / 2))
  rw [Fintype.card_fin] at h
  rw [← h, ← PG_plus]
  congr 1; funext C; apply propext
  refine exists_congr fun j => ?_
  rw [not_nonempty_iff_eq_empty, P_eq, ← card_eq_zero]; rfl
end Conv

section Est
/-- All single estimates in the window `1.999 x ≤ L ≤ 2.001 x`. -/
lemma log2000 : Real.log 2000 ≤ 7.625 := by
  have h1 : Real.log 2000 ≤ Real.log (2 ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]

lemma log203 : Real.log (20 / 3) ≤ 1.941 := by
  have h1 : Real.log ((20 / 3) ^ 10) ≤ Real.log (2 ^ 28) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]

lemma log11_lo : 0.0953 ≤ Real.log 1.1 := by
  have h1 : Real.log (2 ^ 11) ≤ Real.log (1.1 ^ 80) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]

lemma log11_hi : Real.log 1.1 ≤ 0.1 := by
  have := Real.add_one_le_exp (0.1 : ℝ)
  rw [Real.log_le_iff_le_exp (by norm_num)]; linarith

variable {x L : ℝ}

lemma eT {τ : ℕ} (hx : 0 ≤ x) (h1 : 1.999 * x ≤ L) (hτ : (τ : ℝ) ≤ 0.0001 * x + 1) :
    Real.exp (L * (0.0005 - 1) / 2) / 0.0005 ^ τ ≤ Real.exp (8 - 0.998 * x) := by
  have e : Real.log 0.0005 = -Real.log 2000 := by
    rw [← Real.log_inv]; norm_num
  rw [pow_eq_exp (by norm_num), ← Real.exp_sub, e]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul hτ log2000 (Real.log_nonneg (by norm_num)) (by linarith)
  linarith

lemma eLt {z : ℕ} (hx : 0 ≤ x) (h1 : 1.999 * x ≤ L) (hz : (z : ℝ) ≤ 1.14 * x) :
    Real.exp (L * (1 / 2 - 1)) / (1 / 2) ^ z ≤ Real.exp (-(0.2 * x)) := by
  rw [pow_eq_exp (by norm_num), ← Real.exp_sub, one_div, Real.log_inv]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul hz Real.log_two_lt_d9.le (Real.log_nonneg (by norm_num)) (by linarith)
  linarith

lemma eH {m₁ : ℕ} (hx : 0 ≤ x) (h1 : 1.999 * x ≤ L) (hm : (m₁ : ℝ) ≤ 0.15 * x + 1) :
    Real.exp (L * (0.15 - 1) / 2) / 0.15 ^ m₁ ≤ Real.exp (2 - 0.55 * x) := by
  have e : Real.log 0.15 = -Real.log (20 / 3) := by rw [← Real.log_inv]; norm_num
  rw [pow_eq_exp (by norm_num), ← Real.exp_sub, e]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul hm log203 (Real.log_nonneg (by norm_num)) (by linarith)
  linarith

lemma eZl {ℓ : ℕ} (hx : 0 ≤ x) (h1 : 1.999 * x ≤ L) (hl : (ℓ : ℝ) ≤ 0.3 * x + 1) :
    Real.exp (L * (0.15 - 1)) / 0.15 ^ ℓ ≤ Real.exp (2 - 1.1 * x) := by
  have e : Real.log 0.15 = -Real.log (20 / 3) := by rw [← Real.log_inv]; norm_num
  rw [pow_eq_exp (by norm_num), ← Real.exp_sub, e]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul hl log203 (Real.log_nonneg (by norm_num)) (by linarith)
  linarith

lemma eZu {u : ℕ} (hx : 0 ≤ x) (h2 : L ≤ 2.001 * x) (hu : 8 * x ≤ u) :
    Real.exp L / 2 ^ u ≤ Real.exp (-(2 * x)) := by
  rw [pow_eq_exp (by norm_num), ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul hu Real.log_two_gt_d9.le (by norm_num) (Nat.cast_nonneg u)
  linarith

lemma eZ3 {τ z₁ : ℕ} (hx : 0 ≤ x) (h1 : 1.999 * x ≤ L) (hτ : (τ : ℝ) ≤ 0.0001 * x + 1)
    (hz : 1.1 * x ≤ z₁) :
    1.1 ^ τ * Real.exp (L * (0.0005 + 1.1 - 2) / 2) / (0.0005 ^ τ * 1.1 ^ z₁)
      ≤ Real.exp (9 - 1.002 * x) := by
  have e : Real.log 0.0005 = -Real.log 2000 := by rw [← Real.log_inv]; norm_num
  rw [pow_eq_exp (by norm_num : (0 : ℝ) < 1.1), pow_eq_exp (by norm_num : (0 : ℝ) < 0.0005),
    pow_eq_exp (by norm_num : (0 : ℝ) < 1.1), ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, e]
  apply Real.exp_le_exp.mpr
  have a1 := mul_le_mul hτ log2000 (Real.log_nonneg (by norm_num)) (by linarith)
  have a2 := mul_le_mul hτ log11_hi (Real.log_nonneg (by norm_num)) (by linarith)
  have a3 := mul_le_mul hz log11_lo (by norm_num) (Nat.cast_nonneg z₁)
  linarith
end Est

/-- The total error in the window. -/
noncomputable def errW (v : ℕ) (x : ℝ) : ℝ :=
  1 * x ^ 0 * Real.exp (-(1 * x)) + Real.exp 2 * x ^ 0 * Real.exp (-(0.1 * x))
  + Real.exp 9 * x ^ 0 * Real.exp (-(0.002 * x)) + 4 * Real.exp 16 * x ^ 2 * Real.exp (-(0.496 * x))
  + 4 * Real.exp 10 * x ^ 2 * Real.exp (-(0.048 * x))
  + 144 * Real.exp 8 * x ^ 5 * Real.exp (-(0.198 * x))
  + 576 * Real.exp 16 * x ^ 7 * Real.exp (-(0.496 * x))
  + 4 * Real.exp 8 * x ^ 2 * Real.exp (-(0.048 * x))
  + 16 * Real.exp 16 * x ^ 4 * Real.exp (-(0.346 * x))
  + 72 ^ 10 * x ^ 30 * Real.exp (-(0.5 * x))
  + ((40000 * v ^ 2 : ℕ) * 4 : ℝ) ^ 5 * x ^ 10 * Real.exp (-(0.5 * x))
  + 1 * x ^ 0 * Real.exp (-(0.4 * x)) + Real.exp 8 * x ^ 0 * Real.exp (-(0.008 * x))
  + 2 * x ^ 0 * Real.exp (-(0.5 * x)) + 2 * (v + 1) * x ^ 0 * Real.exp (-(1 * x))

lemma errW_small (v : ℕ) {η : ℝ} (hη : 0 < η) : ∃ X : ℝ, ∀ x ≥ X, errW v x ≤ η := by
  have h : Filter.Tendsto (errW v) Filter.atTop (nhds 0) := by
    unfold errW
    have := ((((((((((((((poly_exp_zero 1 0 (a := 1) (by norm_num)).add
      (poly_exp_zero (Real.exp 2) 0 (a := 0.1) (by norm_num))).add
      (poly_exp_zero (Real.exp 9) 0 (a := 0.002) (by norm_num))).add
      (poly_exp_zero (4 * Real.exp 16) 2 (a := 0.496) (by norm_num))).add
      (poly_exp_zero (4 * Real.exp 10) 2 (a := 0.048) (by norm_num))).add
      (poly_exp_zero (144 * Real.exp 8) 5 (a := 0.198) (by norm_num))).add
      (poly_exp_zero (576 * Real.exp 16) 7 (a := 0.496) (by norm_num))).add
      (poly_exp_zero (4 * Real.exp 8) 2 (a := 0.048) (by norm_num))).add
      (poly_exp_zero (16 * Real.exp 16) 4 (a := 0.346) (by norm_num))).add
      (poly_exp_zero (72 ^ 10) 30 (a := 0.5) (by norm_num))).add
      (poly_exp_zero (((40000 * v ^ 2 : ℕ) * 4 : ℝ) ^ 5) 10 (a := 0.5) (by norm_num))).add
      (poly_exp_zero 1 0 (a := 0.4) (by norm_num))).add
      (poly_exp_zero (Real.exp 8) 0 (a := 0.008) (by norm_num))).add
      (poly_exp_zero 2 0 (a := 0.5) (by norm_num))).add
      (poly_exp_zero (2 * (v + 1)) 0 (a := 1) (by norm_num))
    simpa only [add_zero] using this
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hη))
  exact ⟨X, fun x hx => (hX x hx).le⟩

/-- The ten terms of `Pr_typ`, in terms of `x`. -/
lemma typ_terms {x p T Lt H Z3 Zu Zl : ℝ} (v u N : ℕ) (hx : 1 ≤ x) (hp0 : 0 ≤ p)
    (hp : p ≤ x ^ 2 * Real.exp (-(x / 2))) (hu : (u : ℝ) ≤ 9 * x)
    (hN1 : Real.exp (0.35 * x) ≤ N) (hN2 : (N : ℝ) ≤ 2 * Real.exp (0.35 * x))
    (hT0 : 0 ≤ T) (hLt0 : 0 ≤ Lt) (hH0 : 0 ≤ H)
    (hT : T ≤ Real.exp (8 - 0.998 * x)) (hLt : Lt ≤ Real.exp (-(0.2 * x)))
    (hH : H ≤ Real.exp (2 - 0.55 * x)) (hZ3 : Z3 ≤ Real.exp (9 - 1.002 * x))
    (hZu : Zu ≤ Real.exp (-(2 * x))) (hZl : Zl ≤ Real.exp (2 - 1.1 * x)) :
    Real.exp x * Zu + Real.exp x * Zl + Real.exp x * Z3
          + Real.exp x ^ 2 * (T * (4 * p * T)) + Real.exp x ^ 2 * (T * (4 * p * H))
          + Real.exp x ^ 2 * (T * (u * ((4 * p) ^ 2 * Lt)))
          + Real.exp x ^ 3 * (T * (T * (u * (4 * p) ^ 3)))
          + Real.exp x * (Real.exp x * (T * (4 * p * Lt)) + Real.exp x ^ 2 * (T * (T * (4 * p) ^ 2))) / N
          + Real.exp x * (((N * u).choose 10 : ℝ) * (4 * p) ^ 10)
          + Real.exp x ^ 2 * (((40000 * v ^ 2).choose 5 : ℝ) * (4 * p) ^ 5)
      ≤ 1 * x ^ 0 * Real.exp (-(1 * x)) + Real.exp 2 * x ^ 0 * Real.exp (-(0.1 * x))
  + Real.exp 9 * x ^ 0 * Real.exp (-(0.002 * x)) + 4 * Real.exp 16 * x ^ 2 * Real.exp (-(0.496 * x))
  + 4 * Real.exp 10 * x ^ 2 * Real.exp (-(0.048 * x))
  + 144 * Real.exp 8 * x ^ 5 * Real.exp (-(0.198 * x))
  + 576 * Real.exp 16 * x ^ 7 * Real.exp (-(0.496 * x))
  + 4 * Real.exp 8 * x ^ 2 * Real.exp (-(0.048 * x))
  + 16 * Real.exp 16 * x ^ 4 * Real.exp (-(0.346 * x))
  + 72 ^ 10 * x ^ 30 * Real.exp (-(0.5 * x))
  + ((40000 * v ^ 2 : ℕ) * 4 : ℝ) ^ 5 * x ^ 10 * Real.exp (-(0.5 * x)) := by
  set E := Real.exp (-(x / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hX0 : 0 < Real.exp x := Real.exp_pos _
  have hx0 : 0 ≤ x := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN1
  have a1 : Real.exp x * Zu ≤ 1 * x ^ 0 * Real.exp (-(1 * x)) := by
    refine (mul_le_mul_of_nonneg_left hZu hX0.le).trans (le_of_eq ?_)
    rw [← Real.exp_add, pow_zero, one_mul, one_mul]; congr 1; ring
  have a2 : Real.exp x * Zl ≤ Real.exp 2 * x ^ 0 * Real.exp (-(0.1 * x)) := by
    refine (mul_le_mul_of_nonneg_left hZl hX0.le).trans (le_of_eq ?_)
    rw [← Real.exp_add, pow_zero, mul_one, ← Real.exp_add]; congr 1; ring
  have a3 : Real.exp x * Z3 ≤ Real.exp 9 * x ^ 0 * Real.exp (-(0.002 * x)) := by
    refine (mul_le_mul_of_nonneg_left hZ3 hX0.le).trans (le_of_eq ?_)
    rw [← Real.exp_add, pow_zero, mul_one, ← Real.exp_add]; congr 1; ring
  have a4 : Real.exp x ^ 2 * (T * (4 * p * T)) ≤ 4 * Real.exp 16 * x ^ 2 * Real.exp (-(0.496 * x)) := by
    have k : Real.exp x ^ 2 * Real.exp (8 - 0.998 * x) ^ 2 * E
        = Real.exp 16 * Real.exp (-(0.496 * x)) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    calc _ ≤ Real.exp x ^ 2 * (Real.exp (8 - 0.998 * x) * (4 * (x ^ 2 * E) * Real.exp (8 - 0.998 * x))) := by
          gcongr
      _ = 4 * x ^ 2 * (Real.exp x ^ 2 * Real.exp (8 - 0.998 * x) ^ 2 * E) := by ring
      _ = _ := by rw [k]; ring
  have a5 : Real.exp x ^ 2 * (T * (4 * p * H)) ≤ 4 * Real.exp 10 * x ^ 2 * Real.exp (-(0.048 * x)) := by
    have k : Real.exp x ^ 2 * Real.exp (8 - 0.998 * x) * E * Real.exp (2 - 0.55 * x)
        = Real.exp 10 * Real.exp (-(0.048 * x)) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    calc _ ≤ Real.exp x ^ 2 * (Real.exp (8 - 0.998 * x) * (4 * (x ^ 2 * E) * Real.exp (2 - 0.55 * x))) := by
          gcongr
      _ = 4 * x ^ 2 * (Real.exp x ^ 2 * Real.exp (8 - 0.998 * x) * E * Real.exp (2 - 0.55 * x)) := by ring
      _ = _ := by rw [k]; ring
  have a6 : Real.exp x ^ 2 * (T * (u * ((4 * p) ^ 2 * Lt)))
      ≤ 144 * Real.exp 8 * x ^ 5 * Real.exp (-(0.198 * x)) := by
    have k : Real.exp x ^ 2 * Real.exp (8 - 0.998 * x) * E ^ 2 * Real.exp (-(0.2 * x))
        = Real.exp 8 * Real.exp (-(0.198 * x)) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      congr 1; push_cast; ring
    calc _ ≤ Real.exp x ^ 2 * (Real.exp (8 - 0.998 * x) * ((9 * x) * ((4 * (x ^ 2 * E)) ^ 2
          * Real.exp (-(0.2 * x))))) := by gcongr
      _ = 144 * x ^ 5 * (Real.exp x ^ 2 * Real.exp (8 - 0.998 * x) * E ^ 2 * Real.exp (-(0.2 * x))) := by ring
      _ = _ := by rw [k]; ring
  have a7 : Real.exp x ^ 3 * (T * (T * (u * (4 * p) ^ 3)))
      ≤ 576 * Real.exp 16 * x ^ 7 * Real.exp (-(0.496 * x)) := by
    have k : Real.exp x ^ 3 * Real.exp (8 - 0.998 * x) ^ 2 * E ^ 3
        = Real.exp 16 * Real.exp (-(0.496 * x)) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    calc _ ≤ Real.exp x ^ 3 * (Real.exp (8 - 0.998 * x) * (Real.exp (8 - 0.998 * x) * ((9 * x)
          * (4 * (x ^ 2 * E)) ^ 3))) := by gcongr
      _ = 576 * x ^ 7 * (Real.exp x ^ 3 * Real.exp (8 - 0.998 * x) ^ 2 * E ^ 3) := by ring
      _ = _ := by rw [k]; ring
  have a8 : Real.exp x * (Real.exp x * (T * (4 * p * Lt)) + Real.exp x ^ 2 * (T * (T * (4 * p) ^ 2))) / N
      ≤ 4 * Real.exp 8 * x ^ 2 * Real.exp (-(0.048 * x))
        + 16 * Real.exp 16 * x ^ 4 * Real.exp (-(0.346 * x)) := by
    rw [div_le_iff₀ hN0]
    have k1 : Real.exp x ^ 2 * Real.exp (8 - 0.998 * x) * E * Real.exp (-(0.2 * x))
        = Real.exp 8 * Real.exp (-(0.048 * x)) * Real.exp (0.35 * x) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      congr 1; push_cast; ring
    have k2 : Real.exp x ^ 3 * Real.exp (8 - 0.998 * x) ^ 2 * E ^ 2
        = Real.exp 16 * Real.exp (-(0.346 * x)) * Real.exp (0.35 * x) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    calc _ ≤ Real.exp x * (Real.exp x * (Real.exp (8 - 0.998 * x) * (4 * (x ^ 2 * E) * Real.exp (-(0.2 * x))))
          + Real.exp x ^ 2 * (Real.exp (8 - 0.998 * x) * (Real.exp (8 - 0.998 * x)
            * (4 * (x ^ 2 * E)) ^ 2))) := by gcongr
      _ = 4 * x ^ 2 * (Real.exp x ^ 2 * Real.exp (8 - 0.998 * x) * E * Real.exp (-(0.2 * x)))
          + 16 * x ^ 4 * (Real.exp x ^ 3 * Real.exp (8 - 0.998 * x) ^ 2 * E ^ 2) := by ring
      _ = (4 * Real.exp 8 * x ^ 2 * Real.exp (-(0.048 * x))
        + 16 * Real.exp 16 * x ^ 4 * Real.exp (-(0.346 * x))) * Real.exp (0.35 * x) := by
          rw [k1, k2]; ring
      _ ≤ _ := by gcongr
  have a9 : Real.exp x * (((N * u).choose 10 : ℝ) * (4 * p) ^ 10)
      ≤ 72 ^ 10 * x ^ 30 * Real.exp (-(0.5 * x)) := by
    have k : Real.exp x * Real.exp (0.35 * x) ^ 10 * E ^ 10 = Real.exp (-(0.5 * x)) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    have h9 := choose_mul_pow_le (N * u) 10 (show 0 ≤ 4 * p by positivity)
    calc _ ≤ Real.exp x * ((2 * Real.exp (0.35 * x) * (9 * x)) * (4 * (x ^ 2 * E))) ^ 10 := by
          refine mul_le_mul_of_nonneg_left (h9.trans ?_) hX0.le
          push_cast; gcongr
      _ = 72 ^ 10 * x ^ 30 * (Real.exp x * Real.exp (0.35 * x) ^ 10 * E ^ 10) := by ring
      _ = _ := by rw [k]
  have a10 : Real.exp x ^ 2 * (((40000 * v ^ 2).choose 5 : ℝ) * (4 * p) ^ 5)
      ≤ ((40000 * v ^ 2 : ℕ) * 4 : ℝ) ^ 5 * x ^ 10 * Real.exp (-(0.5 * x)) := by
    have k : Real.exp x ^ 2 * E ^ 5 = Real.exp (-(0.5 * x)) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have h9 := choose_mul_pow_le (40000 * v ^ 2) 5 (show 0 ≤ 4 * p by positivity)
    set sv : ℕ := 40000 * v ^ 2
    calc _ ≤ Real.exp x ^ 2 * ((sv : ℝ) * (4 * (x ^ 2 * E))) ^ 5 := by
          refine mul_le_mul_of_nonneg_left (h9.trans ?_) (by positivity)
          gcongr
      _ = ((sv : ℝ) * 4) ^ 5 * x ^ 10 * (Real.exp x ^ 2 * E ^ 5) := by ring
      _ = _ := by rw [k]
  linarith

section Window
open Classical

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The window** `1.999 log m ≤ p n ≤ 2.001 log m`. -/
theorem window (v m n K : ℕ) (hv : 1 ≤ v) (x p : ℝ) (hm : (m : ℝ) = Real.exp x)
    (hx1 : 10 ^ 9 * (v : ℝ) ^ 3 ≤ x) (hn : 0 < n) (hnlo : Real.exp (x / 2) ≤ n)
    (hnhi : (n : ℝ) ≤ Real.exp (0.6 * x)) (hK : 5 * ((v : ℝ) + 1) * x ≤ K) (hKn : 2 * K ≤ n)
    (hD : 24 * v * (2 * m) * (1603 * ((v : ℝ) + 1) * (40000 * v ^ 2)) * K * 7.4 ≤ (n : ℝ) * n)
    (hbig : 20 * x * Real.exp (0.01 * x) ≤ Real.exp (x / 2))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hL1 : 1.999 * x ≤ p * n) (hL2 : p * n ≤ 2.001 * x)
    (π : Equiv.Perm (Fin m)) :
    (1 - (1 - p * (1 / 2)) ^ n) ^ m - errW v x
      ≤ Pr3 p (2 * K / n) (fun c g h : Fin m → Fin n → Bool => Solv π v (4 * n) (122 * n ^ 2) c g h) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv3 : (v : ℝ) ≤ (v : ℝ) ^ 3 := le_self_pow₀ hvR (by norm_num)
  have hv23 : (v : ℝ) ^ 2 ≤ (v : ℝ) ^ 3 := pow_le_pow_right₀ hvR (by norm_num)
  have hx9 : 10 ^ 9 ≤ x := by nlinarith
  have hxv : 10 ^ 9 * (v : ℝ) ≤ x := by nlinarith
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by rw [hm]; exact Real.one_le_exp hx0
    exact_mod_cast this
  set L := p * n with hL
  have hLx2 : L ≤ x ^ 2 := by nlinarith
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast this
  have hKn' : (2 * K : ℝ) ≤ n := by exact_mod_cast hKn
  set q : ℝ := 2 * K / n
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [div_le_one hn']; exact hKn'
  have hqn : q * n = 2 * K := by simp only [q]; field_simp
  obtain ⟨off, hoff⟩ := exists_off m n hn
  set F := m / n + 1
  set s := 40000 * v ^ 2 with hs
  set τ := ⌈0.0001 * x / v⌉₊
  set z := ⌊1.14 * x⌋₊
  set z₁ := ⌈1.1 * x⌉₊
  set ℓ := ⌈0.3 * x⌉₊
  set u := ⌈8 * x⌉₊
  set m₁ := ⌈0.15 * x⌉₊
  set w := ⌈x / (1000 * v)⌉₊
  set B := ⌈0.56 * x⌉₊
  set N := ⌈Real.exp (0.35 * x)⌉₊
  set N₀ := ⌈Real.exp (0.01 * x)⌉₊
  have τ1 : 0.0001 * x / v ≤ τ := Nat.le_ceil _
  have τ2 : (τ : ℝ) ≤ 0.0001 * x / v + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have τ3 : (τ : ℝ) ≤ 0.0001 * x + 1 := by
    have : 0.0001 * x / v ≤ 0.0001 * x := div_le_self (by positivity) hvR
    linarith
  have zz1 : (z : ℝ) ≤ 1.14 * x := Nat.floor_le (by positivity)
  have zz2 : 1.14 * x - 1 ≤ z := by 
    have h := Nat.lt_floor_add_one (1.14 * x)
    have h' : 1.14 * x < (z : ℝ) + 1 := h
    linarith
  have y1 : 1.1 * x ≤ z₁ := Nat.le_ceil _
  have y2 : (z₁ : ℝ) ≤ 1.1 * x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have l1 : 0.3 * x ≤ ℓ := Nat.le_ceil _
  have l2 : (ℓ : ℝ) ≤ 0.3 * x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have u1 : 8 * x ≤ u := Nat.le_ceil _
  have u2 : (u : ℝ) ≤ 8 * x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have k1 : 0.15 * x ≤ m₁ := Nat.le_ceil _
  have k2 : (m₁ : ℝ) ≤ 0.15 * x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w1 : x / (1000 * v) ≤ w := Nat.le_ceil _
  have w2 : (w : ℝ) ≤ x / (1000 * v) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have B1 : 0.56 * x ≤ B := Nat.le_ceil _
  have B2 : (B : ℝ) ≤ 0.56 * x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have N1 : Real.exp (0.35 * x) ≤ N := Nat.le_ceil _
  have N2 : (N : ℝ) ≤ 2 * Real.exp (0.35 * x) := by
    have h' : (N : ℝ) < Real.exp (0.35 * x) + 1 := Nat.ceil_lt_add_one (Real.exp_pos (0.35 * x)).le
    have := Real.one_le_exp (show 0 ≤ 0.35 * x by positivity)
    linarith
  have N01 : Real.exp (0.01 * x) ≤ N₀ := Nat.le_ceil _
  have N02 : (N₀ : ℝ) ≤ 2 * Real.exp (0.01 * x) := by
    have h' : (N₀ : ℝ) < Real.exp (0.01 * x) + 1 := Nat.ceil_lt_add_one (Real.exp_pos (0.01 * x)).le
    have := Real.one_le_exp (show 0 ≤ 0.01 * x by positivity)
    linarith
  have hNpos : 0 < N := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hN₀pos : 0 < N₀ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have vw : (v : ℝ) * w ≤ 0.001 * x + v := by
    calc (v : ℝ) * w ≤ v * (x / (1000 * v) + 1) := by gcongr
      _ = _ := by field_simp; ring
  have vt : (τ : ℝ) * v ≤ 0.0001 * x + v := by
    calc (τ : ℝ) * v ≤ (0.0001 * x / v + 1) * v := by gcongr
      _ = _ := by field_simp
  have ws : 40 * v * x ≤ w * s := by
    have : (s : ℝ) = 40000 * v ^ 2 := by rw [hs]; push_cast; ring
    rw [this]
    calc 40 * v * x = x / (1000 * v) * (40000 * v ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have n1 : u + 2 * (8 * v * w + v * (B + 4 * u)) ≤ 2 * (w * s) := by
    have hvx : x ≤ v * x := by nlinarith
    have : ((u + 2 * (8 * v * w + v * (B + 4 * u)) : ℕ) : ℝ) ≤ ((2 * (w * s) : ℕ) : ℝ) := by
      push_cast
      have h1 : (v : ℝ) * (B + 4 * u) ≤ v * (32.56 * x + 5) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    exact_mod_cast this
  have n2 : z₁ + 2 * (4 * v * w + 36 * v) ≤ 2 * B := by
    have : ((z₁ + 2 * (4 * v * w + 36 * v) : ℕ) : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have n3 : 2 * (B + 4 * v * w + 36 * v) ≤ z := by
    have : ((2 * (B + 4 * v * w + 36 * v) : ℕ) : ℝ) ≤ (z : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have n4 : 2 * (4 * v * w + 36 * v) < ℓ := by
    have : ((2 * (4 * v * w + 36 * v) : ℕ) : ℝ) < (ℓ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have n5 : 2 * (4 * v * w + 4 * τ * v) < ℓ := by
    have : ((2 * (4 * v * w + 4 * τ * v) : ℕ) : ℝ) < (ℓ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have n6 : B ≤ 4 * m₁ := by
    have : ((B : ℕ) : ℝ) ≤ ((4 * m₁ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hsτ : s ≤ τ := by
    have h1 : (s : ℝ) ≤ 0.0001 * x / v := by
      rw [le_div_iff₀ (by linarith), hs]; push_cast; nlinarith
    exact_mod_cast h1.trans τ1
  have hexp1 : 1 ≤ Real.exp (0.01 * x) := Real.one_le_exp (by positivity)
  have hnbig : 20 * x * Real.exp (0.01 * x) ≤ n := hbig.trans hnlo
  have h20 : 20 * x ≤ n := le_trans (by nlinarith) hnbig
  have hN₀n : N₀ ≤ n := by
    have : (N₀ : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hwn : w ≤ n := by
    have : x / (1000 * v) ≤ x := div_le_self hx0 (by linarith)
    have : (w : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hBn : B + 4 ≤ n := by
    have : ((B + 4 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hsize : 3 * (2 * (4 * n) * (4 * n + 1)) + (6 * n + 2 * n * N₀) * (2 * Nat.log 2 n)
      ≤ 122 * n ^ 2 := by
    have hlog : (Nat.log 2 n : ℝ) ≤ x := by
      have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
      push_cast at h1
      have h2 := Real.log_le_log (by positivity) (h1.trans hnhi)
      rw [Real.log_pow, Real.log_exp] at h2
      have := Real.log_two_gt_d9
      have h0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
      nlinarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : ((3 * (2 * (4 * n) * (4 * n + 1)) + (6 * n + 2 * n * N₀) * (2 * Nat.log 2 n) : ℕ) : ℝ)
        ≤ ((122 * n ^ 2 : ℕ) : ℝ) := by
      push_cast
      have h3 : (6 + 2 * (N₀ : ℝ)) * (2 * Nat.log 2 n) ≤ n := by
        calc _ ≤ (6 + 2 * (2 * Real.exp (0.01 * x))) * (2 * x) := by gcongr
          _ ≤ (10 * Real.exp (0.01 * x)) * (2 * x) := by gcongr; linarith
          _ = 20 * x * Real.exp (0.01 * x) := by ring
          _ ≤ n := hnbig
      nlinarith
    exact_mod_cast this
  -- the events on the code
  set Uf : Fin m → Col n → Finset (Fin n) := fun j y => firstS s (off (π.symm j)) (pl y)
  have hUf : ∀ j y, (Uf j y).card ≤ s := fun j y => card_firstS_le _ _ _
  set t := 3 * (F * s)
  have hs1 : 1 ≤ s := by rw [hs]; have := pow_pos (show 0 < v by omega) 2; omega
  have hF1 : 1 ≤ F := Nat.succ_le_succ (Nat.zero_le _)
  have ht1 : 1 ≤ t := Nat.mul_pos (by norm_num) (Nat.mul_pos hF1 hs1)
  let Ev : (Fin m → Col n) → Prop := fun C => Typ τ z z₁ ℓ u m₁ C (fun k => Uf k (C k)) ∧
    (¬ ∃ i ∈ (univ : Finset (Fin n)), t ≤ load s off π (fun k => pl (C k)) i) ∧
    ¬ N₀ < (univ.filter fun j => (P (C j)).card < τ).card
  set 𝒜 := univ.filter fun A : Finset (Fin m) => A.card ≤ v
  have h𝒜 : ∀ A ∈ 𝒜, A.card ≤ v := fun A hA => (mem_filter.mp hA).2
  set eF := ((𝒜.card * n : ℕ) : ℝ) * (((v * (t * (4 * K))).choose K : ℝ) * q ^ K)
  set eH := (m : ℝ) * (Real.exp (q * n * (1 / 2 - 1)) / (1 / 2) ^ K
      + Real.exp (q * n * (2 - 1)) / 2 ^ (4 * K + 1))
  have hin : ∀ C : Fin m → Col n, Ev C →
      Pr q (fun h : Fin m → Fin n → Bool =>
        ¬ Solv π v (4 * n) (122 * n ^ 2) (fun k => (C k).1) (fun k => (C k).2) h) ≤ eH + (eF + eF) := by
    rintro C ⟨ht, hld, hsh⟩
    push_neg at hld
    have hsh' := not_lt.mp hsh
    -- detectors
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin m → Fin n, ∀ k k', (P (C (π k))).card < τ →
        (P (C (π k'))).card < τ → ψ k = ψ k' → k = k' := by
      set Sh := univ.filter fun k => (P (C (π k))).card < τ
      have hc : Sh.card ≤ n := by
        refine le_trans (le_of_eq ?_) (hsh'.trans hN₀n)
        exact card_bij (fun k _ => π k) (fun k hk => by simpa [Sh] using hk)
          (fun a _ b _ e => π.injective e) fun j hj => ⟨π.symm j, by simpa [Sh] using hj, by simp⟩
      have hc' : Fintype.card Sh ≤ Fintype.card (Fin n) := by simpa using hc
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc'
      refine ⟨fun k => if hk : k ∈ Sh then f ⟨k, hk⟩ else 0, fun k k' h1 h2 e => ?_⟩
      have a1 : k ∈ Sh := mem_filter.mpr ⟨mem_univ _, h1⟩
      have a2 : k' ∈ Sh := mem_filter.mpr ⟨mem_univ _, h2⟩
      simp only [dif_pos a1, dif_pos a2] at e
      exact congrArg Subtype.val (f.injective e)
    have b1 := Pr_BadH (n := n) (κ := Fin m) hq0 hq1 (l := 1 / 2) (b := 2) (by norm_num)
      (by norm_num) (by norm_num) K (4 * K)
    rw [Fintype.card_fin] at b1
    have b2 := Pr_false hq0 hq1 (UL τ (fun k => Uf k (C k)) π C) 𝒜 h𝒜 K (t * (4 * K))
    have b3 := Pr_false hq0 hq1 (UD τ ψ π C) 𝒜 h𝒜 K (t * (4 * K))
    refine (Pr_mono hq0 hq1 ?_).trans ((Pr_or hq0 hq1 _ _).trans (add_le_add b1
      ((Pr_or hq0 hq1 _ _).trans (add_le_add b2 b3))))
    intro h hns
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨g1, g2, g3⟩ := hcon
    have gh1 : ∀ k, K ≤ ones (h k) := fun k => by
      by_contra hc; exact g1 ⟨k, mem_univ k, Or.inl (not_le.mp hc)⟩
    have gh2 : ∀ k, ones (h k) ≤ 4 * K := fun k => by
      by_contra hc; exact g1 ⟨k, mem_univ k, Or.inr (not_le.mp hc)⟩
    have hf : ∀ (U' : Fin m → Finset (Fin n)), (∀ i, (univ.filter fun k => i ∈ U' k).card ≤ t) →
        (¬ ∃ Ai ∈ 𝒜 ×ˢ (univ : Finset (Fin n)), Ai.2 ∉ Ai.1.biUnion U' ∧
          K ≤ ∑ k ∈ Ai.1, ((univ.filter fun i => h k i = true) ∩
            row U' (fun k => supp (h k)) Ai.2).card ∧
          (row U' (fun k => supp (h k)) Ai.2).card ≤ t * (4 * K)) →
        ∀ A : Finset (Fin m), A.card ≤ v → ∀ i ∉ A.biUnion U', aval U' (fun k => supp (h k)) A i < K := by
      intro U' hU' hno A hA i hi
      by_contra hge; push_neg at hge
      refine hno ⟨(A, i), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hA⟩, mem_univ i⟩, hi, ?_, ?_⟩
      · rw [aval_eq] at hge
        have : (K : ℤ) ≤ ((∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩
            row U' (fun k => supp (h k)) i).card : ℕ) : ℤ) := by push_cast; exact hge
        exact_mod_cast this
      · exact (row_card_le U' h i (4 * K) gh2).trans (Nat.mul_le_mul_right _ (hU' i))
    have f1 := hf (UL τ (fun k => Uf k (C k)) π C) (fun i => by
      refine le_trans (card_le_card fun k hk => ?_) (hld i (mem_univ i)).le
      simp only [mem_filter, mem_univ, true_and, UL] at hk ⊢
      split_ifs at hk
      · simp at hk
      · simpa [Uf] using hk) g2
    have f2 := hf (UD τ ψ π C) (fun i => by
      refine le_trans (card_le_one.mpr fun k hk k' hk' => ?_) ht1
      have e1 : i ∈ UD τ ψ π C k := (mem_filter.mp hk).2
      have e2 : i ∈ UD τ ψ π C k' := (mem_filter.mp hk').2
      unfold UD at e1 e2
      by_cases c1 : (P (C (π k))).card < τ
      · by_cases c2 : (P (C (π k'))).card < τ
        · rw [if_pos c1] at e1; rw [if_pos c2] at e2
          exact hψ k k' c1 c2 ((mem_singleton.mp e1).symm.trans (mem_singleton.mp e2))
        · rw [if_neg c2] at e2; simp at e2
      · rw [if_neg c1] at e1; simp at e1) g3
    obtain ⟨n', hn1, N', hN', rest⟩ := solv_of_typ (s := s) h π ht (fun k hk => by
        have hsub := firstS_sub s (off (π.symm k)) (pl (C k))
        rw [← P_eq] at hsub
        refine ⟨hsub, le_antisymm (hUf _ _) (card_firstS_ge _ _ _ ?_)⟩
        rw [← P_eq]; exact hsτ.trans hk)
      n1 n2 n3 n4 n5 n6 hsh' hN₀n ψ hψ gh1 (by omega) hwn hBn f1 f2
    exact hns ⟨n', hn1, N', hN'.trans hsize, rest⟩
  -- the probability of the code events
  have μ0 : ∀ y : Col n, 0 ≤ mu n p y := sgnLawC_nonneg hp0 (by linarith)
  have μ1 : ∑ y : Col n, mu n p y = 1 := sgnLawC_sum p
  set T := Real.exp (p * n * (0.0005 - 1) / 2) / 0.0005 ^ τ
  set Lt := Real.exp (p * n * (1 / 2 - 1)) / (1 / 2) ^ z
  set H := Real.exp (p * n * (0.15 - 1) / 2) / 0.15 ^ m₁
  set Z3 := 1.1 ^ τ * Real.exp (p * n * (0.0005 + 1.1 - 2) / 2) / (0.0005 ^ τ * 1.1 ^ z₁)
  have hT0 : 0 ≤ T := by positivity
  have hT := eT hx0 hL1 τ3
  have typ := Pr_typ (κ := Fin m) (n := n) (p := p) (a := 0.0005) (a₂ := 1 / 2) (a₃ := 0.15)
    (a₄ := 0.15) (b := 1.1) hp0 hp1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (τ := τ) (z := z) (z₁ := z₁) (ℓ := ℓ) (u := u) (m₁ := m₁) (s := s) hNpos Uf hUf
    (m := (m : ℝ)) (T := T) (Lt := Lt) (H := H) (Z3 := Z3) (by simp) rfl rfl rfl rfl
  rw [PG_zero, Fintype.card_fin] at typ
  have terms := typ_terms (x := x) (p := p) (T := T) (Lt := Lt) (H := H) (Z3 := Z3)
    (Zu := Real.exp (p * n) / 2 ^ u) (Zl := Real.exp (p * n * (0.15 - 1)) / 0.15 ^ ℓ) v u N hx hp0
    (est_p hLx2 hnlo rfl) (by linarith) N1 N2 hT0 (by positivity) (by positivity) hT
    (eLt hx0 hL1 zz1) (SuperGap.Sgn.eH hx0 hL1 k2) (eZ3 hx0 hL1 τ3 y1) (eZu hx0 hL2 u1) (eZl hx0 hL1 l2)
  have ld : PG (mu n p) (fun C : Fin m → Col n => ∃ i ∈ (univ : Finset (Fin n)),
      t ≤ load s off π (fun k => pl (C k)) i) ≤ 1 * x ^ 0 * Real.exp (-(0.4 * x)) := by
    rw [PG_plus p fun d => ∃ i ∈ (univ : Finset (Fin n)), t ≤ load s off π d i]
    refine (Pr_load (by positivity) (by linarith) s off F hoff π t).trans ?_
    rw [pow_zero, one_mul, one_mul]
    refine est_load F s hx0 hn' hnhi ?_ hs1
    rw [← hm, div_le_iff₀ hn']
    have : m < (m / n + 1) * n := by
      have h1 := Nat.div_add_mod m n; have h2 := Nat.mod_lt m hn
      calc m = n * (m / n) + m % n := h1.symm
        _ < n * (m / n) + n := by omega
        _ = _ := by ring
    exact_mod_cast this.le
  have sh : PG (mu n p) (fun C : Fin m → Col n =>
      N₀ < (univ.filter fun j => (P (C j)).card < τ).card)
      ≤ Real.exp 8 * x ^ 0 * Real.exp (-(0.008 * x)) := by
    have cS : PC (mu n p) (fun y : Col n => (P y).card < τ) ≤ T := by
      have := col_short hp0 hp1 (a := 0.0005) (by norm_num) (by norm_num) τ ∅
        (fun y : Col n => (P y).card < τ) fun y h => ⟨by simp, h⟩
      rwa [card_empty, pow_zero, one_mul] at this
    have h1 := PG_markov (κ := Fin m) μ0 μ1 (fun C l => (P (C l)).card < τ) N₀ hN₀pos T fun l =>
      (le_of_eq (PG_col μ1 l fun y => (P y).card < τ)).trans cS
    refine (PG_mono μ0 fun C hC => ?_).trans (h1.trans ?_)
    · convert hC
    · rw [Fintype.card_fin, hm, div_le_iff₀ (by exact_mod_cast hN₀pos)]
      have k : Real.exp x * Real.exp (8 - 0.998 * x)
          = Real.exp 8 * Real.exp (-(0.008 * x)) * Real.exp (0.01 * x) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp x * T ≤ Real.exp x * Real.exp (8 - 0.998 * x) := by gcongr
        _ = Real.exp 8 * Real.exp (-(0.008 * x)) * Real.exp (0.01 * x) := k
        _ ≤ Real.exp 8 * Real.exp (-(0.008 * x)) * N₀ := by gcongr
        _ = _ := by ring
  have hev : PG (mu n p) (fun C : Fin m → Col n => ¬ Ev C)
      ≤ (1 - (1 - (1 - p * (1 / 2)) ^ n) ^ m) + (errW v x - 2 * x ^ 0 * Real.exp (-(0.5 * x))
          - 2 * (v + 1) * x ^ 0 * Real.exp (-(1 * x))) := by
    refine (PG_mono μ0 (Q := fun C => (¬ Typ τ z z₁ ℓ u m₁ C fun k => Uf k (C k)) ∨
      ((∃ i ∈ (univ : Finset (Fin n)), t ≤ load s off π (fun k => pl (C k)) i) ∨
        N₀ < (univ.filter fun j => (P (C j)).card < τ).card)) fun C hC => ?_).trans
      ((PG_or μ0 _ _).trans ((add_le_add typ ((PG_or μ0 _ _).trans (add_le_add ld sh))).trans ?_))
    · by_contra hcon
      simp only [not_or, not_not] at hcon
      exact hC ⟨hcon.1, hcon.2.1, hcon.2.2⟩
    · rw [hm]; unfold errW; linarith
  -- input code errors
  have hA0 : (0 : ℝ) ≤ (𝒜.card : ℝ) := Nat.cast_nonneg _
  have hA : (𝒜.card : ℝ) ≤ (v + 1) * Real.exp (v * x) := by
    have h1 : (𝒜.card : ℝ) ≤ (((v + 1) * m ^ v : ℕ) : ℝ) := by exact_mod_cast card_active m v hm1
    refine h1.trans (le_of_eq ?_)
    push_cast; rw [hm, ← Real.exp_nat_mul]
  have hK5 : 5 * x ≤ K := le_trans (by nlinarith) hK
  have t8 : eH ≤ 2 * x ^ 0 * Real.exp (-(0.5 * x)) := by
    have := est_in K hK5 hx0
    simp only [eH]; rw [hqn, hm]; exact this
  have hmnle : (n : ℝ) ≤ m := by rw [hm]; exact hnhi.trans (Real.exp_le_exp.mpr (by linarith))
  have hF2 : (F : ℝ) * n ≤ 2 * m := by
    have : (m / n) * n ≤ m := Nat.div_mul_le_self m n
    have h1 : ((m / n : ℕ) : ℝ) * n ≤ m := by exact_mod_cast this
    simp only [F]; push_cast; linarith
  have t9 : eF ≤ (v + 1) * x ^ 0 * Real.exp (-(1 * x)) := by
    have := est_false (N := (n : ℝ)) (q := q) v K F s hx0 hK0 hK hA0 hA hn'
      (hnhi.trans (Real.exp_le_exp.mpr (by linarith))) rfl (by
        have e : (24 * v * F * s * K * 7.4 : ℝ) * n = 24 * v * (F * n) * s * K * 7.4 := by ring
        have e2 : (24 * v * F * s * K * 7.4 : ℝ) * n ≤ n * n := by
          rw [e]; refine le_trans ?_ hD
          have : (s : ℝ) ≤ 1603 * (v + 1) * (40000 * v ^ 2) := by
            rw [hs]; push_cast; nlinarith [sq_nonneg (v : ℝ)]
          gcongr
        exact le_of_mul_le_mul_right e2 hn')
    simp only [eF]; push_cast at this ⊢; exact this
  -- together
  have hfail : Pr3 p q (fun c g h : Fin m → Fin n → Bool => ¬ Solv π v (4 * n) (122 * n ^ 2) c g h)
      ≤ PG (mu n p) (fun C : Fin m → Col n => ¬ Ev C) + (eH + (eF + eF)) := by
    have hpt : ∀ C : Fin m → Col n, Pr q (fun h : Fin m → Fin n → Bool =>
        ¬ Solv π v (4 * n) (122 * n ^ 2) (fun k => (C k).1) (fun k => (C k).2) h)
        ≤ (if ¬ Ev C then 1 else 0) + (eH + (eF + eF)) := by
      intro C
      by_cases hC : Ev C
      · rw [if_neg (not_not.mpr hC), zero_add]; exact hin C hC
      · rw [if_pos hC]
        have h1 : Pr q (fun h : Fin m → Fin n → Bool =>
          ¬ Solv π v (4 * n) (122 * n ^ 2) (fun k => (C k).1) (fun k => (C k).2) h) ≤ 1 := by
          refine (Pr_mono hq0 hq1 (Q := fun _ => True) fun _ _ => trivial).trans (le_of_eq ?_)
          rw [Pr_const' q True, if_pos trivial]
        have : 0 ≤ eH + (eF + eF) := by positivity
        linarith
    have h2 : Pr3 p q (fun c g h : Fin m → Fin n → Bool => ¬ Solv π v (4 * n) (122 * n ^ 2) c g h)
        = Ex (mu n p) (fun C : Fin m → Col n => Pr q (fun h : Fin m → Fin n → Bool =>
          ¬ Solv π v (4 * n) (122 * n ^ 2) (fun k => (C k).1) (fun k => (C k).2) h)) := by
      rw [← conv]; rfl
    rw [h2]
    refine (Ex_mono μ0 hpt).trans (le_of_eq ?_)
    rw [Ex_add μ1]; congr 1
    unfold PG; congr 1; funext C
    by_cases hC : Ev C
    · rw [if_neg (not_not.mpr hC), if_neg (not_not.mpr hC)]
    · rw [if_pos hC, if_pos hC]
  rw [Pr3_compl] at hfail
  linarith
end Window

/-- A network for `ReadsAllS` is a `Solv` network. -/
lemma solv_of_reads {n : ℕ} (hn : 0 < n) {κ : Type} [Fintype κ] [DecidableEq κ] {π : Equiv.Perm κ}
    {v : ℕ} {c g h : κ → Fin n → Bool}
    (H : ∃ N ∈ nets 2 (n + n) (3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n)),
      ReadsAllS π v c g h N) : Solv π v (4 * n) (122 * n ^ 2) c g h := by
  obtain ⟨N, hN, hr⟩ := H
  refine ⟨n + n, by omega, N, (mem_nets.mp hN).trans ?_, Fin.castAddEmb n, Fin.castAddEmb n,
    fun A hA j => ?_⟩
  · have := Nat.log_le_self 2 n
    have h2 : n * Nat.log 2 n ≤ n * n := Nat.mul_le_mul_left _ this
    have h3 : n ≤ n * n := Nat.le_mul_of_pos_left _ hn
    calc _ = 24 * (n * n) + 12 * n + 8 * (n * Nat.log 2 n) := by ring
      _ ≤ 122 * (n * n) := by omega
      _ = _ := by ring
  · have e : pad (Fin.castAddEmb n) (fun b => ∑ k ∈ A, if h k b = true then (1 : ℤ) else 0)
        = inpD h A := by
      funext i
      induction i using Fin.addCases with
      | left b =>
        rw [show Fin.castAdd n b = Fin.castAddEmb n b from rfl, pad_apply]
        simp [inpD]
      | right b =>
        simp only [inpD, Fin.addCases_right]
        unfold pad; rw [Function.extend_apply']; · rfl
        rintro ⟨a, ha⟩
        have := congrArg Fin.val ha
        simp at this; omega
    rw [e]; exact hr A hA j

set_option maxHeartbeats 2000000 in
/-- **±1 codes at every density.** For every fixed `v ≥ 1` there is a constant `C` such that for
every `η > 0` and all large `m` there is `n ≤ C √(m log m)` for which, at every density with
`p n ≤ (log m)²`, a random ±1 code is implemented by a ReLU network of depth 2, width `4 n` and at
most `122 n²` bits with probability at least `(1 - (1 - p/2)ⁿ)^m - η`. -/
theorem sgn_sharp (v : ℕ) (hv : 1 ≤ v) : ∃ C : ℝ, ∀ η > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∃ (n : ℕ) (q : ℝ), 0 < n ∧ (n : ℝ) ≤ C * √(m * Real.log m) ∧ 0 ≤ q ∧ q ≤ 1 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * n ≤ Real.log m ^ 2 → ∀ π : Equiv.Perm (Fin m),
        (1 - (1 - p * (1 / 2)) ^ n) ^ m - η
          ≤ Pr3 p q (fun c g h : Fin m → Fin n → Bool => Solv π v (4 * n) (122 * n ^ 2) c g h) := by
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hQc : (1 : ℝ) ≤ 40000 * v ^ 2 := by nlinarith
  obtain ⟨C, hC⟩ := exists_paramsQ v (40000 * v ^ 2) hQc
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨X1, hX1⟩ := errS_small 2.001 (by norm_num) v hη
  obtain ⟨X2, hX2⟩ := errW_small v hη
  obtain ⟨X3, hX3⟩ := ev_poly_le 20 1 (a := 0.49) (η := 1) (by norm_num) one_pos
  obtain ⟨X4, hX4⟩ := ev_poly_le 1 2 (a := 0.5) (η := 0.0001) (by norm_num) (by norm_num)
  obtain ⟨X5, hX5⟩ := ev_poly_le 1 0 (a := (1 - 0.9995) / 2) (η := η) (by norm_num) hη
  obtain ⟨m₀, H⟩ := hC (max (10 ^ 9 * (v : ℝ) ^ 3) (max X1 (max X2 (max X3 (max X4 X5)))))
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨n, K, e, g1, g0, hn, hnlo, hnhi, hK, hKn, hw, hD, b1, b2, b3⟩ := H m hm
  set x := Real.log m
  simp only [max_le_iff] at g1
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := g1
  have hx9 : 10 ^ 9 ≤ x := by nlinarith [one_le_pow₀ hvR (n := 3)]
  have hx0 : 0 ≤ x := by linarith
  have hq0 : (0 : ℝ) ≤ 2 * K / n := by positivity
  refine ⟨n, 2 * K / n, hn, b1, hq0, b3, fun p hp0 hp1 hL2 π => ?_⟩
  have hp4 : p ≤ 0.0001 := by
    refine (est_p hL2 hnlo rfl).trans (le_trans (le_of_eq ?_) (hX4 x y4))
    rw [one_mul]; congr 2; ring
  rcases lt_or_ge (p * n) (1.999 * x) with h1 | h1
  · have a1 := est_sparse_gen (x := x) (p := p * (1 / 2)) (a := 0.9995) m n e hx0 (by norm_num)
      (by norm_num) (by positivity) (by linarith) (by linarith)
    have a2 := hX5 x y5
    have a3 : 0 ≤ Pr3 p (2 * K / n) (fun c g h : Fin m → Fin n → Bool =>
        Solv π v (4 * n) (122 * n ^ 2) c g h) :=
      sum_nonneg fun c _ => mul_nonneg (Wt_nn hp0 hp1 c)
        (Pr2_nonneg (by norm_num) (by norm_num) hq0 b3 _)
    linarith
  · rcases le_or_gt (p * n) (2.001 * x) with h2 | h2
    · have hbig : 20 * x * Real.exp (0.01 * x) ≤ Real.exp (x / 2) := by
        have := hX3 x y3
        rw [pow_one] at this
        calc 20 * x * Real.exp (0.01 * x)
            = 20 * x * Real.exp (-(0.49 * x)) * Real.exp (x / 2) := by
              rw [mul_assoc (20 * x), ← Real.exp_add]; congr 2; ring
          _ ≤ 1 * Real.exp (x / 2) := by gcongr
          _ = _ := one_mul _
      have := window v m n K hv x p e y0 hn hnlo hnhi hK hKn hD hbig hp0 (by linarith) h1 h2 π
      linarith [hX2 x y2]
    · have hD' : 24 * v * (2 * m) * (1603 * ((v : ℝ) + 1)) * K * 7.4 ≤ (n : ℝ) * n := by
        refine le_trans ?_ hD
        have : 1603 * ((v : ℝ) + 1) ≤ 1603 * ((v : ℝ) + 1) * (40000 * v ^ 2) :=
          le_mul_of_one_le_right (by positivity) hQc
        gcongr
      have a1 := limitS_dense v m n K x p 2.001 (by norm_num) e g0 hn hnlo hnhi hK hKn hw hD' hp0
        hp1 h2.le hL2 π
      have a2 := Pr3_mono hp0 hp1 hq0 b3 (S := fun c g h : Fin m → Fin n → Bool =>
        Solv π v (4 * n) (122 * n ^ 2) c g h) fun c g h => solv_of_reads (π := π) (v := v) hn
      have a3 : (1 - (1 - p * (1 / 2)) ^ n) ^ m ≤ 1 := by
        have h0 : 0 ≤ (1 - p * (1 / 2)) ^ n := pow_nonneg (by linarith) n
        have h3 : (1 - p * (1 / 2)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        exact pow_le_one₀ (by linarith) (by linarith)
      linarith [hX1 x y1]

/-- **No ReLU network does better**, whatever its width and size. -/
theorem sgn_upper {n W Bd v : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (π : Equiv.Perm κ) (hv : 1 ≤ v) :
    Pr3 p q (fun c g h : κ → Fin n → Bool => Solv π v W Bd c g h)
      ≤ (1 - (1 - p * (1 / 2)) ^ n) ^ Fintype.card κ := by
  refine (Pr3_mono hp0 hp1 hq0 hq1 fun c g h H => ?_).trans (thresholdCS_upper hp0 hp1 hq0 hq1 π hv)
  obtain ⟨n', -, N, -, ei, eo, hr⟩ := H
  exact ⟨fun A i => N.eval (pad ei fun b => ∑ k ∈ A, if h k b = true then 1 else 0) (eo i),
    fun A i => net_eval_nonneg (by norm_num) N _ _, hr⟩

end SuperGap.Sgn
