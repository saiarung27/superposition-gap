import SuperGap.SharpLimit
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Theorem C as a limit theorem, for 0/1 codes and for ±1 codes

* `thresholdC_limit`: 0/1 codes with `a log m ≤ p n ≤ (log m)²`, `a > 1`: the failure
  probability tends to zero.
* `thresholdCS_limit`: ±1 codes with `a log m ≤ p n ≤ (log m)²`, `a > 2`: the same.

Both networks have width `O(√(m log m))` and `O(m log m)` bits.
-/

/-- **Theorem C as a limit.** Above `log m` by any constant factor, success is certain in the
limit. -/
theorem thresholdC_limit (v : ℕ) : ∃ C : ℝ, ∀ a > 1, ∀ η > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∃ (n B : ℕ) (q : ℝ), 0 < n ∧ (n : ℝ) ≤ C * √(m * Real.log m) ∧
      (B : ℝ) ≤ C * (m * Real.log m) ∧ 0 ≤ q ∧ q ≤ 1 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → a * Real.log m ≤ p * n → p * n ≤ Real.log m ^ 2 →
        ∀ π : Equiv.Perm (Fin m),
        1 - η ≤ Pr2 p q (fun c h : Fin m → Fin n → Bool =>
              ∃ N ∈ nets 2 (n + n) B, ReadsAll π v c h N) := by
  obtain ⟨C, hC⟩ := thresholdD_limit v
  refine ⟨C, fun a ha η hη => ?_⟩
  obtain ⟨m₁, h1⟩ := hC (η / 2) (by linarith)
  obtain ⟨X, hX⟩ := ev_poly_le 1 0 (a := a - 1) (η := η / 2) (by linarith) (by linarith)
  refine ⟨max m₁ ⌈Real.exp X⌉₊, fun m hm => ?_⟩
  obtain ⟨n, B, q, hn, hw, hB, hq0, hq1, H⟩ := h1 m (le_trans (le_max_left _ _) hm)
  refine ⟨n, B, q, hn, hw, hB, hq0, hq1, fun p hp0 hp1 hL1 hL2 π => ?_⟩
  have h2 := H p hp0 hp1 hL2 π
  have hm0 : Real.exp X ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm0
  have hx : X ≤ Real.log m := by rw [Real.le_log_iff_exp_le hmpos]; exact hm0
  have h3 := hX _ hx
  rw [pow_zero, mul_one, one_mul] at h3
  have hb0 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  have hb1 : (1 - p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h4 : (1 - p) ^ n ≤ Real.exp (-(p * n)) := by
    have := Real.add_one_le_exp (-p)
    refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 - p ≤ Real.exp (-p)) n).trans
      (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h5 : (m : ℝ) * (1 - p) ^ n ≤ η / 2 := by
    refine le_trans ?_ h3
    calc (m : ℝ) * (1 - p) ^ n ≤ Real.exp (Real.log m) * Real.exp (-(p * n)) := by
          rw [Real.exp_log hmpos]; gcongr
      _ ≤ Real.exp (Real.log m) * Real.exp (-(a * Real.log m)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h6 : 1 - (m : ℝ) * (1 - p) ^ n ≤ (1 - (1 - p) ^ n) ^ m := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 - p) ^ n by linarith) m
    calc _ = 1 + (m : ℝ) * -(1 - p) ^ n := by ring
      _ ≤ (1 + -(1 - p) ^ n) ^ m := this
      _ = _ := by congr 1
  linarith

set_option maxHeartbeats 4000000 in
/-- Parameters for large `m`: a width `n` and an input size `K` with every inequality needed. -/
theorem exists_params (v : ℕ) : ∃ C : ℝ, ∀ X1 : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ n K : ℕ,
    (m : ℝ) = Real.exp (Real.log m) ∧ X1 ≤ Real.log m ∧ 200000 * ((v : ℝ) + 1) ≤ Real.log m ∧
    0 < n ∧ Real.exp (Real.log m / 2) ≤ n ∧ (n : ℝ) ≤ Real.exp (0.6 * Real.log m) ∧
    5 * ((v : ℝ) + 1) * Real.log m ≤ K ∧ 2 * K ≤ n ∧ Real.log m ^ 2 + 1 ≤ n ∧
    24 * v * (2 * m) * (1603 * ((v : ℝ) + 1)) * K * 7.4 ≤ (n : ℝ) * n ∧
    (n : ℝ) ≤ C * √(m * Real.log m) ∧
    ((3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n) : ℕ) : ℝ)
      ≤ C * (m * Real.log m) ∧ (2 * K / n : ℝ) ≤ 1 := by
  set V : ℝ := (v : ℝ) + 1 with hV
  have hV1 : 1 ≤ V := by have : (0:ℝ) ≤ v := Nat.cast_nonneg v; linarith
  set D : ℝ := 4000000 * V ^ 3 with hDdef
  have hV3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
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
  have hDn : 24 * v * (2 * m) * (1603 * ((v : ℝ) + 1)) * K * 7.4 ≤ (n : ℝ) * n := by
    have h1 : D * (m * x) ≤ n * n := by rw [← hRsq]; gcongr
    refine le_trans ?_ h1
    have hvV : (v : ℝ) ≤ V := by linarith
    have hG : 1603 * ((v : ℝ) + 1) ≤ 1603 * V := le_refl _
    calc _ ≤ 24 * V * (2 * m) * (1603 * V) * (6 * V * x) * 7.4 := by gcongr
      _ = 3416313.6 * (V ^ 3 * (m * x)) := by ring
      _ ≤ 4000000 * (V ^ 3 * (m * x)) := by gcongr; norm_num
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

section S
open Classical
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The network `N` implements `π` for the ±1 code with nonzero pattern `c` and signs `g`. -/
def ReadsAllS (π : Equiv.Perm κ) (v : ℕ) (c g h : κ → Fin n → Bool) (N : Net 2 (n + n)) : Prop :=
  ∀ A : Finset κ, A.card ≤ v → ∀ j,
    thrS (fun i => N.eval (inpD h A) (Fin.castAdd n i)) (c j) (g j) ↔ j ∈ A.image π

/-- Probability over a random ±1 output code (pattern Bernoulli `p`, fair signs) and a random
input code (Bernoulli `q`). -/
noncomputable def Pr3 (p q : ℝ)
    (R : (κ → Fin n → Bool) → (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop) : ℝ :=
  ∑ c : κ → Fin n → Bool, Wt p c * Pr2 (1 / 2) q (R c)

lemma Pr3_mono {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {R S : (κ → Fin n → Bool) → (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop}
    (H : ∀ c g h, R c g h → S c g h) : Pr3 p q R ≤ Pr3 p q S :=
  sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    (Pr2_mono (by norm_num) (by norm_num) hq0 hq1 (H c)) (Wt_nn hp0 hp1 c)

lemma Pr3_compl (p q : ℝ)
    (R : (κ → Fin n → Bool) → (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop) :
    Pr3 p q (fun c g h => ¬ R c g h) = 1 - Pr3 p q R := by
  have h1 : ∑ c : κ → Fin n → Bool, Wt p c = 1 := Wt_sum p
  have h3 : Pr3 p q (fun c g h => ¬ R c g h)
      = ∑ c : κ → Fin n → Bool, Wt p c - Pr3 p q R := by
    unfold Pr3; rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Pr2_compl (1 / 2) q (R c)]; ring
  rw [h3, h1]

lemma inp_embed (U : κ → Finset (Fin n)) (h : κ → Fin n → Bool) (A : Finset κ) :
    embedIn U (fun k => supp (h k)) A = inpD h A := by
  funext i
  induction i using Fin.addCases with
  | left b =>
    simp only [embedIn, inpD, Fin.addCases_left, xin]
    exact sum_congr rfl fun k _ => by simp [supp]
  | right b => simp only [embedIn, inpD, Fin.addCases_right]
end S

/-- Too few `+1` entries. -/
lemma est_plus {x L a : ℝ} (s : ℕ) (ha : 2 < a) (hx : 0 ≤ x) (hL : a * x ≤ L) :
    Real.exp x * (Real.exp (L * (1 / 2) * ((a - 2) / (2 * a) - 1)) / ((a - 2) / (2 * a)) ^ s)
      ≤ (((a - 2) / (2 * a)) ^ s)⁻¹ * x ^ 0 * Real.exp (-((a - 2) / 4 * x)) := by
  have hd : 0 < (a - 2) / (2 * a) := div_pos (by linarith) (by linarith)
  have e1 : (a - 2) / (2 * a) - 1 = -((a + 2) / (2 * a)) := by field_simp; ring
  have h1 : L * (1 / 2) * ((a - 2) / (2 * a) - 1) ≤ -((a + 2) / 4 * x) := by
    rw [e1]
    have h2 : a * x * ((a + 2) / (2 * a)) = (a + 2) / 2 * x := by field_simp
    have h3 : a * x * ((a + 2) / (2 * a)) ≤ L * ((a + 2) / (2 * a)) :=
      mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) (by linarith))
    linarith
  calc _ = (((a - 2) / (2 * a)) ^ s)⁻¹
          * (Real.exp x * Real.exp (L * (1 / 2) * ((a - 2) / (2 * a) - 1))) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (((a - 2) / (2 * a)) ^ s)⁻¹ * (Real.exp x * Real.exp (-((a + 2) / 4 * x))) := by gcongr
    _ = _ := by rw [← Real.exp_add, pow_zero, mul_one]; congr 2; ring

/-- Short patterns do not occur when `L ≥ 2x`. -/
lemma est_T2 {x L : ℝ} (hx : 0 ≤ x) (hL : 2 * x ≤ L) :
    Real.exp x * (Real.exp (L * (1 / 100 - 1)) / (1 / 100) ^ ⌈L / 100⌉₊)
      ≤ Real.exp 5 * x ^ 0 * Real.exp (-(0.5 * x)) := by
  have hy : (0 : ℝ) ≤ L / 0.9 := div_nonneg (by linarith) (by norm_num)
  have h := est_T hy (show 0.9 * (L / 0.9) ≤ L by rw [mul_div_cancel₀]; norm_num)
  calc _ ≤ Real.exp x * Real.exp (5 - 0.846 * (L / 0.9)) := by gcongr
    _ = Real.exp (x + (5 - 0.846 * (L / 0.9))) := by rw [← Real.exp_add]
    _ ≤ Real.exp (5 + -(0.5 * x)) := by
        apply Real.exp_le_exp.mpr
        have : 0.846 * (L / 0.9) = 0.94 * L := by ring
        rw [this]; linarith
    _ = _ := by rw [Real.exp_add, pow_zero, mul_one]

/-- The constant `δ^s` with `δ = (a - 2) / (2a)`, `s = 1602 (v + 1)`. -/
noncomputable irreducible_def dS (a : ℝ) (v : ℕ) : ℝ := ((a - 2) / (2 * a)) ^ (1602 * (v + 1))

/-- The total error for ±1 codes. -/
noncomputable def errS (a : ℝ) (v : ℕ) (x : ℝ) : ℝ :=
  Real.exp 5 * x ^ 0 * Real.exp (-(0.5 * x))
  + 1 * x ^ 0 * Real.exp (-(1 * x))
  + (dS a v)⁻¹ * x ^ 0 * Real.exp (-((a - 2) / 4 * x))
  + 2 * x ^ 0 * Real.exp (-(0.5 * x))
  + 1 * x ^ 0 * Real.exp (-(0.4 * x))
  + (v + 1) * (v * (1602 * (v + 1))) ^ (2 * v + 3) * x ^ (4 * (2 * v + 3)) * Real.exp (-(0.5 * x))
  + (v + 1) * x ^ 0 * Real.exp (-(1 * x))

lemma errS_small (a : ℝ) (ha : 2 < a) (v : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ X : ℝ, ∀ x ≥ X, errS a v x ≤ η := by
  have h : Filter.Tendsto (errS a v) Filter.atTop (nhds 0) := by
    unfold errS
    have := ((((((poly_exp_zero (Real.exp 5) 0 (a := 0.5) (by norm_num)).add
      (poly_exp_zero 1 0 (a := 1) (by norm_num))).add
      (poly_exp_zero (dS a v)⁻¹ 0 (a := (a - 2) / 4)
        (by linarith))).add
      (poly_exp_zero 2 0 (a := 0.5) (by norm_num))).add
      (poly_exp_zero 1 0 (a := 0.4) (by norm_num))).add
      (poly_exp_zero ((v + 1) * (v * (1602 * (v + 1))) ^ (2 * v + 3)) (4 * (2 * v + 3))
        (a := 0.5) (by norm_num))).add
      (poly_exp_zero (v + 1) 0 (a := 1) (by norm_num))
    simpa using this
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hη))
  exact ⟨X, fun x hx => (hX x hx).le⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
open Classical in
/-- ±1 codes with `a log m ≤ p n ≤ (log m)²`, `a > 2`. -/
theorem limitS_dense (v m n K : ℕ) (x p a : ℝ) (ha : 2 < a) (hm : (m : ℝ) = Real.exp x)
    (hx1 : 200000 * (v + 1) ≤ x) (hn : 0 < n) (hnlo : Real.exp (x / 2) ≤ n)
    (hnhi : (n : ℝ) ≤ Real.exp (0.6 * x)) (hK : 5 * (v + 1) * x ≤ K) (hKn : 2 * K ≤ n)
    (hw : x ^ 2 + 1 ≤ n)
    (hD : 24 * v * (2 * m) * (1603 * ((v : ℝ) + 1)) * K * 7.4 ≤ (n : ℝ) * n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hLa : a * x ≤ p * n) (hL2 : p * n ≤ x ^ 2)
    (π : Equiv.Perm (Fin m)) :
    1 - errS a v x
      ≤ Pr3 p (2 * K / n) (fun c g h : Fin m → Fin n → Bool => ∃ N ∈ nets 2 (n + n)
          (3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n)),
            ReadsAllS π v c g h N) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hx : 1 ≤ x := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by rw [hm]; exact Real.one_le_exp hx0
    exact_mod_cast this
  set L := p * n with hL
  have hL0 : 0 ≤ L := by positivity
  have hL2x : 2 * x ≤ L := by nlinarith
  have hL1 : 0.9 * x ≤ L := by linarith
  have hLbig : 180000 * ((v : ℝ) + 1) ≤ L := by nlinarith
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
  set G := 1602 * (v + 1)
  set tS := ⌈L / 100⌉₊
  set W := ⌈L / (800 * (v + 1))⌉₊
  have hW1 : L / (800 * (v + 1)) ≤ W := Nat.le_ceil _
  have hW2 : (W : ℝ) < L / (800 * (v + 1)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hWpos : 0 < W := by
    have : (0 : ℝ) < W := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hW1
    exact_mod_cast this
  have htS : L / 100 ≤ tS := Nat.le_ceil _
  have htS0 : 0 < tS := by
    have : (0 : ℝ) < tS := lt_of_lt_of_le (by linarith) htS
    exact_mod_cast this
  set 𝒜 := univ.filter fun A : Finset (Fin m) => A.card ≤ v
  have hmn : Real.exp x / n ≤ (F : ℝ) := by
    rw [← hm, div_le_iff₀ hn']
    have : m < (m / n + 1) * n := by
      have h1 := Nat.div_add_mod m n; have h2 := Nat.mod_lt m hn
      calc m = n * (m / n) + m % n := h1.symm
        _ < n * (m / n) + n := by omega
        _ = _ := by ring
    exact_mod_cast this.le
  have hmnle : (n : ℝ) ≤ m := by
    rw [hm]; exact hnhi.trans (Real.exp_le_exp.mpr (by linarith))
  have hF2 : (F : ℝ) * n ≤ 2 * m := by
    have : (m / n) * n ≤ m := Nat.div_mul_le_self m n
    have h1 : ((m / n : ℕ) : ℝ) * n ≤ m := by exact_mod_cast this
    simp only [F]; push_cast; linarith
  have hw1 : ((⌊4 * L⌋₊ : ℕ) : ℤ)
      ≤ 2 * (((1602 * (v + 1) : ℕ) : ℤ) - ((2 * (v + 1) : ℕ) : ℤ)) * (W : ℤ) := by
    have h1 : ((⌊4 * L⌋₊ : ℕ) : ℝ) ≤ 4 * L := Nat.floor_le (by positivity)
    have h2 : 4 * L ≤ 2 * (1600 * (v + 1)) * W := by
      calc 4 * L = 2 * (1600 * ((v:ℝ) + 1)) * (L / (800 * (v + 1))) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h3 : ((⌊4 * L⌋₊ : ℕ) : ℝ) ≤ ((2 * (1600 * (v + 1)) * W : ℕ) : ℝ) := by
      push_cast; exact h1.trans h2
    have h4 : ⌊4 * L⌋₊ ≤ 2 * (1600 * (v + 1)) * W := by exact_mod_cast h3
    have h5 : ((⌊4 * L⌋₊ : ℕ) : ℤ) ≤ ((2 * (1600 * (v + 1)) * W : ℕ) : ℤ) := by exact_mod_cast h4
    refine h5.trans (le_of_eq ?_)
    push_cast; ring
  have hw2 : (2 * ((2 * (v + 1) : ℕ) : ℤ)) * (W : ℤ) < (tS : ℤ) := by
    have h1 : 2 * (2 * ((v:ℝ) + 1)) * W < L / 100 := by
      have e : 2 * ((v:ℝ) + 1) * (L / (800 * (v + 1))) = L / 400 := by field_simp; ring
      have : 2 * ((v:ℝ) + 1) * W ≤ 2 * (v + 1) * (L / (800 * (v + 1)) + 1) := by gcongr
      rw [mul_add (2 * ((v:ℝ) + 1)) (L / (800 * ((v:ℝ) + 1))) 1, e] at this
      have h9 : 2 * (2 * ((v:ℝ) + 1)) * W = 2 * (2 * ((v:ℝ) + 1) * W) := by ring
      rw [h9]; linarith
    have h2 : ((2 * (2 * (v + 1)) * W : ℕ) : ℝ) < ((tS : ℕ) : ℝ) := by push_cast; linarith
    have h3 : 2 * (2 * (v + 1)) * W < tS := by exact_mod_cast h2
    exact_mod_cast h3
  have hG1 : 1 ≤ G := by simp only [G]; omega
  have hWn : W ≤ n := by
    have h1 : L / (800 * ((v:ℝ) + 1)) ≤ L := div_le_self hL0 (by linarith)
    have : (W : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hd0 : 0 < (a - 2) / (2 * a) := div_pos (by linarith) (by linarith)
  have hd1 : (a - 2) / (2 * a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have main := thresholdCS_main (κ := Fin m) (n := n) (p := p) (q := q) hp0 hp1 hq0 hq1
    (s := 1602 * (v + 1)) (θ := K) (hmax := 4 * K) (ℓ := tS) (u := ⌊4 * L⌋₊)
    (r₀ := 2 * (v + 1)) (t := 3 * (F * G)) (v := v) (F := F) (w := (W : ℤ)) off hoff π 𝒜
    (fun A hA => (mem_filter.mp hA).2) hw1 hw2 (by exact_mod_cast hWpos) htS0
  have s1 := tail_lo (δ := Fin n) (l := 1 / 100) hp0 hp1 (by norm_num) (by norm_num) tS
  have s2 := tail_hi (δ := Fin n) (l := 4) hp0 hp1 (by norm_num) ⌊4 * L⌋₊
  have s3 := tail_lo (δ := Fin n) (p := p * (1 / 2)) (l := (a - 2) / (2 * a)) (by positivity)
    (by linarith) hd0 hd1 (1602 * (v + 1))
  have s4 := tail_lo (δ := Fin n) (l := 1 / 2) hq0 hq1 (by norm_num) (by norm_num) K
  have s5 := tail_hi (δ := Fin n) (l := 2) hq0 hq1 (by norm_num) (4 * K)
  simp only [Fintype.card_fin] at main s1 s2 s3 s4 s5
  have eL : p * (n : ℝ) = L := rfl
  have eL' : p * (1 / 2) * (n : ℝ) = L * (1 / 2) := by rw [← eL]; ring
  rw [eL] at s1 s2; rw [eL'] at s3; rw [hqn] at s4 s5
  have hA0 : (0 : ℝ) ≤ (𝒜.card : ℝ) := Nat.cast_nonneg _
  have hA : (𝒜.card : ℝ) ≤ (v + 1) * Real.exp (v * x) := by
    have h1 : (𝒜.card : ℝ) ≤ (((v + 1) * m ^ v : ℕ) : ℝ) := by
      exact_mod_cast card_active m v hm1
    refine h1.trans (le_of_eq ?_)
    push_cast; rw [hm, ← Real.exp_nat_mul]
  have t1 := est_T2 hx0 hL2x
  have t2 := est_hi hx0 hL1
  have t3 := est_plus (1602 * (v + 1)) ha hx0 hLa
  rw [← dS_def] at s3 t3
  have hK5 : 5 * x ≤ K := by
    refine le_trans ?_ hK
    have : 0 ≤ (v : ℝ) * x := by positivity
    linarith
  have t4 := est_in K hK5 hx0
  have t5 := est_load F G hx0 hn' hnhi hmn hG1
  have t6 := est_share (H := v * (1602 * (v + 1))) v (v * (1602 * (v + 1))) hx hL0 hL2 hp0 hnlo
    rfl (by
      push_cast
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) hA0 hA
  have t7 := est_false (N := (n : ℝ)) (q := q) v K F G hx0 hK0 hK hA0 hA hn'
    (hnhi.trans (Real.exp_le_exp.mpr (by linarith))) rfl (by
      have e : (24 * v * F * G * K * 7.4 : ℝ) * n = 24 * v * (F * n) * G * K * 7.4 := by ring
      have e2 : (24 * v * F * G * K * 7.4 : ℝ) * n ≤ n * n := by
        rw [e]; refine le_trans ?_ hD
        have : (G : ℝ) ≤ 1603 * (v + 1) := by simp only [G]; push_cast; linarith
        gcongr
      exact le_of_mul_le_mul_right e2 hn')
  have hex : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have m1 := mul_le_mul_of_nonneg_left s1 hex.le
  have m2 := mul_le_mul_of_nonneg_left s2 hex.le
  have m3 := mul_le_mul_of_nonneg_left s3 hex.le
  have m4 := mul_le_mul_of_nonneg_left (add_le_add s4 s5) hex.le
  rw [hm] at main
  have err := main.trans (show _ ≤ errS a v x by
    unfold errS
    push_cast at t1 t2 t3 t4 t5 t6 t7 m1 m2 m3 m4 ⊢
    have hG' : (G : ℝ) = 1602 * (v + 1) := by simp only [G]; push_cast; ring
    rw [hG'] at t5
    rw [mul_add] at m4 ⊢
    linarith)
  have hsumeq : (∑ c : Fin m → Fin n → Bool, ∑ g : Fin m → Fin n → Bool,
        ∑ h : Fin m → Fin n → Bool, Wt p c * Wt (1 / 2) g * Wt q h *
        (if ∃ A ∈ 𝒜, ¬ CorrectS (1602 * (v + 1)) K (W : ℤ) off π c g h A then (1 : ℝ) else 0))
      = Pr3 p q (fun c g h => ∃ A ∈ 𝒜, ¬ CorrectS (1602 * (v + 1)) K (W : ℤ) off π c g h A) := by
    unfold Pr3 Pr2 Pr
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun g _ => ?_
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun h _ => ?_
    ring
  rw [hsumeq] at err
  have hgood : Pr3 p q (fun c g h => ¬ ∃ A ∈ 𝒜,
        ¬ CorrectS (1602 * (v + 1)) K (W : ℤ) off π c g h A)
      ≤ Pr3 p q (fun c g h : Fin m → Fin n → Bool => ∃ N ∈ nets 2 (n + n)
          (3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n)),
            ReadsAllS π v c g h N) := by
    refine Pr3_mono hp0 hp1 hq0 hq1 fun c g h H => ?_
    push_neg at H
    refine ⟨netC (Wm (Uc (1602 * (v + 1)) off π (meet c g)) fun k => supp (h k)) K (W : ℤ),
      netC_mem_nets _ _ K W n (by omega) (by omega) (by simpa using hWn), ?_⟩
    intro A hA' j
    have h1 := H A (mem_filter.mpr ⟨mem_univ _, hA'⟩) j
    have h2 : (fun i => (netC (Wm (Uc (1602 * (v + 1)) off π (meet c g)) fun k => supp (h k))
        K (W : ℤ)).eval (inpD h A) (Fin.castAdd n i))
        = yout (Uc (1602 * (v + 1)) off π (meet c g)) (fun k => supp (h k)) K W A :=
      funext fun i => by
        rw [← inp_embed (Uc (1602 * (v + 1)) off π (meet c g)) h A]
        exact netC_yout _ _ K W (by positivity) A i
    rw [h2]; exact h1
  rw [Pr3_compl] at hgood
  linarith

/-- **Theorem C for ±1 codes, as a limit.** -/
theorem thresholdCS_limit (v : ℕ) : ∃ C : ℝ, ∀ a > 2, ∀ η > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∃ (n B : ℕ) (q : ℝ), 0 < n ∧ (n : ℝ) ≤ C * √(m * Real.log m) ∧
      (B : ℝ) ≤ C * (m * Real.log m) ∧ 0 ≤ q ∧ q ≤ 1 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → a * Real.log m ≤ p * n → p * n ≤ Real.log m ^ 2 →
        ∀ π : Equiv.Perm (Fin m),
        1 - η ≤ Pr3 p q (fun c g h : Fin m → Fin n → Bool =>
              ∃ N ∈ nets 2 (n + n) B, ReadsAllS π v c g h N) := by
  obtain ⟨C, hC⟩ := exists_params v
  refine ⟨C, fun a ha η hη => ?_⟩
  obtain ⟨X1, hX1⟩ := errS_small a ha v hη
  obtain ⟨m₀, H⟩ := hC X1
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨n, K, e, g1, g0, hn, hnlo, hnhi, hK, hKn, hw, hD, b1, b2, b3⟩ := H m hm
  refine ⟨n, _, 2 * K / n, hn, b1, b2, by positivity, b3, fun p hp0 hp1 hLa hL2 π => ?_⟩
  have := limitS_dense v m n K (Real.log m) p a ha e g0 hn hnlo hnhi hK hKn hw hD hp0 hp1 hLa hL2 π
  linarith [hX1 _ g1]

end SuperGap
