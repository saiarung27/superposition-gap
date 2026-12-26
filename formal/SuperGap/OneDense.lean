import SuperGap.OneClean
/-!
# A rotated format: larger errors are removed

The state is multiplied by a matrix with entries `±1` and orthogonal rows. An error in the new numbers is then spread evenly over the old ones. One layer
now removes errors up to about `m^(-1/4)`, which matches the limit of Theorem N up to logarithms.
-/
open Finset
noncomputable section
namespace SuperGap.One

/-- A row of signs. -/
def chi {k : ℕ} (a b : Fin k → Bool) : ℝ := ∏ i, if a i && b i then -1 else 1

lemma chi_sq {k : ℕ} (a b : Fin k → Bool) : chi a b = 1 ∨ chi a b = -1 := by
  unfold chi
  refine Finset.prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1) ?_ (.inl rfl) fun i _ => by split_ifs <;> simp
  rintro x y (rfl | rfl) (rfl | rfl) <;> simp

lemma chi_abs {k : ℕ} (a b : Fin k → Bool) : |chi a b| = 1 := by rcases chi_sq a b with h | h <;> rw [h] <;> simp

/-- Different rows are orthogonal. -/
lemma chi_orth {k : ℕ} (a a' : Fin k → Bool) : ∑ b, chi a b * chi a' b = if a = a' then (2 : ℝ) ^ k else 0 := by
  have h1 : ∀ b, chi a b * chi a' b = ∏ i, (if a i && b i then (-1 : ℝ) else 1) * (if a' i && b i then -1 else 1) := fun b => by
    unfold chi; rw [prod_mul_distrib]
  simp only [h1]
  have h2 := Fintype.prod_sum (fun (i : Fin k) (x : Bool) => (if a i && x then (-1 : ℝ) else 1) * (if a' i && x then -1 else 1))
  rw [← h2]
  split_ifs with h
  · subst h
    rw [prod_congr rfl fun i _ => show ∑ x : Bool, (if a i && x then (-1 : ℝ) else 1) * (if a i && x then -1 else 1) = 2 by cases a i <;> norm_num]
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    cases h3 : a i <;> cases h4 : a' i <;> simp_all

section Rotate
variable {I J U : Type*} [Fintype I] [Fintype J] [Fintype U] [DecidableEq I]

/-- New numbers from old ones. -/
def enc (V : I → J → ℝ) (κ : ℝ) (x : I → ℝ) (b : J) : ℝ := κ⁻¹ * ∑ a, V a b * x a
/-- Old numbers from new ones. -/
def dec (V : I → J → ℝ) (κ N : ℝ) (y : J → ℝ) (a : I) : ℝ := κ / N * ∑ b, V a b * y b

variable {V : I → J → ℝ} {κ N : ℝ}

/-- Scalar products are kept, up to a factor. -/
lemma enc_inner (hV : ∀ a a', ∑ b, V a b * V a' b = if a = a' then N else 0) (x y : I → ℝ) :
    ∑ b, enc V κ x b * enc V κ y b = κ⁻¹ ^ 2 * N * ∑ a, x a * y a := by
  have h1 : ∀ b, enc V κ x b * enc V κ y b = κ⁻¹ ^ 2 * ∑ a, ∑ a', x a * y a' * (V a b * V a' b) := by
    intro b
    unfold enc
    rw [mul_mul_mul_comm, sum_mul_sum, pow_two]; congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by ring
  simp only [h1, ← mul_sum]
  rw [mul_assoc]; congr 1
  rw [sum_comm]
  have h2 : ∀ a, ∑ b, ∑ a', x a * y a' * (V a b * V a' b) = N * (x a * y a) := by
    intro a
    rw [sum_comm]
    simp only [← mul_sum, hV, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]; ring
  simp only [h2, ← mul_sum]

lemma dec_enc (hV : ∀ a a', ∑ b, V a b * V a' b = if a = a' then N else 0) (hκ : κ ≠ 0) (hN : N ≠ 0) (x : I → ℝ) : dec V κ N (enc V κ x) = x := by
  funext a
  unfold dec enc
  have h1 : ∑ b, V a b * (κ⁻¹ * ∑ a', V a' b * x a') = κ⁻¹ * ∑ a', x a' * ∑ b, V a b * V a' b := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun a' _ => sum_congr rfl fun b _ => by ring
  rw [h1]; simp only [hV, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]; field_simp

lemma dec_add (y e : J → ℝ) : dec V κ N (fun b => y b + e b) = fun a => dec V κ N y a + dec V κ N e a := by
  funext a; simp only [dec, mul_add, sum_add_distrib]

/-- A layer in the new numbers. -/
lemma layer_rot (R : I → U → ℝ) (W : U → I → ℝ) (c : U → ℝ) (y : J → ℝ) :
    layerOut (fun b u => κ⁻¹ * ∑ a, V a b * R a u) (fun u b => κ / N * ∑ a, V a b * W u a) c y = enc V κ (layerOut R W c (dec V κ N y)) := by
  funext b
  have h1 : ∀ u, ∑ q, (κ / N * ∑ a, V a q * W u a) * y q = ∑ a, W u a * dec V κ N y a := by
    intro u
    simp only [dec, mul_sum, sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun q _ => by ring
  have h2 : ∀ u, relu (∑ q, (κ / N * ∑ a, V a q * W u a) * y q + c u) = relu (∑ a, W u a * dec V κ N y a + c u) := fun u => by rw [h1]
  unfold enc layerOut
  rw [sum_congr rfl fun u _ => by rw [h2 u]]
  generalize (fun u => relu (∑ a, W u a * dec V κ N y a + c u)) = g
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun u _ => by ring

lemma traj_rot (hV : ∀ a a', ∑ b, V a b * V a' b = if a = a' then N else 0) (hκ : κ ≠ 0) (hN : N ≠ 0) (R : I → U → ℝ) (W : ℕ → U → I → ℝ) (c : ℕ → U → ℝ)
    (e : ℕ → J → ℝ) (x : I → ℝ) (t : ℕ) :
    traj (fun b u => κ⁻¹ * ∑ a, V a b * R a u) (fun t u b => κ / N * ∑ a, V a b * W t u a) c e (enc V κ x) t =
      enc V κ (traj R W c (fun t => dec V κ N (e t)) x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [traj, traj, ih, layer_rot, dec_add, dec_enc hV hκ hN]

/-- An error of size `ε` in the new numbers changes a scalar product with `w` by at most `κ ε ‖w‖`. -/
lemma dec_err (hV : ∀ a a', ∑ b, V a b * V a' b = if a = a' then N else 0) (hκ : 0 < κ) (hN : 0 < N) (hJ : (Fintype.card J : ℝ) = N) (w : I → ℝ) {e : J → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (he : ∀ b, |e b| ≤ ε) : |∑ a, w a * dec V κ N e a| ≤ κ * ε * √(∑ a, w a ^ 2) := by
  set f : J → ℝ := fun b => ∑ a, V a b * w a with hf
  have h1 : ∑ a, w a * dec V κ N e a = κ / N * ∑ b, f b * e b := by
    simp only [dec, hf, mul_sum, sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
  have h2 : ∑ b, f b ^ 2 = N * ∑ a, w a ^ 2 := by
    have := enc_inner (κ := 1) hV w w
    simp only [enc, inv_one, one_mul, one_pow] at this
    simp only [pow_two]; exact this
  have h3 : ∑ b, |f b| ≤ N * √(∑ a, w a ^ 2) := by
    have h4 : (∑ b, |f b|) ^ 2 ≤ N * ∑ b, f b ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := fun b => |f b|)
      simpa [sq_abs, hJ] using this
    rw [h2] at h4
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    linarith
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < κ / N)]
  have h5 : |∑ b, f b * e b| ≤ ε * (N * √(∑ a, w a ^ 2)) := by
    calc _ ≤ ∑ b, |f b * e b| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, ε * |f b| := sum_le_sum fun b _ => by rw [abs_mul, mul_comm]; gcongr; exact he b
      _ = ε * ∑ b, |f b| := by rw [mul_sum]
      _ ≤ _ := by gcongr
  calc _ ≤ κ / N * (ε * (N * √(∑ a, w a ^ 2))) := by gcongr
    _ = _ := by field_simp

end Rotate

/-- Errors of size `ε` in the rotated numbers are harmless. -/
lemma harmless_dec {C P t : ℕ} {J : Type*} [Fintype J] {V : Fin C × Fin P → J → ℝ} {N : ℝ} (hV : ∀ a a', ∑ b, V a b * V a' b = if a = a' then N else 0)
    (hC : 0 < C) (hN : 0 < N) (hJ : (Fintype.card J : ℝ) = N) {ε β : ℝ} (hε : 0 ≤ ε) (hβ : ε * √(8 * t * C) ≤ β) {e : J → ℝ} (he : ∀ b, |e b| ≤ ε) :
    Harmless t β (dec V C N e) := by
  intro w h1 h2
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  refine (dec_err hV hCr hN hJ w hε he).trans (le_trans ?_ hβ)
  have h3 : ∑ a, w a ^ 2 ≤ 8 * t / C := by
    calc ∑ a, w a ^ 2 ≤ ∑ a, 2 / (C : ℝ) * |w a| := sum_le_sum fun a _ => by rw [← sq_abs, pow_two]; gcongr; exact h1 a
      _ = 2 / C * ∑ a, |w a| := by rw [mul_sum]
      _ ≤ 2 / C * (4 * t) := by gcongr
      _ = _ := by ring
  calc (C : ℝ) * ε * √(∑ a, w a ^ 2) ≤ C * ε * √(8 * t / C) := by gcongr
    _ = ε * (√(C ^ 2) * √(8 * t / C)) := by rw [Real.sqrt_sq hCr.le]; ring
    _ = ε * √(8 * t * C) := by rw [← Real.sqrt_mul (by positivity)]; congr 2; field_simp

/-- The constant of the rotated format. -/
def cd (v F : ℕ) : ℕ := 2 * cc v F + 288 * (TT v F * DD v F)

/-- **One layer per step removes errors of size about `m^(-1/4)`.** As `one_layer_per_step`, with a format whose vectors have entries of size at most one. The errors before
every step may be as large as `1 / (c √((√m + 1)(log₂ m + 3)))`. -/
theorem one_layer_rotated (v F : ℕ) (hv : 0 < v) (hF : 0 < F) : ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∃ (C P k : ℕ) (φ : Fin m → (Fin k → Bool) → ℝ)
    (R₁ : (Fin k → Bool) → UP C P v → ℝ) (R₂ : (Fin k → Bool) → UG C P → ℝ),
    C * P ≤ 2 ^ k ∧ 2 ^ k ≤ c * (Nat.sqrt m + 1) * (Nat.log 2 m + 3) ∧
    Function.Injective φ ∧ (∀ j p, |φ j p| ≤ 1) ∧ (∀ p u, |R₁ p u| ≤ 2) ∧ (∀ p u, |R₂ p u| ≤ 2) ∧
    (∀ π : ℕ → Equiv.Perm (Fin m), ∃ (W : ℕ → UP C P v → (Fin k → Bool) → ℝ) (b : ℕ → UP C P v → ℝ),
      (∀ t u p, |W t u p| ≤ 6) ∧ (∀ t u, |b t u| ≤ v) ∧
      ∀ A : Finset (Fin m), A.card ≤ v → ∀ e : ℕ → (Fin k → Bool) → ℝ, (∀ t p, |e t p| ≤ 1 / (c * √((Nat.sqrt m + 1) * (Nat.log 2 m + 3)))) →
        ∀ t, traj R₁ W b e (fun p => ∑ j ∈ A, φ j p) t = fun p => ∑ j ∈ moved π A t, φ j p) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ L : ℕ → GLayer m, (∀ t, (L t).Fan F) → ∃ (W : ℕ → UG C P → (Fin k → Bool) → ℝ) (b : ℕ → UG C P → ℝ),
      (∀ t u p, |W t u p| ≤ 6) ∧ (∀ t u, |b t u| ≤ 3) ∧
      ∀ A : Finset (Fin m), (∀ t, (runs L A t).card ≤ v) → ∀ e : ℕ → (Fin k → Bool) → ℝ,
        (∀ t p, |e t p| ≤ 1 / (c * √((Nat.sqrt m + 1) * (Nat.log 2 m + 3)))) →
        ∀ t, traj R₂ W b e (fun p => ∑ j ∈ A, φ j p) t = traj R₂ W b (fun _ _ => 0) (fun p => ∑ j ∈ A, φ j p) t ∧
          ∀ i, (i ∈ runs L A t → 3 * ρ ≤ ∑ p, φ i p * traj R₂ W b e (fun p => ∑ j ∈ A, φ j p) t p) ∧
            (i ∉ runs L A t → ∑ p, φ i p * traj R₂ W b e (fun p => ∑ j ∈ A, φ j p) t p ≤ ρ) := by
  have hvF : 0 < v * F := Nat.mul_pos hv hF
  have hD1 := DD_ge (v := v) hF
  have hT0 : 0 < TT v F := by unfold TT; omega
  refine ⟨cd v F, by unfold cd cc; omega, fun m hm => ?_⟩
  obtain ⟨K, hE, hdeg⟩ := setup (DD v F) (v * F + 2) m (by omega) (by omega) hm
  have hr1 : 1 ≤ Nat.sqrt m + 1 := by omega
  have hdeg' : ∀ p, deg K univ p ≤ TT v F * (Nat.sqrt m + 1) := fun p => (hdeg p).le
  have hs1 : 2 * (TT v F * (Nat.sqrt m + 1)) + 1 ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by unfold TT; nlinarith
  have hs2 : v * F ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by nlinarith
  have hs3 : 2 ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by nlinarith
  have hCc : ∀ x y : ℕ, x = DD v F * (Nat.log 2 m + 3) → y = 6 * DD v F * ((2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1)) →
      0 < x ∧ 0 < y ∧ x * y ≤ cc v F * (Nat.sqrt m + 1) * (Nat.log 2 m + 3) := by
    rintro x y rfl rfl
    refine ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_pos (by omega) (by nlinarith), ?_⟩
    calc _ = DD v F * (6 * DD v F * (2 * TT v F + (v * F + 2))) * (Nat.sqrt m + 1) * (Nat.log 2 m + 3) := by unfold TT; ring
      _ ≤ _ := by gcongr; unfold cc; omega
  have hCl : (((DD v F * (Nat.log 2 m + 3) : ℕ)) : ℝ) = DD v F * ((Nat.log 2 m : ℝ) + 3) := by push_cast; ring
  obtain ⟨hC, hP, hCP⟩ := hCc _ _ rfl rfl
  revert K
  generalize DD v F * (Nat.log 2 m + 3) = C at hC hCP hCl ⊢
  generalize 6 * DD v F * ((2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1)) = P at hP hCP ⊢
  intro K hE hdeg hdeg'
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  -- the rotation
  set k := Nat.clog 2 (C * P) with hk
  have hk1 : C * P ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  have hk2 : 2 ^ k ≤ 2 * (C * P) := by
    rcases Nat.lt_or_ge 1 (C * P) with h | h
    · have := Nat.pow_pred_clog_lt_self (b := 2) h
      have h0 : 0 < k := Nat.clog_pos (by norm_num) h
      calc 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ _ := by rw [hk]; exact Nat.mul_le_mul_left _ this.le
    · have : C * P = 1 := le_antisymm h (Nat.mul_pos hC hP)
      rw [hk, this]; simp
  have hinj : ∃ ι : Fin C × Fin P → (Fin k → Bool), Function.Injective ι := by
    refine Function.Embedding.nonempty_of_card_le (α := Fin C × Fin P) (β := Fin k → Bool) ?_ |>.elim fun f => ⟨f, f.injective⟩
    simpa using hk1
  obtain ⟨ι, hι⟩ := hinj
  let V : Fin C × Fin P → (Fin k → Bool) → ℝ := fun a b => chi (ι a) b
  have hV : ∀ a a', ∑ b, V a b * V a' b = if a = a' then (2 : ℝ) ^ k else 0 := fun a a' => by
    change ∑ b, chi (ι a) b * chi (ι a') b = _
    rw [chi_orth]; simp only [hι.eq_iff]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have hJ : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by simp
  have hVa : ∀ a b, |V a b| = 1 := fun a b => chi_abs _ _
  -- the errors
  set ε : ℝ := 1 / (cd v F * √((Nat.sqrt m + 1) * (Nat.log 2 m + 3))) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεb : ε * √(8 * ((TT v F * (Nat.sqrt m + 1) : ℕ) : ℝ) * C) ≤ 1 / 36 := by
    have h1 : 8 * ((TT v F * (Nat.sqrt m + 1) : ℕ) : ℝ) * C = (8 * (TT v F * DD v F)) * (((Nat.sqrt m : ℝ) + 1) * (Nat.log 2 m + 3)) := by rw [hCl]; push_cast; ring
    have hTD : (1 : ℝ) ≤ 8 * (TT v F * DD v F) := by
      have : 1 ≤ TT v F * DD v F := Nat.mul_pos hT0 (by omega)
      have : (1 : ℝ) ≤ TT v F * DD v F := by exact_mod_cast this
      linarith
    have h2 : √(8 * (TT v F * DD v F : ℝ)) ≤ 8 * (TT v F * DD v F) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h3 : (288 * (TT v F * DD v F) : ℝ) ≤ cd v F := by unfold cd; push_cast; linarith [show (0 : ℝ) ≤ cc v F from Nat.cast_nonneg _]
    have h4 : 0 < √(((Nat.sqrt m : ℝ) + 1) * (Nat.log 2 m + 3)) := by positivity
    have h5 : (0 : ℝ) < cd v F := by linarith
    rw [h1, Real.sqrt_mul (by positivity), hε, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right (h2.trans (by linarith : (8 * (TT v F * DD v F) : ℝ) ≤ cd v F / 36)) h4.le]
  have hharm : ∀ e : (Fin k → Bool) → ℝ, (∀ p, |e p| ≤ ε) → Harmless (TT v F * (Nat.sqrt m + 1)) (1 / 36) (dec V C (2 ^ k) e) :=
    fun e he => harmless_dec hV hC hN hJ hε0 hεb he
  -- sizes
  have henc : ∀ x : Fin C × Fin P → ℝ, ∀ b, |enc V C x b| ≤ (C : ℝ)⁻¹ * ∑ a, |x a| := by
    intro x b
    unfold enc
    rw [abs_mul, abs_of_pos (inv_pos.mpr hCr)]; gcongr
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
    rw [abs_mul, hVa, one_mul]
  have hsumφ : ∀ A : Finset (Fin m), (fun p => ∑ j ∈ A, enc V C (vec K j) p) = enc V C (st K A) := by
    intro A; funext p
    simp only [enc, st, mul_sum]
    rw [sum_comm]
  have hone : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCinv : (C : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hone
  have hRsize : ∀ {U : Type} (R : Fin C × Fin P → U → ℝ) (f : U → Fin C × Fin P), (∀ p u, |R p u| ≤ 2) → (∀ p u, p ≠ f u → R p u = 0) →
      ∀ (b : Fin k → Bool) u, |(C : ℝ)⁻¹ * ∑ a, V a b * R a u| ≤ 2 := by
    intro U R f h1 h2 b u
    rw [sum_eq_single (f u) (fun a _ ha => by rw [h2 a u ha, mul_zero]) (fun h => absurd (mem_univ _) h), abs_mul, abs_mul, hVa, one_mul,
      abs_of_pos (inv_pos.mpr hCr)]
    nlinarith [h1 (f u) u, abs_nonneg (R (f u) u), inv_pos.mpr hCr]
  have hWsize : ∀ w : Fin C × Fin P → ℝ, (∀ p, |w p| ≤ 6 / C) → ∀ b, |(C : ℝ) / 2 ^ k * ∑ a, V a b * w a| ≤ 6 := by
    intro w hw b
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < C / 2 ^ k)]
    have h1 : |∑ a, V a b * w a| ≤ (C * P : ℕ) * (6 / C) := by
      calc _ ≤ ∑ a, |V a b * w a| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin C × Fin P, 6 / (C : ℝ) := sum_le_sum fun a _ => by rw [abs_mul, hVa, one_mul]; exact hw a
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; simp
    have h2 : ((C * P : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hk1
    calc _ ≤ (C : ℝ) / 2 ^ k * ((C * P : ℕ) * (6 / C)) := by gcongr
      _ ≤ (C : ℝ) / 2 ^ k * (2 ^ k * (6 / C)) := by gcongr
      _ = 6 := by field_simp
  refine ⟨C, P, k, fun j => enc V C (vec K j), fun b u => (C : ℝ)⁻¹ * ∑ a, V a b * RP v a u, fun b u => (C : ℝ)⁻¹ * ∑ a, V a b * RG a u, hk1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 2 ^ k ≤ 2 * (cc v F * (Nat.sqrt m + 1) * (Nat.log 2 m + 3)) := hk2.trans (Nat.mul_le_mul_left _ hCP)
      _ = (2 * cc v F) * (Nat.sqrt m + 1) * (Nat.log 2 m + 3) := by ring
      _ ≤ _ := by gcongr; unfold cd; omega
  · intro i j hij
    have h1 : vec K i = vec K j := by
      have := congrArg (dec V C (2 ^ k)) hij
      rwa [dec_enc hV hCr.ne' hN.ne', dec_enc hV hCr.ne' hN.ne'] at this
    by_contra hne
    have h2 := overlap hE hs3 hne
    have h3 := val_self K i
    rw [h1] at h3
    rw [h3] at h2
    have h4 : (8 : ℝ) ≤ DD v F := by exact_mod_cast (by omega : 8 ≤ DD v F)
    nlinarith
  · intro j p
    refine (henc _ p).trans (le_of_eq ?_)
    have : ∑ a, |vec K j a| = C := by
      have h1 := sum_vec K (fun _ => 1) j
      simp only [one_mul, val, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
      rw [← h1]; exact sum_congr rfl fun a _ => abs_of_nonneg (by unfold vec; split_ifs <;> norm_num)
    rw [this]; exact inv_mul_cancel₀ hCr.ne'
  · exact hRsize (RP v) (fun u => u.1) (fun p u => by unfold RP sg; split_ifs <;> norm_num) fun p u h => by simp [RP, h]
  · exact hRsize RG (fun u => u.1) RG_abs fun p u h => by simp [RG, h]
  · intro π
    obtain ⟨W, b, h1, h2, h3⟩ := core_perm hv hF hC hE hs1 hdeg' (β := 1 / 36) (by norm_num) le_rfl π
    refine ⟨fun t u b' => (C : ℝ) / 2 ^ k * ∑ a, V a b' * W t u a, b, fun t u => hWsize _ fun p => (h1 t u p).trans (by gcongr; norm_num), h2, fun A hA e he t => ?_⟩
    rw [hsumφ, hsumφ, traj_rot hV hCr.ne' hN.ne', h3 A hA _ (fun i => hharm _ (he i))]
  · refine ⟨2 ^ k / (4 * C), by positivity, fun L hL => ?_⟩
    obtain ⟨W, b, h1, h2, h3⟩ := core_gate hv hF hC hE hs1 hs2 hdeg' (β := 1 / 36) le_rfl L hL
    refine ⟨fun t u b' => (C : ℝ) / 2 ^ k * ∑ a, V a b' * W t u a, b, fun t u => hWsize _ (h1 t u), h2, fun A hA e he t => ?_⟩
    have e1 := traj_ideal (h3 A hA) (fun i => hharm _ (he i)) t
    have e2 := traj_ideal (h3 A hA) (fun _ => hharm (fun _ => 0) (fun _ => by simpa using hε0)) t
    rw [hsumφ, traj_rot hV hCr.ne' hN.ne', traj_rot hV hCr.ne' hN.ne', e1, e2]
    refine ⟨rfl, fun i => ?_⟩
    rw [enc_inner hV]
    have hr := read hE hs3 hD1 hv (hA t) (ideal_err hv hF hE hs2 hL hA t) i
    have hg : (0 : ℝ) < (C : ℝ)⁻¹ ^ 2 * 2 ^ k := by positivity
    constructor
    · intro hi
      calc 3 * ((2 : ℝ) ^ k / (4 * C)) = (C : ℝ)⁻¹ ^ 2 * 2 ^ k * (3 / 4 * C) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hr.1 hi) hg.le
    · intro hi
      calc _ ≤ (C : ℝ)⁻¹ ^ 2 * 2 ^ k * (1 / 4 * C) := mul_le_mul_of_nonneg_left (hr.2 hi) hg.le
        _ = _ := by field_simp

end SuperGap.One
