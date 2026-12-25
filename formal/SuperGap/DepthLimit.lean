import SuperGap.DepthBits
/-! # One layer per step: limit statements -/
open Finset
namespace SuperGap.Depth

/-- `√x`-type growth beats `log`: if `6 C² ≤ m^(1/4)` then `C² log₂ m ≤ m^(1/2)`. -/
lemma sq_log_le {C : ℝ} {m : ℕ} (hm : 1 ≤ m) (h : 6 * C ^ 2 ≤ (m : ℝ) ^ (1 / 4 : ℝ)) :
    C ^ 2 * Real.logb 2 m ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < m := by linarith
  have h1 := Real.log_le_rpow_div h0.le (ε := 1 / 4) (by norm_num)
  have h2 := Real.log_two_gt_d9
  have h3 : Real.logb 2 m ≤ 6 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have : 0 < (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have h1' : Real.log m ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by linarith
    nlinarith
  calc C ^ 2 * Real.logb 2 m ≤ C ^ 2 * (6 * (m : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = 6 * C ^ 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by ring
    _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add h0]; norm_num

/-- **Verdict for one layer.** For all constants `C`, `B` and all large `m`: no format on `n ≤ C √(m log₂ m)`
neurons lets every permutation of `m` features be computed by one ReLU layer with at most `B n²` bits. -/
theorem one_layer_fails (C B : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) →
    ∀ φ : Fin m → Fin n → ℤ, Function.Injective φ →
      ∃ π : Equiv.Perm (Fin m), ∀ N : Net 1 n, N.size ≤ B * n ^ 2 → ∃ j, N.eval (φ j) ≠ φ (π j) := by
  set b : ℕ := B + 1
  -- how large `log₂ (m/n)` must be
  set Λ : ℝ := max (4 * Real.exp 1 * b) ((512 * b * (C : ℝ) ^ 2) ^ 2 + 4)
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge ((2 : ℝ) ^ (4 * Λ))
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge ((max 16 (6 * (C : ℝ) ^ 2)) ^ (4 : ℕ))
  refine ⟨max 2 (max m₁ m₂), fun m hm n hn φ hφ => ?_⟩
  by_contra hcon
  push Not at hcon
  have H : OneLayerBits φ b := fun π => by
    obtain ⟨N, h1, h2⟩ := hcon π
    exact ⟨N, h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ B)), h2⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have h0 : (0 : ℝ) < m := by linarith
  have g1 : (2 : ℝ) ^ (4 * Λ) ≤ m := hm₁.trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have g2 : (max 16 (6 * (C : ℝ) ^ 2)) ^ (4 : ℕ) ≤ (m : ℝ) :=
    hm₂.trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have g3 : max 16 (6 * (C : ℝ) ^ 2) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have : 0 ≤ max 16 (6 * (C : ℝ) ^ 2) := le_trans (by norm_num) (le_max_left _ _)
    have e : ∀ M : ℝ, 0 ≤ M → M = (M ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := fun M hM => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
    rw [e _ this]; gcongr
  have g4 : (16 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := (le_max_left _ _).trans g3
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      have := hφ (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) (funext fun i => i.elim0)
      simp at this
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlog : 1 ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) h0]; simpa using hmR
  have hnsq : (n : ℝ) ^ 2 ≤ C ^ 2 * (m * Real.logb 2 m) := by
    calc (n : ℝ) ^ 2 ≤ (C * √(m * Real.logb 2 m)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hn34 : (n : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (n : ℝ) ^ 2 ≤ C ^ 2 * (m * Real.logb 2 m) := hnsq
      _ = m * (C ^ 2 * Real.logb 2 m) := by ring
      _ ≤ m * (m : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr; exact sq_log_le (by omega) ((le_max_right _ _).trans g3)
      _ = ((m : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
          nth_rewrite 1 [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add h0]; norm_num
  have hratio : (m : ℝ) ^ (1 / 4 : ℝ) ≤ m / n := by
    rw [le_div_iff₀ hn']
    calc _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by gcongr
      _ = m := by rw [← Real.rpow_add h0]; norm_num
  have h16 : 16 * n ≤ m := by
    have := g4.trans hratio
    rw [le_div_iff₀ hn'] at this; exact_mod_cast this
  set lam := Real.logb 2 (m / n)
  have hl1 : Real.logb 2 m ≤ 4 * lam := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hratio
    rw [Real.logb_rpow_eq_mul_logb_of_pos h0] at this; linarith
  have hl2 : Λ ≤ lam := by
    have : 4 * Λ ≤ Real.logb 2 m := by rw [Real.le_logb_iff_rpow_le (by norm_num) h0]; exact g1
    linarith
  have hb : (1 : ℝ) ≤ b := by simp [b]
  have key := one_layer_bits (B := b) (by omega) hφ hn0 h16 ((le_max_left _ _).trans hl2) H
  have hl4 : 4 ≤ lam := by
    have := (le_max_right _ _).trans hl2; nlinarith [sq_nonneg (512 * b * (C : ℝ) ^ 2)]
  -- `log (m/(2n)) ≥ λ/2`
  have q1 : lam / 2 ≤ Real.log (m / (2 * n)) := by
    have e : Real.log (m / (2 * n)) = (lam - 1) * Real.log 2 := by
      have : (m : ℝ) / (2 * n) = m / n / 2 := by field_simp
      rw [this, Real.log_div (by positivity) (by norm_num)]
      simp only [lam, Real.logb]; field_simp
    rw [e]; nlinarith [Real.log_two_gt_d9]
  -- `log (λ/(4b)) ≤ 2 √λ`
  have q2 : Real.log (lam / (4 * b)) ≤ 2 * √lam := by
    have hl0 : 0 < lam := by linarith
    have a1 : Real.log (lam / (4 * b)) ≤ Real.log lam := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have a2 : Real.log lam = 2 * Real.log √lam := by rw [Real.log_sqrt hl0.le]; ring
    have a3 := Real.log_le_self (Real.sqrt_nonneg lam)
    linarith
  have hl0 : 0 < lam := by linarith
  have q3 : 3 * (m * lam * (lam / 2)) < 32 * (b * (C ^ 2 * (m * (4 * lam))) * (2 * √lam)) := by
    calc 3 * (m * lam * (lam / 2)) ≤ 3 * (m * lam * Real.log (m / (2 * n))) := by gcongr
      _ < _ := key
      _ ≤ 32 * (b * n ^ 2 * (2 * √lam)) := by gcongr
      _ ≤ _ := by
          have : (n : ℝ) ^ 2 ≤ C ^ 2 * (m * (4 * lam)) := hnsq.trans (by gcongr)
          gcongr
  have q4 : lam < 512 * b * C ^ 2 * √lam := by
    have : m * lam * (3 / 2 * lam) < m * lam * (256 * b * C ^ 2 * √lam) := by nlinarith
    have := lt_of_mul_lt_mul_left this (by positivity)
    have h' : 0 ≤ (b : ℝ) * C ^ 2 * √lam := by positivity
    linarith
  have q5 : √lam < 512 * b * C ^ 2 := by
    have hs : 0 < √lam := Real.sqrt_pos.mpr hl0
    have : √lam * √lam < 512 * b * C ^ 2 * √lam := by rwa [Real.mul_self_sqrt hl0.le]
    exact lt_of_mul_lt_mul_right this hs.le
  have q6 : lam < (512 * b * (C : ℝ) ^ 2) ^ 2 := by
    calc lam = √lam ^ 2 := (Real.sq_sqrt hl0.le).symm
      _ < _ := by gcongr
  have := (le_max_right _ _).trans hl2
  linarith

/-- With unlimited precision and any monotone activations, one layer per step still needs `½ √(m ln m)` units. -/
theorem one_layer_width_limit : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (n : ℕ) (φ : Fin m → Fin n → ℝ) (σ : Fin n → ℝ → ℝ),
    (∀ i, Monotone (σ i)) → Function.Injective φ → OneLayer φ σ → √(m * Real.log m) / 2 < n := by
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge ((16 : ℝ) ^ (10 : ℕ))
  refine ⟨max 2 m₁, fun m hm n φ σ hσ hφ H => ?_⟩
  by_contra hcon
  push Not at hcon
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have g1 : (16 : ℝ) ^ (10 : ℕ) ≤ m := hm₁.trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have h0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have g2 : (16 : ℝ) ≤ (m : ℝ) ^ (1 / 10 : ℝ) := by
    calc (16 : ℝ) = ((16 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      have := hφ (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) (funext fun i => i.elim0)
      simp at this
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hnsq : (n : ℝ) ^ 2 ≤ m * Real.log m / 4 := by
    calc (n : ℝ) ^ 2 ≤ (√(m * Real.log m) / 2) ^ 2 := by gcongr
      _ = _ := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have h1 := Real.log_le_rpow_div h0.le (ε := 1 / 10) (by norm_num)
  have h2 : Real.log m / 4 ≤ (m : ℝ) ^ (1 / 5 : ℝ) := by
    calc Real.log m / 4 ≤ 16 * (m : ℝ) ^ (1 / 10 : ℝ) := by
          have : 0 < (m : ℝ) ^ (1 / 10 : ℝ) := by positivity
          linarith
      _ ≤ (m : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add h0]; norm_num
  have h3 : (n : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (n : ℝ) ^ 2 ≤ m * Real.log m / 4 := hnsq
      _ = m * (Real.log m / 4) := by ring
      _ ≤ m * (m : ℝ) ^ (1 / 5 : ℝ) := by gcongr
      _ = ((m : ℝ) ^ (3 / 5 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
          nth_rewrite 1 [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add h0]; norm_num
  have h4 : (m : ℝ) ^ (2 / 5 : ℝ) ≤ m / n := by
    rw [le_div_iff₀ hn']
    calc _ ≤ (m : ℝ) ^ (2 / 5 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ) := by gcongr
      _ = m := by rw [← Real.rpow_add h0]; norm_num
  have h5 : (16 : ℝ) ≤ m / n := by
    refine g2.trans (le_trans ?_ h4)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [g1, (by norm_num : (1:ℝ) ≤ 16 ^ (10:ℕ))]) (by norm_num)
  have h16 : 16 * n ≤ m := by rw [le_div_iff₀ hn'] at h5; exact_mod_cast h5
  have key := one_layer_width hσ hφ hn0 h16 H
  have h6 : Real.log m / 4 ≤ Real.log (m / (2 * n)) := by
    have e : Real.log (m / (2 * n)) = Real.log (m / n) - Real.log 2 := by
      rw [← Real.log_div (by positivity) (by norm_num)]; congr 1; field_simp
    have a1 := Real.log_le_log (by positivity) h4
    rw [Real.log_rpow h0] at a1
    have a2 := Real.log_le_log (by norm_num) g1
    rw [Real.log_pow] at a2
    have a3 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [a3] at a2; push_cast at a2
    have a4 := Real.log_two_gt_d9
    rw [e]; linarith
  have h7 : (m : ℝ) * (Real.log m / 4) ≤ m * Real.log (m / (2 * n)) := by gcongr
  linarith
end SuperGap.Depth
