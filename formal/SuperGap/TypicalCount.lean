import SuperGap.DepthBits
/-!
# Counting the sets that one unit can cut off

A set `X` of features is *cut* on the format `φ` if some linear form is larger on `X` than outside. A cut set is
determined by its size and by the vector `∑ j ∈ X, φ j` (Chow's theorem on threshold functions). So there are at most as many cut
sets as there are sums, and there are few sums when the entries are integers in a window of width `K`.
-/
open Finset
namespace SuperGap.Typ
variable {m n : ℕ}

/-- `X` can be cut off strictly by a linear form. -/
def Cut (φ : Fin m → Fin n → ℤ) (X : Finset (Fin m)) : Prop :=
  ∃ w : Fin n → ℝ, ∀ j ∈ X, ∀ k ∉ X, ∑ p, w p * φ k p < ∑ p, w p * φ j p

/-- **Chow.** A cut set is determined by its size and its sum. -/
lemma cut_inj {φ : Fin m → Fin n → ℤ} {X Y : Finset (Fin m)} (hX : Cut φ X) (hc : X.card = Y.card)
    (hs : ∀ p, ∑ j ∈ X, φ j p = ∑ j ∈ Y, φ j p) : X = Y := by
  classical
  obtain ⟨w, hw⟩ := hX
  by_contra hne
  set f : Fin m → ℝ := fun j => ∑ p, w p * φ j p with hf
  have e : ∀ Z : Finset (Fin m), ∑ j ∈ Z, f j = ∑ p, w p * ((∑ j ∈ Z, φ j p : ℤ) : ℝ) := by
    intro Z; simp only [hf]; rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum]; push_cast; rfl
  have h1 : ∑ j ∈ X, f j = ∑ j ∈ Y, f j := by rw [e, e]; simp only [hs]
  have h2 : ∑ j ∈ X \ Y, f j = ∑ j ∈ Y \ X, f j := by
    have a := sum_inter_add_sum_sdiff X Y f
    have b := sum_inter_add_sum_sdiff Y X f
    rw [inter_comm] at b; linarith
  have h3 : (X \ Y).card = (Y \ X).card := card_sdiff_comm hc
  have h4 : (X \ Y).Nonempty := by
    rw [← ne_empty_iff_nonempty]; intro h
    exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp h) hc.ge)
  have h5 : (Y \ X).Nonempty := by rw [← card_pos, ← h3]; exact card_pos.mpr h4
  obtain ⟨a, ha, hmin⟩ := exists_min_image (X \ Y) f h4
  have h6 : ((X \ Y).card : ℝ) * f a ≤ ∑ j ∈ X \ Y, f j := by
    rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
  have h7 : ∑ j ∈ Y \ X, f j < ((Y \ X).card : ℝ) * f a := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty h5 fun k hk => hw a (mem_sdiff.mp ha).1 k (mem_sdiff.mp hk).2
  rw [h3] at h6; linarith

lemma geom_box {y : ℝ} (hy : 0 < y) (K A : ℕ) :
    ∑ x ∈ (range (A + 1)).sigma (fun a => Icc (-((K * a : ℕ) : ℤ)) (K * a : ℕ)), (y / (1 + y)) ^ x.1 ≤
      (1 + y) * (1 + 2 * K * y) := by
  set t := y / (1 + y) with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  have t2 : 1 - t = 1 / (1 + y) := by rw [ht]; field_simp; ring
  rw [sum_sigma]
  have h : ∀ a ∈ range (A + 1), ∑ _b ∈ Icc (-((K * a : ℕ) : ℤ)) (K * a : ℕ), t ^ a = t ^ a + 2 * K * (a * t ^ a) := by
    intro a _
    rw [sum_const, Int.card_Icc, nsmul_eq_mul]
    have : (((K * a : ℕ) : ℤ) + 1 - -((K * a : ℕ) : ℤ)).toNat = 2 * (K * a) + 1 := by omega
    rw [this]; push_cast; ring
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum]
  have a1 : ∑ a ∈ range (A + 1), t ^ a ≤ 1 + y := by
    have := (summable_geometric_of_lt_one t0 t1).sum_le_tsum (range (A + 1)) (fun i _ => by positivity)
    rw [tsum_geometric_of_lt_one t0 t1, t2] at this
    simpa using this
  have a2 : ∑ a ∈ range (A + 1), (a : ℝ) * t ^ a ≤ y * (1 + y) := by
    have hn : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg t0]
    have hs := hasSum_coe_mul_geometric_of_norm_lt_one hn
    have := sum_le_hasSum (range (A + 1)) (fun i _ => by positivity) hs
    rw [t2] at this
    refine this.trans (le_of_eq ?_)
    rw [ht]; field_simp
  have hK : (0 : ℝ) ≤ 2 * K := by positivity
  nlinarith [mul_le_mul_of_nonneg_left a2 hK]

/-- Generating function bound for the number of sums. -/
lemma count_gen {α : Type*} [DecidableEq α] (𝒳 : Finset α) (N : α → Fin n → ℕ) (s : α → Fin n → ℤ) (K : ℕ)
    (hinj : ∀ X ∈ 𝒳, ∀ Y ∈ 𝒳, s X = s Y → X = Y) (hs : ∀ X ∈ 𝒳, ∀ i, |s X i| ≤ K * N X i) {M : ℝ}
    (hN : ∀ X ∈ 𝒳, ((∑ i, N X i : ℕ) : ℝ) ≤ M) {y : ℝ} (hy : 0 < y) :
    (𝒳.card : ℝ) * (y / (1 + y)) ^ M ≤ ((1 + y) * (1 + 2 * K * y)) ^ n := by
  classical
  set t := y / (1 + y) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  set A := ∑ X ∈ 𝒳, ∑ i, N X i
  set box := (range (A + 1)).sigma (fun a => Icc (-((K * a : ℕ) : ℤ)) (K * a : ℕ))
  let F : α → Fin n → (Σ _ : ℕ, ℤ) := fun X i => ⟨N X i, s X i⟩
  have hF : Set.InjOn F 𝒳 := by
    intro X hX Y hY h
    refine hinj X hX Y hY (funext fun i => ?_)
    have := congrFun h i
    simp only [F, Sigma.mk.injEq] at this
    exact eq_of_heq this.2
  have hsub : 𝒳.image F ⊆ Fintype.piFinset fun _ => box := by
    intro f hf
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hf
    rw [Fintype.mem_piFinset]; intro i
    simp only [box, F, mem_sigma, mem_range, mem_Icc]
    refine ⟨?_, ?_⟩
    · have h1 : N X i ≤ ∑ i, N X i := single_le_sum (f := N X) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have h2 : ∑ i, N X i ≤ A := single_le_sum (f := fun X => ∑ i, N X i) (fun _ _ => Nat.zero_le _) hX
      omega
    · have := abs_le.mp (hs X hX i); push_cast; exact this
  calc (𝒳.card : ℝ) * t ^ M = ∑ _X ∈ 𝒳, t ^ M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ X ∈ 𝒳, ∏ i, t ^ (F X i).1 := by
        refine sum_le_sum fun X hX => ?_
        rw [prod_pow_eq_pow_sum, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge t0 t1 (hN X hX)
    _ = ∑ f ∈ 𝒳.image F, ∏ i, t ^ (f i).1 := by
        rw [sum_image fun X hX Y hY h => hF hX hY h]
    _ ≤ ∑ f ∈ Fintype.piFinset fun _ : Fin n => box, ∏ i, t ^ (f i).1 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ _i : Fin n, ∑ x ∈ box, t ^ x.1 := (prod_univ_sum (fun _ => box) fun _ x => t ^ x.1).symm
    _ ≤ ∏ _i : Fin n, ((1 + y) * (1 + 2 * K * y)) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun _ _ => geom_box hy K A
    _ = _ := by simp

/-- The price of one unit: `log (number of sums) ≤ (log (2K+1) + 3) √(n M)`. -/
lemma count_le {α : Type*} [DecidableEq α] (hn : 0 < n) (𝒳 : Finset α) (N : α → Fin n → ℕ) (s : α → Fin n → ℤ) (K : ℕ)
    (hinj : ∀ X ∈ 𝒳, ∀ Y ∈ 𝒳, s X = s Y → X = Y) (hs : ∀ X ∈ 𝒳, ∀ i, |s X i| ≤ K * N X i) {M : ℝ} (hM : 0 < M)
    (hN : ∀ X ∈ 𝒳, ((∑ i, N X i : ℕ) : ℝ) ≤ M) :
    (𝒳.card : ℝ) ≤ Real.exp ((Real.log (2 * K + 1) + 3) * √(n * M)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : (0 : ℝ) ≤ K := by positivity
  set r := √(n * M) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r * r = n * M := Real.mul_self_sqrt (by positivity)
  set l := Real.log (2 * K + 1) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by linarith)
  -- the general consequence of `count_gen`
  have key : ∀ y : ℝ, 0 < y → n * (y + Real.log (1 + 2 * K * y)) + M * Real.log (1 + 1 / y) ≤ (l + 3) * r →
      (𝒳.card : ℝ) ≤ Real.exp ((l + 3) * r) := by
    intro y hy h
    have h1 := count_gen 𝒳 N s K hinj hs hN hy
    have h2 : (y / (1 + y)) ^ M = Real.exp (-(M * Real.log (1 + 1 / y))) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1
      have : y / (1 + y) = (1 + 1 / y)⁻¹ := by field_simp; ring
      rw [this, Real.log_inv]; ring
    have h3 : ((1 + y) * (1 + 2 * K * y)) ^ n ≤ Real.exp (n * (y + Real.log (1 + 2 * K * y))) := by
      rw [Real.exp_natCast_mul, Real.exp_add, Real.exp_log (by positivity)]
      gcongr
      linarith [Real.add_one_le_exp y]
    rw [h2] at h1
    calc (𝒳.card : ℝ) = 𝒳.card * Real.exp (-(M * Real.log (1 + 1 / y))) * Real.exp (M * Real.log (1 + 1 / y)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (n * (y + Real.log (1 + 2 * K * y))) * Real.exp (M * Real.log (1 + 1 / y)) := by
          gcongr; exact h1.trans h3
      _ = Real.exp (n * (y + Real.log (1 + 2 * K * y)) + M * Real.log (1 + 1 / y)) := by rw [← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr h
  have hq : n * (r / n) = r := by field_simp
  have hq' : M * (n / r) = r := by field_simp; linarith
  rcases le_or_gt M n with hc | hc
  · -- few entries: `y = √(M/n) / (2K+1)`
    refine key (r / n / (2 * K + 1)) (by positivity) ?_
    have hMr : M ≤ r := by
      rw [hr]; apply Real.le_sqrt_of_sq_le; nlinarith
    have h1 : r / n / (2 * K + 1) + Real.log (1 + 2 * K * (r / n / (2 * K + 1))) ≤ r / n := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 2 * K * (r / n / (2 * K + 1))) (by positivity)
      have e : r / n / (2 * K + 1) + 2 * K * (r / n / (2 * K + 1)) = r / n := by field_simp; ring
      linarith
    have h2 : Real.log (1 + 1 / (r / n / (2 * K + 1))) ≤ l + n / r := by
      have e : 1 + 1 / (r / n / (2 * K + 1)) ≤ (2 * K + 1) * (1 + n / r) := by
        have : 1 / (r / n / (2 * K + 1)) = (2 * K + 1) * (n / r) := by field_simp
        rw [this]; nlinarith
      calc _ ≤ Real.log ((2 * K + 1) * (1 + n / r)) := Real.log_le_log (by positivity) e
        _ = l + Real.log (1 + n / r) := Real.log_mul (by positivity) (by positivity)
        _ ≤ _ := by have := Real.log_le_sub_one_of_pos (x := 1 + n / r) (by positivity); linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hn'.le
    have h4 := mul_le_mul_of_nonneg_left h2 hM.le
    have h5 := mul_le_mul_of_nonneg_right hMr hl0
    rw [hq] at h3; rw [mul_add, hq'] at h4
    nlinarith
  · -- many entries: `y = √(M/n)`
    refine key (r / n) (by positivity) ?_
    have hnr : (n : ℝ) ≤ r := by
      rw [hr]; apply Real.le_sqrt_of_sq_le; nlinarith
    have hy1 : 1 ≤ r / n := by rwa [le_div_iff₀ hn', one_mul]
    have h1 : Real.log (1 + 2 * K * (r / n)) ≤ l + (r / n - 1) := by
      calc _ ≤ Real.log ((2 * K + 1) * (r / n)) := Real.log_le_log (by positivity) (by nlinarith)
        _ = l + Real.log (r / n) := Real.log_mul (by positivity) (by positivity)
        _ ≤ _ := by have := Real.log_le_sub_one_of_pos (x := r / n) (by positivity); linarith
    have h2 : Real.log (1 + 1 / (r / n)) ≤ n / r := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (r / n)) (by positivity)
      have e : 1 / (r / n) = n / r := by field_simp
      rw [e] at this ⊢; linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hn'.le
    have h4 := mul_le_mul_of_nonneg_left h2 hM.le
    have h5 := mul_le_mul_of_nonneg_right hnr hl0
    rw [hq'] at h4
    have h6 : n * (l + (r / n - 1)) = n * l + r - n := by rw [mul_add, mul_sub, hq]; ring
    rw [h6] at h3
    rw [mul_add, hq]; nlinarith

/-- The binomial coefficient from below. -/
lemma pow_le_choose' : ∀ (d m : ℕ), 1 ≤ d → d ≤ m → ((m : ℝ) / d) ^ d ≤ m.choose d := by
  intro d
  induction d with
  | zero => intro m h; omega
  | succ d ih =>
    intro m _ hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have h1 := ih m hd (by omega)
    have h2 : ((m : ℝ) + 1) * m.choose d = (m + 1).choose (d + 1) * (d + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m d
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hdm : (d : ℝ) ≤ m := by exact_mod_cast (by omega : d ≤ m)
    have h3 : ((m : ℝ) + 1) / (d + 1) ≤ m / d := by
      rw [div_le_div_iff₀ (by positivity) hd']; nlinarith
    have h4 : (((m : ℝ) + 1) / (d + 1)) ^ d ≤ m.choose d := (pow_le_pow_left₀ (by positivity) h3 d).trans h1
    push_cast
    rw [pow_succ]
    calc _ ≤ (m.choose d : ℝ) * (((m : ℝ) + 1) / (d + 1)) := by gcongr
      _ = _ := by rw [mul_div_assoc', div_eq_iff (by positivity), ← h2]; ring

end SuperGap.Typ
