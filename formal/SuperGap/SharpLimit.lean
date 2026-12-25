import SuperGap.SharpEst
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Theorem D: the sharp threshold, as a limit theorem

`thresholdD_limit`: for every fixed `v` and every `η > 0`, for all large `m`, there is a width
`n = O(√(m log m))` and a bit budget `B = O(m log m)` such that, at every density with
`p·n ≤ (log m)²`, with probability at least `(1 - (1-p)ⁿ)^m - η` over the random codes there is a
depth-2 ReLU network of width `2n` with at most `B` bits that reads every active set of size at
most `v` correctly.

`thresholdD_upper`: no function of any kind does better than `(1 - (1-p)ⁿ)^m`.
-/

section Defs
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The network `N` implements the permutation `π` on every active set of size at most `v`:
the threshold readout of its first `n` outputs is exactly `π(A)`. -/
def ReadsAll (π : Equiv.Perm κ) (v : ℕ) (c h : κ → Fin n → Bool) (N : Net 2 (n + n)) : Prop :=
  ∀ A : Finset κ, A.card ≤ v → ∀ j,
    thr (fun i => N.eval (inpD h A) (Fin.castAdd n i)) (c j) ↔ j ∈ A.image π

lemma Pr_const' (q : ℝ) (P : Prop) [Decidable P] :
    Pr q (fun _ : κ → Fin n → Bool => P) = if P then 1 else 0 := by
  rw [Pr_eq, ← sum_mul, Wt_sum, one_mul]

lemma Pr2_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (R : (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop) : 0 ≤ Pr2 p q R :=
  sum_nonneg fun c _ => mul_nonneg (Wt_nn hp0 hp1 c) (Pr_nonneg hq0 hq1 _)

lemma Pr2_mono {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {R S : (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop} (H : ∀ c h, R c h → S c h) :
    Pr2 p q R ≤ Pr2 p q S :=
  sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Pr_mono hq0 hq1 (H c)) (Wt_nn hp0 hp1 c)

lemma Pr2_compl (p q : ℝ) (R : (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop) :
    Pr2 p q (fun c h => ¬ R c h) = 1 - Pr2 p q R := by
  have h1 : ∑ c : κ → Fin n → Bool, Wt p c = 1 := Wt_sum p
  have h3 : Pr2 p q (fun c h => ¬ R c h) = ∑ c : κ → Fin n → Bool, Wt p c - Pr2 p q R := by
    unfold Pr2; rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Pr_compl q (R c)]; ring
  rw [h3, h1]

/-- **No network, and no function at all, beats the zero-pattern probability.** -/
theorem thresholdD_upper {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (π : Equiv.Perm κ) {v : ℕ} (hv : 1 ≤ v) :
    Pr2 p q (fun c h : κ → Fin n → Bool => ∃ y : Finset κ → Fin n → ℤ,
        ∀ A : Finset κ, A.card ≤ v → ∀ j, thr (y A) (c j) ↔ j ∈ A.image π)
      ≤ (1 - (1 - p) ^ n) ^ Fintype.card κ := by
  classical
  refine (Pr2_mono hp0 hp1 hq0 hq1 (S := fun c _ => ¬ ∃ j, ones (c j) = 0) ?_).trans ?_
  · rintro c h ⟨y, hy⟩ hz
    obtain ⟨A, hA, hn⟩ := zero_pattern_fails c π y hz
    exact hn (hy A (hA.trans hv))
  · have h0 := Pr_no_zero (κ := κ) (δ := Fin n) p
    rw [Fintype.card_fin] at h0
    refine le_of_eq (Eq.trans ?_ h0)
    unfold Pr2; rw [Pr_eq]
    refine sum_congr rfl fun c _ => ?_
    rw [Pr_const' q (¬ ∃ j, ones (c j) = 0)]

end Defs

/-- Offsets `k mod n`: each is used by at most `m / n + 1` features. -/
lemma exists_off (m n : ℕ) (hn : 0 < n) : ∃ off : Fin m → Fin n,
    ∀ o, (univ.filter fun k => off k = o).card ≤ m / n + 1 := by
  refine ⟨fun k => ⟨k.val % n, Nat.mod_lt _ hn⟩, fun o => ?_⟩
  rw [← card_range (m / n + 1)]
  refine card_le_card_of_injOn (fun k => k.val / n) (fun k _ => ?_) (fun a ha b hb hab => ?_)
  · simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right k.isLt.le)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    have h1 : a.val % n = b.val % n := by
      have := ha.trans hb.symm; simpa using this
    apply Fin.ext
    rw [← Nat.div_add_mod a.val n, ← Nat.div_add_mod b.val n, h1]
    simp only at hab; rw [hab]

/-- The number of active sets of size at most `v`. -/
lemma card_active (m v : ℕ) (hm : 1 ≤ m) :
    (univ.filter fun A : Finset (Fin m) => A.card ≤ v).card ≤ (v + 1) * m ^ v := by
  have hsub : (univ.filter fun A : Finset (Fin m) => A.card ≤ v)
      ⊆ (range (v + 1)).biUnion fun i => powersetCard i univ := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    exact mem_biUnion.mpr ⟨A.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _i ∈ range (v + 1), m ^ v := sum_le_sum fun i hi => by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow m i).trans
          (Nat.pow_le_pow_right hm (by have := mem_range.mp hi; omega))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- The total error of Theorem D as an explicit function of `x = log m`. -/
noncomputable def errX (v : ℕ) (x : ℝ) : ℝ :=
  1 * x ^ 0 * Real.exp (-(1 * x))
  + Real.exp 5 * x ^ 0 * Real.exp (-(0.046 * x))
  + 9 * Real.exp 10 * x ^ 4 * Real.exp (-(0.19 * x))
  + 256 * x ^ 16 * Real.exp (-(0.2 * x))
  + (v + 1) * (v * (1600 * (v + 1))) ^ (2 * v + 3) * x ^ (4 * (2 * v + 3)) * Real.exp (-(0.5 * x))
  + (v + 1) * (v * 2) ^ (2 * v + 3) * x ^ (4 * (2 * v + 3)) * Real.exp (-(0.5 * x))
  + 1 * x ^ 0 * Real.exp (-(0.4 * x))
  + 2 * x ^ 0 * Real.exp (-(0.5 * x))
  + (v + 1) * x ^ 0 * Real.exp (-(1 * x))

lemma errX_small (v : ℕ) {η : ℝ} (hη : 0 < η) : ∃ X : ℝ, ∀ x ≥ X, errX v x ≤ η := by
  have h : Filter.Tendsto (errX v) Filter.atTop (nhds 0) := by
    unfold errX
    have := ((((((((poly_exp_zero 1 0 (a := 1) (by norm_num)).add
      (poly_exp_zero (Real.exp 5) 0 (a := 0.046) (by norm_num))).add
      (poly_exp_zero (9 * Real.exp 10) 4 (a := 0.19) (by norm_num))).add
      (poly_exp_zero 256 16 (a := 0.2) (by norm_num))).add
      (poly_exp_zero ((v + 1) * (v * (1600 * (v + 1))) ^ (2 * v + 3)) (4 * (2 * v + 3))
        (a := 0.5) (by norm_num))).add
      (poly_exp_zero ((v + 1) * (v * 2) ^ (2 * v + 3)) (4 * (2 * v + 3))
        (a := 0.5) (by norm_num))).add
      (poly_exp_zero 1 0 (a := 0.4) (by norm_num))).add
      (poly_exp_zero 2 0 (a := 0.5) (by norm_num))).add
      (poly_exp_zero (v + 1) 0 (a := 1) (by norm_num))
    simpa using this
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hη))
  exact ⟨X, fun x hx => (hX x hx).le⟩

set_option maxHeartbeats 4000000 in
/-- The dense case: `0.9 log m ≤ p n ≤ (log m)²`. -/
theorem limit_dense (v m n K : ℕ) (x p : ℝ) (hm : (m : ℝ) = Real.exp x)
    (hx1 : 200000 * (v + 1) ≤ x) (hn : 0 < n) (hnlo : Real.exp (x / 2) ≤ n)
    (hnhi : (n : ℝ) ≤ Real.exp (0.6 * x)) (hK : 5 * (v + 1) * x ≤ K) (hKn : 2 * K ≤ n)
    (hw : x ^ 2 + 1 ≤ n)
    (hD : 24 * v * (2 * m) * (1600 * (v + 1) + 3) * K * 7.4 ≤ (n : ℝ) * n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL1 : 0.9 * x ≤ p * n) (hL2 : p * n ≤ x ^ 2)
    (π : Equiv.Perm (Fin m)) :
    (1 - (1 - p) ^ n) ^ m - errX v x
      ≤ Pr2 p (2 * K / n) (fun c h : Fin m → Fin n → Bool => ∃ N ∈ nets 2 (n + n)
          (3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n)), ReadsAll π v c h N) := by
  classical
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
  set G := 1600 * (v + 1) + 3
  set tS := ⌈L / 100⌉₊
  set N0 := ⌈Real.exp (x / 5)⌉₊
  set W := ⌈L / (800 * (v + 1))⌉₊
  have hW1 : L / (800 * (v + 1)) ≤ W := Nat.le_ceil _
  have hW2 : (W : ℝ) < L / (800 * (v + 1)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hWe : L / (800 * ((v : ℝ) + 1)) * (800 * (v + 1)) = L := by field_simp
  have hWpos : 0 < W := by
    have : (0 : ℝ) < W := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hW1
    exact_mod_cast this
  have htS : L / 100 ≤ tS := Nat.le_ceil _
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
  -- integer side conditions
  have hw1 : ((⌊4 * L⌋₊ : ℕ) : ℤ) ≤ 2 * ((1600 * (v + 1) : ℕ) : ℤ) * (W : ℤ) := by
    have h1 : ((⌊4 * L⌋₊ : ℕ) : ℝ) ≤ 4 * L := Nat.floor_le (by positivity)
    have h2 : 4 * L ≤ 2 * (1600 * (v + 1)) * W := by
      calc 4 * L = 2 * (1600 * ((v:ℝ) + 1)) * (L / (800 * (v + 1))) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h3 : ((⌊4 * L⌋₊ : ℕ) : ℝ) ≤ ((2 * (1600 * (v + 1)) * W : ℕ) : ℝ) := by
      push_cast; exact h1.trans h2
    have h4 : ⌊4 * L⌋₊ ≤ 2 * (1600 * (v + 1)) * W := by exact_mod_cast h3
    exact_mod_cast h4
  have hw2 : 2 * (((2 * (v + 1) : ℕ) : ℤ) * (W : ℤ) + ((2 * (v + 1) : ℕ) : ℤ)) < (tS : ℤ) := by
    have h1 : 2 * (2 * ((v:ℝ) + 1) * W + 2 * (v + 1)) < L / 100 := by
      have e : 2 * ((v:ℝ) + 1) * (L / (800 * (v + 1))) = L / 400 := by field_simp; ring
      have : 2 * ((v:ℝ) + 1) * W ≤ 2 * (v + 1) * (L / (800 * (v + 1)) + 1) := by gcongr
      nlinarith
    have h2 : ((2 * (2 * (v + 1) * W + 2 * (v + 1)) : ℕ) : ℝ) < ((tS : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 : 2 * (2 * (v + 1) * W + 2 * (v + 1)) < tS := by exact_mod_cast h2
    exact_mod_cast h3
  have hsr : 1600 * (v + 1) + 3 ≤ tS := by
    have h2 : ((1600 * (v + 1) + 3 : ℕ) : ℝ) ≤ ((tS : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hN0 : 0 < N0 := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hG1 : 1 ≤ G := by simp only [G]; omega
  have hF1 : 1 ≤ F := Nat.succ_le_succ (Nat.zero_le _)
  have ht : 0 < 3 * (F * G) := Nat.mul_pos (by norm_num) (Nat.mul_pos hF1 hG1)
  have hWn : W ≤ n := by
    have h1 : L / (800 * ((v:ℝ) + 1)) ≤ L := div_le_self hL0 (by linarith)
    have : (W : ℝ) ≤ n := by linarith
    exact_mod_cast this
  -- the assembled bound
  have main := thresholdD_main (κ := Fin m) (n := n) (p := p) (q := q) (l := 1 / 100) (b := 4)
    (l' := 1 / 2) (b' := 2) hp0 hp1 hq0 hq1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (tS := tS) (s := 1600 * (v + 1)) (θ := K)
    (hmax := 4 * K) (r := 3) (r₀ := 2 * (v + 1)) (r₁ := 2 * (v + 1)) (N := N0)
    (u := ⌊4 * L⌋₊) (v := v) (t := 3 * (F * G)) (F := F) (w := (W : ℤ)) hN0 off hoff π 𝒜
    (fun A hA => (mem_filter.mp hA).2) hw1 hw2 (by exact_mod_cast hWpos) hsr ht
  rw [Pr_zero] at main
  simp only [Fintype.card_fin] at main
  -- error terms
  have hA0 : (0 : ℝ) ≤ (𝒜.card : ℝ) := Nat.cast_nonneg _
  have hA : (𝒜.card : ℝ) ≤ (v + 1) * Real.exp (v * x) := by
    have h1 : (𝒜.card : ℝ) ≤ (((v + 1) * m ^ v : ℕ) : ℝ) := by
      exact_mod_cast card_active m v hm1
    refine h1.trans (le_of_eq ?_)
    push_cast; rw [hm, ← Real.exp_nat_mul]
  have t1 := est_hi hx0 hL1
  have hT := est_T hx0 hL1
  set T := Real.exp (L * (1 / 100 - 1)) / (1 / 100) ^ tS
  have hT0 : 0 ≤ T := by positivity
  have t2 := est_many hT
  have t3 := est_pair hx0 hL0 hL2 hnlo rfl hT0 hT
  have t4 := est_res hx hL0 hL2 hp0 hnlo rfl
  have t5 := est_share (H := v * (1600 * (v + 1))) v (v * (1600 * (v + 1))) hx hL0 hL2 hp0 hnlo
    rfl (by push_cast; nlinarith [show (0:ℝ) ≤ v * (1600 * (v + 1)) by positivity,
      one_le_pow₀ hx (n := 2)]) hA0 hA
  have t6 := est_share (H := v * 2) v (v * tS) hx hL0 hL2 hp0 hnlo
    rfl (by push_cast; have := est_tS hx hL0 hL2; nlinarith) hA0 hA
  have t7 := est_load F G hx0 hn' hnhi hmn hG1
  have t8 := est_in K (by nlinarith) hx0
  have t9 := est_false (N := (n : ℝ)) (q := q) v K F G hx0 hK0 hK hA0 hA hn'
    (hnhi.trans (Real.exp_le_exp.mpr (by linarith))) rfl (by
      have e : (24 * v * F * G * K * 7.4 : ℝ) * n = 24 * v * (F * n) * G * K * 7.4 := by ring
      have e2 : (24 * v * F * G * K * 7.4 : ℝ) * n ≤ n * n := by
        rw [e]; refine le_trans ?_ hD
        have : (G : ℝ) = 1600 * (v + 1) + 3 := by simp only [G]; push_cast; ring
        rw [this]; gcongr
      exact le_of_mul_le_mul_right e2 hn')
  have err : errC m n 𝒜.card tS (1600 * (v + 1)) 3 (2 * (v + 1)) (2 * (v + 1)) N0 v
        (3 * (F * G)) F p T (Real.exp (L * (4 - 1)) / 4 ^ (⌊4 * L⌋₊ + 1))
      + m * (Real.exp (q * n * (1 / 2 - 1)) / (1 / 2) ^ K
          + Real.exp (q * n * (2 - 1)) / 2 ^ (4 * K + 1))
      + (𝒜.card * n : ℕ) * (((v * (3 * (F * G) * (4 * K))).choose K : ℝ) * q ^ K)
      ≤ errX v x := by
    unfold errC errX
    rw [hqn]
    push_cast at t1 t2 t3 t4 t5 t6 t7 t8 t9 ⊢
    rw [hm]
    have hG' : (G : ℝ) = 1600 * (v + 1) + 3 := by simp only [G]; push_cast; ring
    rw [hG'] at t7
    linarith
  -- from the failure bound to the statement
  have hgood : Pr2 p q (fun c h => ¬ ∃ A ∈ 𝒜,
        ¬ CorrectD tS (1600 * (v + 1)) K (W : ℤ) off π c h A)
      ≤ Pr2 p q (fun c h : Fin m → Fin n → Bool => ∃ N ∈ nets 2 (n + n)
          (3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n)), ReadsAll π v c h N) := by
    refine Pr2_mono hp0 hp1 hq0 hq1 fun c h H => ?_
    push_neg at H
    refine ⟨netD (Wm (UD tS (1600 * (v + 1)) off π c) fun k => supp (h k)) K
      (wv (Fres tS c) (W : ℤ)), netD_mem_nets _ _ _ K W n hn (by omega) (by simpa using hWn), ?_⟩
    intro A hA' j
    have h1 := H A (mem_filter.mpr ⟨mem_univ _, hA'⟩) j
    have h2 : (fun i => (netD (Wm (UD tS (1600 * (v + 1)) off π c) fun k => supp (h k)) K
        (wv (Fres tS c) (W : ℤ))).eval (inpD h A) (Fin.castAdd n i))
        = youtD (Fres tS c) (UD tS (1600 * (v + 1)) off π c) (fun k => supp (h k)) K W A :=
      funext fun i => netD_youtD _ _ h K W (by positivity) A i
    rw [h2]; exact h1
  rw [Pr2_compl] at hgood
  have e0 : p * (n : ℝ) = L := rfl
  rw [e0] at main
  linarith

set_option maxHeartbeats 4000000 in
/-- **Theorem D (sharp threshold).** -/
theorem thresholdD_limit (v : ℕ) : ∃ C : ℝ, ∀ η > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∃ (n B : ℕ) (q : ℝ), 0 < n ∧ (n : ℝ) ≤ C * √(m * Real.log m) ∧
      (B : ℝ) ≤ C * (m * Real.log m) ∧ 0 ≤ q ∧ q ≤ 1 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * n ≤ Real.log m ^ 2 → ∀ π : Equiv.Perm (Fin m),
        (1 - (1 - p) ^ n) ^ m - η
          ≤ Pr2 p q (fun c h : Fin m → Fin n → Bool =>
              ∃ N ∈ nets 2 (n + n) B, ReadsAll π v c h N) := by
  set V : ℝ := (v : ℝ) + 1 with hV
  have hV1 : 1 ≤ V := by have : (0:ℝ) ≤ v := Nat.cast_nonneg v; linarith
  set D : ℝ := 4000000 * V ^ 3 with hDdef
  have hV3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
  have hD1 : 1 ≤ D := by nlinarith
  refine ⟨176 * D, fun η hη => ?_⟩
  obtain ⟨X1, hX1⟩ := errX_small v hη
  obtain ⟨X2, hX2⟩ := ev_poly_le (D + 1) 1 (a := 0.1) (η := 1) (by norm_num) one_pos
  obtain ⟨X3, hX3⟩ := ev_poly_le (12 * V) 1 (a := 0.5) (η := 1) (by norm_num) one_pos
  obtain ⟨X4, hX4⟩ := ev_poly_le 2 2 (a := 0.5) (η := 1) (by norm_num) one_pos
  obtain ⟨X5, hX5⟩ := ev_poly_le 0.9 1 (a := 0.5) (η := 0.04) (by norm_num) (by norm_num)
  obtain ⟨X6, hX6⟩ := ev_poly_le 1 0 (a := 0.05) (η := η) (by norm_num) hη
  set X := max (200000 * V) (max X1 (max X2 (max X3 (max X4 (max X5 X6)))))
  refine ⟨⌈Real.exp X⌉₊, fun m hmX => ?_⟩
  have hm0 : Real.exp X ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hmX)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm0
  set x := Real.log m with hxdef
  have hm : (m : ℝ) = Real.exp x := (Real.exp_log hmpos).symm
  have hxX : X ≤ x := by rw [hxdef, Real.le_log_iff_exp_le hmpos]; exact hm0
  simp only [X, max_le_iff] at hxX
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := hxX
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
  have k5 := hX5 x g5
  rw [pow_one] at k2 k3 k5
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
  have hDn : 24 * v * (2 * m) * (1600 * ((v : ℝ) + 1) + 3) * K * 7.4 ≤ (n : ℝ) * n := by
    have h1 : D * (m * x) ≤ n * n := by rw [← hRsq]; gcongr
    refine le_trans ?_ h1
    have hvV : (v : ℝ) ≤ V := by linarith
    have hG : 1600 * ((v : ℝ) + 1) + 3 ≤ 1603 * V := by linarith
    calc _ ≤ 24 * V * (2 * m) * (1603 * V) * (6 * V * x) * 7.4 := by gcongr
      _ = 3416313.6 * (V ^ 3 * (m * x)) := by ring
      _ ≤ 4000000 * (V ^ 3 * (m * x)) := by gcongr; norm_num
      _ = _ := by rw [hDdef]; ring
  refine ⟨n, 3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n), 2 * K / n, hn, ?_, ?_,
    by positivity, ?_, ?_⟩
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
  · intro p hp0 hp1 hL2 π
    have hq1 : (2 * K / n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hKn
    by_cases hL1 : 0.9 * x ≤ p * n
    · have := limit_dense v m n K x p hm (by linarith) hn hnlo hnhi hK hKn hw hDn hp0 hp1 hL1 hL2 π
      linarith [hX1 x g1]
    · push_neg at hL1
      have hp4 : p ≤ 0.04 := by
        refine le_trans ?_ k5
        have h1 : p * Real.exp (x / 2) ≤ 0.9 * x :=
          (mul_le_mul_of_nonneg_left hnlo hp0).trans hL1.le
        calc p = p * Real.exp (x / 2) * Real.exp (-(0.5 * x)) := by
              rw [mul_assoc, ← Real.exp_add]
              rw [show x / 2 + -(0.5 * x) = 0 by ring]; simp
          _ ≤ _ := by gcongr
      have h1 := est_sparse m n hm hx0 hp0 hp4 hL1.le
      have h2 := hX6 x g6
      have h3 := Pr2_nonneg hp0 hp1 (show (0:ℝ) ≤ 2 * K / n by positivity) hq1
        (fun c h : Fin m → Fin n → Bool => ∃ N ∈ nets 2 (n + n)
          (3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 n)), ReadsAll π v c h N)
      linarith

end SuperGap
