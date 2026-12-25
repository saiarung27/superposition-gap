import SuperGap.ThresholdProb
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem C: the cyclic choice of positions and the loads (event E4)

Positions are `Fin n`. With offset `o`, feature `k` takes the first `s` positions of its target
column in the cyclic order `o, o+1, …`. We prove: the rule takes at most `s` positions, exactly
`s` when the column has at least `s` ones, only positions of the column; summed over all
offsets, a fixed position is chosen with total probability at most `s`; and the load of a
position (the number of features choosing it) has `P(load ≥ t) ≤ exp(F s) / 2^t` when each
offset is used by at most `F` features.
-/

section Load
variable {n : ℕ} [NeZero n]

/-- Rank of position `i` in the cyclic order starting at `o`. -/
def rk (o i : Fin n) : ℕ := (i - o).val

lemma rk_inj (o : Fin n) {i i' : Fin n} (h : rk o i = rk o i') : i = i' := by
  have := Fin.ext h; simpa using this

/-- The first `s` ones of `x` in the cyclic order starting at `o`. -/
def firstS (s : ℕ) (o : Fin n) (x : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => x i = true ∧
    (univ.filter fun i' => x i' = true ∧ rk o i' < rk o i).card < s

lemma firstS_sub (s : ℕ) (o : Fin n) (x : Fin n → Bool) :
    firstS s o x ⊆ univ.filter fun i => x i = true := by
  intro i hi; simp only [firstS, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1

lemma card_firstS_le (s : ℕ) (o : Fin n) (x : Fin n → Bool) : (firstS s o x).card ≤ s := by
  by_contra h; push_neg at h
  have hne : (firstS s o x).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨i, hi, hmax⟩ := exists_max_image (firstS s o x) (fun i => rk o i) hne
  have hsub : (firstS s o x).erase i ⊆
      univ.filter fun i' => x i' = true ∧ rk o i' < rk o i := by
    intro i' hi'
    obtain ⟨hne', hmem⟩ := mem_erase.mp hi'
    simp only [firstS, mem_filter, mem_univ, true_and] at hmem ⊢
    refine ⟨hmem.1, lt_of_le_of_ne (hmax i' (by simp [firstS, hmem])) fun e => hne' (rk_inj o e)⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hi] at h1
  have h2 := (mem_filter.mp hi).2.2
  omega

lemma card_firstS_ge (s : ℕ) (o : Fin n) (x : Fin n → Bool)
    (hx : s ≤ (univ.filter fun i => x i = true).card) : s ≤ (firstS s o x).card := by
  by_contra h; push_neg at h
  have hD : ((univ.filter fun i => x i = true) \ firstS s o x).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (firstS_sub s o x)]
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le h hx)
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ (fun i => rk o i) hD
  obtain ⟨hiS, hiF⟩ := mem_sdiff.mp hi
  have hxi : x i = true := (mem_filter.mp hiS).2
  have hcnt : s ≤ (univ.filter fun i' => x i' = true ∧ rk o i' < rk o i).card := by
    by_contra hc; push_neg at hc
    exact hiF (by simp [firstS, hxi, hc])
  have hsub : (univ.filter fun i' => x i' = true ∧ rk o i' < rk o i) ⊆ firstS s o x := by
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and] at hi'
    by_contra hF
    have := hmin i' (mem_sdiff.mpr ⟨by simp [hi'.1], hF⟩)
    omega
  have := card_le_card hsub
  omega

/-- Shifting: position `j` is chosen with offset `o` iff `j - o` is chosen with offset `0`
in the shifted column. -/
lemma mem_firstS_shift (s : ℕ) (o j : Fin n) (x : Fin n → Bool) :
    j ∈ firstS s o x ↔ (j - o) ∈ firstS s 0 (fun i => x (i + o)) := by
  simp only [firstS, mem_filter, mem_univ, true_and, sub_add_cancel]
  apply and_congr_right; intro _
  have : (univ.filter fun i' => x i' = true ∧ rk o i' < rk o j).card
      = (univ.filter fun i' => x (i' + o) = true ∧ rk 0 i' < rk 0 (j - o)).card := by
    refine card_nbij' (fun i => i - o) (fun i => i + o) ?_ ?_ ?_ ?_
    · intro i hi; simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hi ⊢
      simp only [sub_add_cancel, rk, sub_zero]; exact ⟨hi.1, hi.2⟩
    · intro i hi; simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hi ⊢
      simp only [rk, sub_zero, add_sub_cancel_right] at hi ⊢; exact ⟨hi.1, hi.2⟩
    · intro i _; simp
    · intro i _; simp
  rw [this]

/-- The column law is invariant under permuting positions. -/
lemma wt_comp_perm (p : ℝ) (e : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, wt p x * f (fun i => x (e i)) = ∑ x : Fin n → Bool, wt p x * f x := by
  let E : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i => x (e i), invFun := fun x i => x (e.symm i),
      left_inv := fun x => by funext i; simp, right_inv := fun x => by funext i; simp }
  have hw : ∀ x, wt p (E x) = wt p x := by
    intro x; simp only [wt, E, Equiv.coe_fn_mk]
    exact Equiv.prod_comp e (fun i => if x i then p else 1 - p)
  calc ∑ x, wt p x * f (fun i => x (e i)) = ∑ x, wt p (E x) * f (E x) := by
        refine sum_congr rfl fun x _ => ?_; rw [hw]; rfl
    _ = ∑ x, wt p x * f x := Equiv.sum_comp E (fun x => wt p x * f x)

/-- Summed over all offsets, a fixed position is chosen with total probability at most `s`. -/
lemma sum_offsets_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℕ) (j : Fin n) :
    ∑ o : Fin n, ∑ x : Fin n → Bool, wt p x * (if j ∈ firstS s o x then 1 else 0) ≤ s := by
  have step1 : ∀ o : Fin n, ∑ x : Fin n → Bool, wt p x * (if j ∈ firstS s o x then 1 else 0)
      = ∑ x : Fin n → Bool, wt p x * (if (j - o) ∈ firstS s 0 x then 1 else 0) := by
    intro o
    have := wt_comp_perm p (Equiv.addRight o)
      (fun x => if (j - o) ∈ firstS s 0 x then (1 : ℝ) else 0)
    simp only [Equiv.coe_addRight] at this
    rw [← this]
    refine sum_congr rfl fun x _ => ?_
    congr 1; exact if_congr (mem_firstS_shift s o j x) rfl rfl
  simp_rw [step1]
  rw [sum_comm]
  calc ∑ x : Fin n → Bool, ∑ o : Fin n, wt p x * (if (j - o) ∈ firstS s 0 x then 1 else 0)
      = ∑ x : Fin n → Bool, wt p x * ((firstS s 0 x).card : ℝ) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum]; congr 1
        have := Equiv.sum_comp (Equiv.subLeft j)
          (fun r : Fin n => if r ∈ firstS s 0 x then (1 : ℝ) else 0)
        simp only [Equiv.subLeft_apply] at this
        rw [this, sum_boole]; simp
    _ ≤ ∑ x : Fin n → Bool, wt p x * (s : ℝ) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast card_firstS_le s 0 x)
          (wt_nonneg h0 h1 x)
    _ = s := by rw [← sum_mul, wt_sum, one_mul]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Load of position `j`: the number of features whose chosen positions contain `j`. -/
noncomputable def load (s : ℕ) (off : κ → Fin n) (π : Equiv.Perm κ) (c : κ → Fin n → Bool)
    (j : Fin n) : ℕ :=
  (univ.filter fun k => j ∈ firstS s (off k) (c (π k))).card

/-- **E4 at one position**: if each offset is used by at most `F` features, then
`P(load ≥ t) ≤ exp(F s) / 2^t`. -/
theorem load_tail {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℕ) (off : κ → Fin n) (F : ℕ)
    (hF : ∀ o, (univ.filter fun k => off k = o).card ≤ F) (π : Equiv.Perm κ) (j : Fin n)
    (t : ℕ) :
    ∑ c : κ → Fin n → Bool, Wt p c * (if t ≤ load s off π c j then 1 else 0)
      ≤ Real.exp (F * s) / 2 ^ t := by
  have hWt : ∀ c : κ → Fin n → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  set P : κ → ℝ := fun k => ∑ x : Fin n → Bool, wt p x * (if j ∈ firstS s (off k) x then 1 else 0)
  have hP0 : ∀ k, 0 ≤ P k := fun k =>
    sum_nonneg fun x _ => mul_nonneg (wt_nonneg h0 h1 x) (by split_ifs <;> norm_num)
  -- mean
  have hmean : ∑ k, P k ≤ F * s := by
    set g : Fin n → ℝ := fun o => ∑ x : Fin n → Bool, wt p x * (if j ∈ firstS s o x then 1 else 0)
    have hg0 : ∀ o, 0 ≤ g o := fun o =>
      sum_nonneg fun x _ => mul_nonneg (wt_nonneg h0 h1 x) (by split_ifs <;> norm_num)
    calc ∑ k, P k = ∑ k, g (off k) := rfl
      _ = ∑ o : Fin n, ∑ k ∈ univ.filter (fun k => off k = o), g (off k) :=
          (sum_fiberwise univ off (fun k => g (off k))).symm
      _ = ∑ o : Fin n, ((univ.filter fun k => off k = o).card : ℝ) * g o := by
          refine sum_congr rfl fun o _ => ?_
          rw [sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2]), sum_const, nsmul_eq_mul]
      _ ≤ ∑ o : Fin n, (F : ℝ) * g o :=
          sum_le_sum fun o _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hF o) (hg0 o)
      _ = F * ∑ o, g o := by rw [mul_sum]
      _ ≤ F * s := mul_le_mul_of_nonneg_left (sum_offsets_le h0 h1 s j) (by positivity)
  -- moment
  have hmom : ∑ c : κ → Fin n → Bool, Wt p c * (2 : ℝ) ^ load s off π c j = ∏ k, (1 + P k) := by
    have hpow : ∀ c : κ → Fin n → Bool, (2 : ℝ) ^ load s off π c j
        = ∏ k, (if j ∈ firstS s (off k) (c (π k)) then 2 else 1) := by
      intro c; rw [prod_ite, prod_const, prod_const_one, mul_one, load]
    have hre : ∀ c : κ → Fin n → Bool,
        (∏ k, (if j ∈ firstS s (off k) (c (π k)) then (2 : ℝ) else 1))
          = ∏ k', (if j ∈ firstS s (off (π.symm k')) (c k') then (2 : ℝ) else 1) := by
      intro c
      rw [← Equiv.prod_comp π (fun k' => if j ∈ firstS s (off (π.symm k')) (c k')
        then (2 : ℝ) else 1)]
      simp only [Equiv.symm_apply_apply]
    simp_rw [hpow, hre, Wt, ← prod_mul_distrib]
    refine (sum_prod (fun (k' : κ) (x : Fin n → Bool) =>
      wt p x * if j ∈ firstS s (off (π.symm k')) x then (2 : ℝ) else 1)).trans ?_
    have hk : ∀ k', (∑ x : Fin n → Bool, wt p x * if j ∈ firstS s (off (π.symm k')) x then (2 : ℝ) else 1)
        = 1 + P (π.symm k') := by
      intro k'
      have : ∀ x : Fin n → Bool, (wt p x * if j ∈ firstS s (off (π.symm k')) x then (2 : ℝ) else 1)
          = wt p x + wt p x * (if j ∈ firstS s (off (π.symm k')) x then 1 else 0) := by
        intro x; split_ifs <;> ring
      simp_rw [this]; rw [sum_add_distrib, wt_sum]
    simp_rw [hk]
    exact Equiv.prod_comp π.symm (fun k => 1 + P k)
  have hexp : ∏ k, (1 + P k) ≤ Real.exp (F * s) := by
    calc ∏ k, (1 + P k) ≤ ∏ k, Real.exp (P k) :=
          prod_mono univ (fun k _ => by linarith [hP0 k]) fun k _ => by
            linarith [Real.add_one_le_exp (P k)]
      _ = Real.exp (∑ k, P k) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (F * s) := Real.exp_le_exp.mpr hmean
  calc _ ≤ ∑ c : κ → Fin n → Bool, Wt p c * ((2 : ℝ) ^ load s off π c j / 2 ^ t) := by
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hWt c)
        split_ifs with h
        · rw [le_div_iff₀ (by positivity), one_mul]
          exact pow_le_pow_right₀ (by norm_num) h
        · positivity
    _ = (∑ c : κ → Fin n → Bool, Wt p c * (2 : ℝ) ^ load s off π c j) / 2 ^ t := by
        rw [sum_div]; refine sum_congr rfl fun c _ => by ring
    _ ≤ Real.exp (F * s) / 2 ^ t := by
        rw [hmom]; exact div_le_div_of_nonneg_right hexp (by positivity)

end Load
end SuperGap
