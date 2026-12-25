import SuperGap.ThresholdCNet
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# ±1 output codes under threshold readout

A ±1 column is a pair `(x, g)` of 0/1 columns: `x` marks the nonzero entries (Bernoulli `p`),
`g` the signs (Bernoulli `1/2`), independent. Its entry at `i` is `0` if `x i` is false, else
`+1` or `-1` by `g i`. So each entry is `0, +1, -1` with probabilities `1-p, p/2, p/2`.
Readout (`thrS`): the column is read as active iff `2⟨c, y⟩ ≥` its number of nonzero entries.

* `thresholdA_gen`: Theorem A for any law of the columns and any capture rule; in particular
  `thresholdA_signed` for ±1 columns.
* `decodeS_correct`: the associative-memory network decodes ±1 codes correctly on the events.
-/

section GenA
variable {κ δ X : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] [Fintype X]
open Classical

def ReadsG (cap : (δ → ℤ) → X → Prop) (y : κ → δ → ℤ) (π : Equiv.Perm κ) (c : κ → X) : Prop :=
  ∀ k j, cap (y k) (c j) ↔ j = π k

def TsetG (cap : (δ → ℤ) → X → Prop) (y : κ → δ → ℤ) (k : κ) (x : X) : Prop :=
  cap (y k) x ∧ ∀ l, l ≠ k → ¬ cap (y l) x

noncomputable def muTG (μ : X → ℝ) (cap : (δ → ℤ) → X → Prop) (y : κ → δ → ℤ) (k : κ) : ℝ :=
  ∑ x, μ x * if TsetG cap y k x then 1 else 0

/-- **Theorem A for any column law**: if the columns are independent with law `μ`, the
probability that some network of size at most `B` reads correctly is at most `2^B m⁻ᵐ`. -/
theorem thresholdA_gen (μ : X → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {D n : ℕ} (B : ℕ)
    (cap : (δ → ℤ) → X → Prop) (rd : (Fin n → ℤ) → δ → ℤ) (inp : κ → Fin n → ℤ)
    (π : Equiv.Perm κ) :
    ∑ c : κ → X, (∏ k, μ (c k)) *
        (if ∃ N ∈ nets D n B, ReadsG cap (fun k => rd (N.eval (inp k))) π c then 1 else 0)
      ≤ 2 ^ B * ((Fintype.card κ : ℝ)⁻¹) ^ Fintype.card κ := by
  set M := ((Fintype.card κ : ℝ)⁻¹) ^ Fintype.card κ
  have hW : ∀ c : κ → X, 0 ≤ ∏ k, μ (c k) := fun c => prod_nonneg fun k _ => hμ0 _
  have hM : 0 ≤ M := by positivity
  have hmu0 : ∀ (y : κ → δ → ℤ) (k : κ), 0 ≤ muTG μ cap y k := fun y k =>
    sum_nonneg fun x _ => mul_nonneg (hμ0 x) (by split_ifs <;> norm_num)
  have hsum : ∀ y : κ → δ → ℤ, ∑ k, muTG μ cap y k ≤ 1 := by
    intro y; unfold muTG; rw [sum_comm]
    have hx : ∀ x : X, (∑ k, (if TsetG cap y k x then (1 : ℝ) else 0)) ≤ 1 := by
      intro x; rw [sum_boole]
      have : (univ.filter fun k => TsetG cap y k x).card ≤ 1 := by
        refine card_le_one.mpr fun a ha b hb => ?_
        simp only [mem_filter, mem_univ, true_and] at ha hb
        by_contra hab; exact ha.2 b (Ne.symm hab) hb.1
      exact_mod_cast this
    calc ∑ x : X, ∑ k, μ x * (if TsetG cap y k x then (1 : ℝ) else 0)
        = ∑ x : X, μ x * ∑ k, (if TsetG cap y k x then (1 : ℝ) else 0) := by simp_rw [mul_sum]
      _ ≤ ∑ x : X, μ x * 1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hμ0 x)
      _ = 1 := by simp [hμ1]
  have hfix : ∀ y : κ → δ → ℤ, ∑ c : κ → X, (∏ k, μ (c k)) *
      (if ReadsG cap y π c then (1 : ℝ) else 0) ≤ M := by
    intro y
    have hpt : ∀ c : κ → X, (∏ k, μ (c k)) * (if ReadsG cap y π c then (1 : ℝ) else 0)
        ≤ ∏ j, (μ (c j) * if TsetG cap y (π.symm j) (c j) then 1 else 0) := by
      intro c
      by_cases h : ReadsG cap y π c
      · rw [if_pos h, mul_one]
        refine le_of_eq (prod_congr rfl fun j _ => ?_)
        have hT : TsetG cap y (π.symm j) (c j) := by
          refine ⟨(h _ _).2 (by simp), fun l hl hc => hl ?_⟩
          have := (h l j).1 hc; rw [this, Equiv.symm_apply_apply]
        rw [if_pos hT, mul_one]
      · rw [if_neg h, mul_zero]
        exact prod_nonneg fun j _ => mul_nonneg (hμ0 _) (by split_ifs <;> norm_num)
    refine (sum_le_sum fun c _ => hpt c).trans ?_
    rw [sum_prod (fun j x => μ x * if TsetG cap y (π.symm j) x then 1 else 0)]
    rw [show (∏ j, ∑ x, μ x * if TsetG cap y (π.symm j) x then (1 : ℝ) else 0)
        = ∏ k, muTG μ cap y k from Equiv.prod_comp π.symm (fun k => muTG μ cap y k)]
    exact prod_le_inv_pow _ (hmu0 y) (hsum y)
  calc _ ≤ ∑ c : κ → X, (∏ k, μ (c k)) * ∑ N ∈ nets D n B,
          (if ReadsG cap (fun k => rd (N.eval (inp k))) π c then (1 : ℝ) else 0) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (ite_exists_le _ _) (hW c)
    _ = ∑ N ∈ nets D n B, ∑ c : κ → X, (∏ k, μ (c k)) *
          (if ReadsG cap (fun k => rd (N.eval (inp k))) π c then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _N ∈ nets D n B, M := sum_le_sum fun N _ => hfix _
    _ = (nets D n B).card * M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ B * M := mul_le_mul_of_nonneg_right (card_nets D n B) hM

/-- The bit count from Theorem A for any column law: success probability at least `1/2`
forces `m · log₂ m ≤ B + 1`. -/
theorem thresholdA_gen_bits (μ : X → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {D n : ℕ}
    (B : ℕ) (cap : (δ → ℤ) → X → Prop) (rd : (Fin n → ℤ) → δ → ℤ) (inp : κ → Fin n → ℤ)
    (π : Equiv.Perm κ) (hpos : 0 < Fintype.card κ)
    (hprob : (1 / 2 : ℝ) ≤ ∑ c : κ → X, (∏ k, μ (c k)) *
        (if ∃ N ∈ nets D n B, ReadsG cap (fun k => rd (N.eval (inp k))) π c then 1 else 0)) :
    (Fintype.card κ : ℝ) * Real.logb 2 (Fintype.card κ) ≤ B + 1 := by
  set m := Fintype.card κ with hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos
  have hA := hprob.trans (thresholdA_gen (D := D) μ hμ0 hμ1 B cap rd inp π)
  rw [← hm] at hA
  have hmm : (m : ℝ) ^ m ≤ 2 ^ (B + 1) := by
    have hpow : (0 : ℝ) < (m : ℝ) ^ m := by positivity
    rw [inv_pow] at hA
    have h2 : (1 / 2 : ℝ) * (m : ℝ) ^ m ≤ 2 ^ B := by
      have := mul_le_mul_of_nonneg_right hA hpow.le
      rwa [mul_assoc, inv_mul_cancel₀ hpow.ne', mul_one] at this
    rw [pow_succ]; linarith
  have hlog := Real.log_le_log (by positivity) hmm
  rw [Real.log_pow, Real.log_pow] at hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hl2]
  push_cast at hlog ⊢
  linarith

end GenA

section Signed
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- The ±1 entries of the column `(x, g)`. -/
def sgnv (x g : δ → Bool) (i : δ) : ℤ := if x i then (if g i then 1 else -1) else 0

/-- Threshold readout for a ±1 column: `2⟨c, y⟩ ≥` number of nonzero entries. -/
def thrS (y : δ → ℤ) (x g : δ → Bool) : Prop :=
  0 < ones x ∧ (ones x : ℤ) ≤ 2 * ∑ i, sgnv x g i * y i

/-- Law of a ±1 column. -/
noncomputable def sgnLawC (p : ℝ) (xg : (δ → Bool) × (δ → Bool)) : ℝ := wt p xg.1 * wt (1 / 2) xg.2

lemma sgnLawC_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (xg : (δ → Bool) × (δ → Bool)) :
    0 ≤ sgnLawC p xg :=
  mul_nonneg (wt_nonneg h0 h1 _) (wt_nonneg (by norm_num) (by norm_num) _)

lemma sgnLawC_sum (p : ℝ) : ∑ xg : (δ → Bool) × (δ → Bool), sgnLawC p xg = 1 := by
  rw [Fintype.sum_prod_type]; simp only [sgnLawC]
  simp_rw [← mul_sum, wt_sum, mul_one]; exact wt_sum p

open Classical in
/-- **Theorem A for ±1 output codes** (any capture rule, e.g. `thrS`). -/
theorem thresholdA_signed {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {D n : ℕ} (B : ℕ)
    (cap : (δ → ℤ) → (δ → Bool) × (δ → Bool) → Prop) (rd : (Fin n → ℤ) → δ → ℤ)
    (inp : κ → Fin n → ℤ) (π : Equiv.Perm κ) :
    ∑ c : κ → (δ → Bool) × (δ → Bool), (∏ k, sgnLawC p (c k)) *
        (if ∃ N ∈ nets D n B, ReadsG cap (fun k => rd (N.eval (inp k))) π c then 1 else 0)
      ≤ 2 ^ B * ((Fintype.card κ : ℝ)⁻¹) ^ Fintype.card κ :=
  thresholdA_gen (sgnLawC p) (sgnLawC_nonneg h0 h1) (sgnLawC_sum p) B cap rd inp π

/-- Support of a 0/1 column. -/
def spt (x : δ → Bool) : Finset δ := univ.filter fun i => x i = true

lemma card_spt (x : δ → Bool) : (spt x).card = ones x := rfl

/-- **Deterministic core for ±1 codes.** Chosen positions lie on `+1` entries of the target;
E1 bounds the number of nonzero entries; E2 rules out false positives; E3 bounds, for every
column `j`, its nonzero entries among the positions chosen by active features `k` with
`π k ≠ j`. With `u ≤ 2(s - r₀)w` and `2r₀w < ℓ`, the readout returns exactly `π '' A`. -/
theorem decodeS_correct (x g : κ → δ → Bool) (π : Equiv.Perm κ) (U h : κ → Finset δ)
    {K s r₀ ℓ u : ℕ} {w : ℤ} (hK : ∀ k, K ≤ (h k).card)
    (hU : ∀ k, U k ⊆ spt (fun i => x (π k) i && g (π k) i)) (hUs : ∀ k, s ≤ (U k).card)
    (A : Finset κ) (hE1lo : ∀ j, ℓ ≤ ones (x j)) (hE1hi : ∀ j, ones (x j) ≤ u)
    (hE2 : ∀ j, j ∉ A.biUnion U → aval U h A j < K)
    (hE3 : ∀ j, (spt (x j) ∩ (A.filter fun k => π k ≠ j).biUnion U).card ≤ r₀)
    (hw1 : (u : ℤ) ≤ 2 * ((s : ℤ) - r₀) * w) (hw2 : (2 * r₀ : ℤ) * w < ℓ) (hw0 : 0 < w)
    (hℓ : 0 < ℓ) (j : κ) :
    thrS (yout U h K w A) (x j) (g j) ↔ j ∈ A.image π := by
  have hy : ∀ i, yout U h K w A i = if i ∈ A.biUnion U then w else 0 := yout_eq U h K w hK A hE2
  have hsum : (∑ i, sgnv (x j) (g j) i * yout U h K w A i)
      = w * ∑ i ∈ A.biUnion U, sgnv (x j) (g j) i := by
    simp_rw [hy, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hle : ∀ S : Finset δ, ∑ i ∈ S, sgnv (x j) (g j) i ≤ (spt (x j) ∩ S).card := by
    intro S
    calc ∑ i ∈ S, sgnv (x j) (g j) i ≤ ∑ i ∈ S, (if x j i then (1 : ℤ) else 0) :=
          sum_le_sum fun i _ => by unfold sgnv; split_ifs <;> norm_num
      _ = (spt (x j) ∩ S).card := by
          rw [sum_boole]
          have e : (S.filter fun i => x j i = true) = spt (x j) ∩ S := by
            ext i; simp [spt, and_comm]
          rw [e]
  have hge : ∀ S : Finset δ, -((spt (x j) ∩ S).card : ℤ) ≤ ∑ i ∈ S, sgnv (x j) (g j) i := by
    intro S
    have : ∑ i ∈ S, (-(if x j i then (1 : ℤ) else 0)) ≤ ∑ i ∈ S, sgnv (x j) (g j) i :=
      sum_le_sum fun i _ => by unfold sgnv; split_ifs <;> norm_num
    rw [sum_neg_distrib, sum_boole] at this
    have e : (S.filter fun i => x j i = true) = spt (x j) ∩ S := by
      ext i; simp [spt, and_comm]
    rwa [e] at this
  unfold thrS
  rw [hsum]
  have hc : 0 < ones (x j) := lt_of_lt_of_le hℓ (hE1lo j)
  constructor
  · rintro ⟨-, hcap⟩
    by_contra hj
    have hfil : (A.filter fun k => π k ≠ j) = A := by
      ext k; simp only [mem_filter, and_iff_left_iff_imp]
      exact fun hk e => hj (mem_image.mpr ⟨k, hk, e⟩)
    have h3 := hE3 j; rw [hfil] at h3
    have h3' : ∑ i ∈ A.biUnion U, sgnv (x j) (g j) i ≤ r₀ :=
      (hle _).trans (by exact_mod_cast h3)
    have hlo : (ℓ : ℤ) ≤ ones (x j) := by exact_mod_cast hE1lo j
    have := mul_le_mul_of_nonneg_left h3' hw0.le
    nlinarith
  · intro hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    refine ⟨hc, ?_⟩
    set R := (A.filter fun k' => π k' ≠ π k).biUnion U
    have hunion : A.biUnion U = U k ∪ (R \ U k) := by
      rw [union_sdiff_self_eq_union]
      ext i; simp only [mem_biUnion, mem_union, mem_filter, R]
      constructor
      · rintro ⟨k', hk', hi⟩
        by_cases e : k' = k
        · left; rw [← e]; exact hi
        · right; exact ⟨k', ⟨hk', fun h => e (π.injective h)⟩, hi⟩
      · rintro (hi | ⟨k', ⟨hk', -⟩, hi⟩)
        · exact ⟨k, hk, hi⟩
        · exact ⟨k', hk', hi⟩
    have hsplit : ∑ i ∈ A.biUnion U, sgnv (x (π k)) (g (π k)) i
        = ∑ i ∈ U k, sgnv (x (π k)) (g (π k)) i + ∑ i ∈ R \ U k, sgnv (x (π k)) (g (π k)) i := by
      rw [hunion, sum_union disjoint_sdiff]
    have hUk : ∑ i ∈ U k, sgnv (x (π k)) (g (π k)) i = (U k).card := by
      rw [card_eq_sum_ones]; push_cast
      refine sum_congr rfl fun i hi => ?_
      have := hU k hi
      simp only [spt, mem_filter, mem_univ, true_and, Bool.and_eq_true] at this
      simp [sgnv, this.1, this.2]
    have hR : -((spt (x (π k)) ∩ R).card : ℤ) ≤ ∑ i ∈ R \ U k, sgnv (x (π k)) (g (π k)) i := by
      have := hge (R \ U k)
      have hsub : (spt (x (π k)) ∩ (R \ U k)).card ≤ (spt (x (π k)) ∩ R).card :=
        card_le_card (inter_subset_inter_left sdiff_subset)
      have : -((spt (x (π k)) ∩ R).card : ℤ) ≤ -((spt (x (π k)) ∩ (R \ U k)).card : ℤ) := by
        exact_mod_cast neg_le_neg (by exact_mod_cast hsub)
      linarith
    have h3 : ((spt (x (π k)) ∩ R).card : ℤ) ≤ r₀ := by exact_mod_cast hE3 (π k)
    have hs : (s : ℤ) ≤ (U k).card := by exact_mod_cast hUs k
    have hhi : (ones (x (π k)) : ℤ) ≤ u := by exact_mod_cast hE1hi (π k)
    have key : (s : ℤ) - r₀ ≤ ∑ i ∈ A.biUnion U, sgnv (x (π k)) (g (π k)) i := by
      rw [hsplit, hUk]; linarith
    have := mul_le_mul_of_nonneg_left key hw0.le
    nlinarith

end Signed
end SuperGap
