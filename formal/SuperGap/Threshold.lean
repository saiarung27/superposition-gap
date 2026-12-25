import SuperGap.Lower
import Mathlib.Analysis.MeanInequalities
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false

/-!
# Theorem A: threshold readout still needs about `m log₂ m` bits

The output code is random with independent Bernoulli(`p`) entries (`Wt`, from `Lower.lean`).
A network's outputs `y k` are read by any fixed capture relation `cap`. The network reads
correctly when output `k` captures exactly the column `c (π k)`. The bound below holds for every
capture relation, so in particular for the threshold rule of Adler and Shavit (`thr`).
-/

section Threshold
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
open Classical

/-- The outputs `y` read the code `c` correctly: output `k` captures column `j` iff `j = π k`. -/
def Reads (cap : (δ → ℤ) → (δ → Bool) → Prop) (y : κ → δ → ℤ) (π : Equiv.Perm κ)
    (c : κ → δ → Bool) : Prop :=
  ∀ k j, cap (y k) (c j) ↔ j = π k

/-- Columns captured by output `k` and by no other output. -/
def Tset (cap : (δ → ℤ) → (δ → Bool) → Prop) (y : κ → δ → ℤ) (k : κ) (x : δ → Bool) : Prop :=
  cap (y k) x ∧ ∀ l, l ≠ k → ¬ cap (y l) x

/-- Probability that a random column lies in `Tset cap y k`. -/
noncomputable def muT (p : ℝ) (cap : (δ → ℤ) → (δ → Bool) → Prop) (y : κ → δ → ℤ) (k : κ) : ℝ :=
  ∑ x : δ → Bool, wt p x * if Tset cap y k x then 1 else 0

lemma reads_mem {cap : (δ → ℤ) → (δ → Bool) → Prop} {y : κ → δ → ℤ} {π : Equiv.Perm κ}
    {c : κ → δ → Bool} (h : Reads cap y π c) (j : κ) : Tset cap y (π.symm j) (c j) := by
  refine ⟨(h _ _).2 (by simp), fun l hl hc => hl ?_⟩
  have := (h l j).1 hc
  rw [this, Equiv.symm_apply_apply]

/-- Step 3 of the proof, as an inequality: for fixed outputs, the chance of reading correctly is
at most the product of the `muT`. -/
lemma reads_le_prod {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (cap : (δ → ℤ) → (δ → Bool) → Prop)
    (y : κ → δ → ℤ) (π : Equiv.Perm κ) :
    ∑ c : κ → δ → Bool, Wt p c * (if Reads cap y π c then 1 else 0) ≤ ∏ k, muT p cap y k := by
  have hpt : ∀ c : κ → δ → Bool, Wt p c * (if Reads cap y π c then 1 else 0)
      ≤ ∏ j, (wt p (c j) * if Tset cap y (π.symm j) (c j) then 1 else 0) := by
    intro c
    by_cases h : Reads cap y π c
    · rw [if_pos h, mul_one, Wt]
      refine le_of_eq (prod_congr rfl fun j _ => ?_)
      rw [if_pos (reads_mem h j), mul_one]
    · rw [if_neg h, mul_zero]
      exact prod_nonneg fun j _ => mul_nonneg (wt_nonneg h0 h1 _) (by split_ifs <;> norm_num)
  refine (sum_le_sum fun c _ => hpt c).trans (le_of_eq ?_)
  rw [sum_prod (fun j x => wt p x * if Tset cap y (π.symm j) x then 1 else 0)]
  exact Equiv.prod_comp π.symm (fun k => muT p cap y k)

/-- Step 4: the sets `Tset cap y k` are disjoint, so their probabilities add up to at most 1. -/
lemma sum_muT_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (cap : (δ → ℤ) → (δ → Bool) → Prop)
    (y : κ → δ → ℤ) : ∑ k, muT p cap y k ≤ 1 := by
  unfold muT
  rw [sum_comm]
  have hx : ∀ x : δ → Bool, (∑ k, (if Tset cap y k x then (1 : ℝ) else 0)) ≤ 1 := by
    intro x
    rw [sum_boole]
    have : (univ.filter fun k => Tset cap y k x).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      simp only [mem_filter, mem_univ, true_and] at ha hb
      by_contra hab
      exact ha.2 b (Ne.symm hab) hb.1
    exact_mod_cast this
  calc ∑ x : δ → Bool, ∑ k, wt p x * (if Tset cap y k x then (1 : ℝ) else 0)
      = ∑ x : δ → Bool, wt p x * ∑ k, (if Tset cap y k x then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]
    _ ≤ ∑ x : δ → Bool, wt p x * 1 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (wt_nonneg h0 h1 x)
    _ = 1 := by simp [wt_sum]

lemma muT_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (cap : (δ → ℤ) → (δ → Bool) → Prop)
    (y : κ → δ → ℤ) (k : κ) : 0 ≤ muT p cap y k :=
  sum_nonneg fun x _ => mul_nonneg (wt_nonneg h0 h1 x) (by split_ifs <;> norm_num)

/-- Step 5 (AM–GM): `m` nonnegative numbers adding up to at most 1 have product at most `m⁻ᵐ`. -/
lemma prod_le_inv_pow (z : κ → ℝ) (hz : ∀ k, 0 ≤ z k) (hs : ∑ k, z k ≤ 1) :
    ∏ k, z k ≤ ((Fintype.card κ : ℝ)⁻¹) ^ Fintype.card κ := by
  set m := Fintype.card κ with hm
  rcases Nat.eq_zero_or_pos m with h | h
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (hm ▸ h)
    simp [h, Finset.univ_eq_empty]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h
  have hw : ∑ _k : κ, (m : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, ← hm, nsmul_eq_mul]; field_simp
  have amgm := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (m : ℝ)⁻¹) z
    (fun _ _ => by positivity) hw (fun k _ => hz k)
  have hr : ∑ k, (m : ℝ)⁻¹ * z k ≤ (m : ℝ)⁻¹ := by
    rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hs
  have hg : 0 ≤ ∏ k, z k ^ (m : ℝ)⁻¹ := prod_nonneg fun k _ => Real.rpow_nonneg (hz k) _
  calc ∏ k, z k = ∏ k, (z k ^ (m : ℝ)⁻¹) ^ m := by
        refine prod_congr rfl fun k _ => ?_
        rw [Real.rpow_inv_natCast_pow (hz k) h.ne']
    _ = (∏ k, z k ^ (m : ℝ)⁻¹) ^ m := by rw [prod_pow]
    _ ≤ ((m : ℝ)⁻¹) ^ m := pow_le_pow_left₀ hg (amgm.trans hr) m

lemma ite_exists_le {ι : Type*} (S : Finset ι) (P : ι → Prop) :
    (if ∃ N ∈ S, P N then (1 : ℝ) else 0) ≤ ∑ N ∈ S, if P N then (1 : ℝ) else 0 := by
  split_ifs with h
  · obtain ⟨N, hN, hP⟩ := h
    have := single_le_sum (f := fun N => if P N then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) hN
    simpa [hP] using this
  · exact sum_nonneg fun i _ => by split_ifs <;> norm_num

/-- **Theorem A.** For any fixed input code, any fixed way `rd` of turning a network's output into
the readout vector, and any capture relation: the probability (over the random output code) that
some network of size at most `B` reads correctly is at most `2^B · m⁻ᵐ`. -/
theorem thresholdA {D n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (B : ℕ)
    (cap : (δ → ℤ) → (δ → Bool) → Prop) (rd : (Fin n → ℤ) → δ → ℤ) (inp : κ → Fin n → ℤ)
    (π : Equiv.Perm κ) :
    ∑ c : κ → δ → Bool, Wt p c *
        (if ∃ N ∈ nets D n B, Reads cap (fun k => rd (N.eval (inp k))) π c then 1 else 0)
      ≤ 2 ^ B * ((Fintype.card κ : ℝ)⁻¹) ^ Fintype.card κ := by
  set M := ((Fintype.card κ : ℝ)⁻¹) ^ Fintype.card κ
  have hWt : ∀ c : κ → δ → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  have hM : 0 ≤ M := by positivity
  calc ∑ c : κ → δ → Bool, Wt p c *
        (if ∃ N ∈ nets D n B, Reads cap (fun k => rd (N.eval (inp k))) π c then 1 else 0)
      ≤ ∑ c : κ → δ → Bool, Wt p c * ∑ N ∈ nets D n B,
          (if Reads cap (fun k => rd (N.eval (inp k))) π c then (1 : ℝ) else 0) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (ite_exists_le _ _) (hWt c)
    _ = ∑ N ∈ nets D n B, ∑ c : κ → δ → Bool, Wt p c *
          (if Reads cap (fun k => rd (N.eval (inp k))) π c then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _N ∈ nets D n B, M := by
        refine sum_le_sum fun N _ => (reads_le_prod h0 h1 cap _ π).trans ?_
        exact prod_le_inv_pow _ (muT_nonneg h0 h1 cap _) (sum_muT_le h0 h1 cap _)
    _ = (nets D n B).card * M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ B * M := mul_le_mul_of_nonneg_right (card_nets D n B) hM

/-- The threshold rule of Adler and Shavit: a nonzero column `x` is captured by `y` when its
overlap with `y` is at least half its number of ones. -/
def thr (y : δ → ℤ) (x : δ → Bool) : Prop :=
  0 < ones x ∧ (ones x : ℤ) ≤ 2 * ∑ j, if x j then y j else 0

/-- Theorem A for the threshold rule, as a bit count: if some network of size at most `B` reads
correctly with probability at least `1/2`, then `m · log₂ m ≤ B + 1`. -/
theorem thresholdA_bits {D n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (B : ℕ)
    (rd : (Fin n → ℤ) → δ → ℤ) (inp : κ → Fin n → ℤ) (π : Equiv.Perm κ)
    (hpos : 0 < Fintype.card κ)
    (hprob : (1 / 2 : ℝ) ≤ ∑ c : κ → δ → Bool, Wt p c *
        (if ∃ N ∈ nets D n B, Reads thr (fun k => rd (N.eval (inp k))) π c then 1 else 0)) :
    (Fintype.card κ : ℝ) * Real.logb 2 (Fintype.card κ) ≤ B + 1 := by
  set m := Fintype.card κ with hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos
  have hA := hprob.trans (thresholdA (D := D) h0 h1 B thr rd inp π)
  rw [← hm] at hA
  -- 1/2 ≤ 2^B · m⁻ᵐ, so m^m ≤ 2^(B+1)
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

end Threshold
end SuperGap
