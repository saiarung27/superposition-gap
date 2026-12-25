import SuperGap.ThresholdCMain
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem C's network as a `Net`, with its bit cost

`netC W θ w` is a network of depth 2 and width `n + n` in the model of `Count.lean`. On an input
whose first `n` coordinates are `x`, its first `n` output coordinates are
`w · (relu(a - θ + 1) - relu(a - θ))` with `a = W x` (`netC_eval`). When `W` has entries in
`{0, 1}`, its bit cost is at most `3 · 2 · (2n) · (2n+1) + 8n · log₂ M`, where `M` bounds `θ`
and `w` (`netC_size`). So Theorem C's network lies in `nets 2 (n+n) B` with
`B = O(n² + n log M)`: the same model as Theorem A.
-/

section NetC
variable {n : ℕ}

/-- Layer 0: two copies of `W x`, with biases `1 - θ` and `-θ`. Layer 1: `w` times their
difference in the first half, zero in the second half. -/
def netC (W : Fin n → Fin n → ℤ) (θ w : ℤ) : Net 2 (n + n) := fun e =>
  match e with
  | (l, i, j) =>
    if l = 0 then
      Fin.addCases
        (fun a => match j with
          | none => 1 - θ
          | some jj => Fin.addCases (fun b => W a b) (fun _ => 0) jj)
        (fun a => match j with
          | none => -θ
          | some jj => Fin.addCases (fun b => W a b) (fun _ => 0) jj) i
    else
      Fin.addCases
        (fun a => match j with
          | none => 0
          | some jj => Fin.addCases (fun b => if b = a then w else 0)
              (fun b => if b = a then -w else 0) jj)
        (fun _ => 0) i


section Vals
variable (W : Fin n → Fin n → ℤ) (θ w : ℤ)
private lemma h10 : (1 : Fin 2) ≠ 0 := by decide
lemma v0LL (a b : Fin n) : netC W θ w (0, Fin.castAdd n a, some (Fin.castAdd n b)) = W a b := by
  simp only [netC, if_true, Fin.addCases_left]
lemma v0LR (a b : Fin n) : netC W θ w (0, Fin.castAdd n a, some (Fin.natAdd n b)) = 0 := by
  simp only [netC, if_true, Fin.addCases_left, Fin.addCases_right]
lemma v0LN (a : Fin n) : netC W θ w (0, Fin.castAdd n a, none) = 1 - θ := by
  simp only [netC, if_true, Fin.addCases_left]
lemma v0RL (a b : Fin n) : netC W θ w (0, Fin.natAdd n a, some (Fin.castAdd n b)) = W a b := by
  simp only [netC, if_true, Fin.addCases_left, Fin.addCases_right]
lemma v0RR (a b : Fin n) : netC W θ w (0, Fin.natAdd n a, some (Fin.natAdd n b)) = 0 := by
  simp only [netC, if_true, Fin.addCases_right]
lemma v0RN (a : Fin n) : netC W θ w (0, Fin.natAdd n a, none) = -θ := by
  simp only [netC, if_true, Fin.addCases_right]
lemma v1LL (a b : Fin n) :
    netC W θ w (1, Fin.castAdd n a, some (Fin.castAdd n b)) = if b = a then w else 0 := by
  simp only [netC, h10, if_false, Fin.addCases_left]
lemma v1LR (a b : Fin n) :
    netC W θ w (1, Fin.castAdd n a, some (Fin.natAdd n b)) = if b = a then -w else 0 := by
  simp only [netC, h10, if_false, Fin.addCases_left, Fin.addCases_right]
lemma v1LN (a : Fin n) : netC W θ w (1, Fin.castAdd n a, none) = 0 := by
  simp only [netC, h10, if_false, Fin.addCases_left]
lemma v1R (a : Fin n) (k : Option (Fin (n + n))) : netC W θ w (1, Fin.natAdd n a, k) = 0 := by
  simp only [netC, h10, if_false, Fin.addCases_right]
end Vals

lemma relu_diff01 (a θ w : ℤ) (hw : 0 ≤ w) :
    relu (w * relu (a - θ + 1) + -w * relu (a - θ)) = w * (relu (a - θ + 1) - relu (a - θ)) := by
  have h := relu_step a θ
  have h01 : 0 ≤ relu (a - θ + 1) - relu (a - θ) := by rw [h]; split_ifs <;> norm_num
  unfold relu at h01 ⊢
  rw [max_eq_left (by nlinarith)]; ring

/-- The first `n` outputs of `netC` are the outputs of Theorem C's network. -/
theorem netC_eval (W : Fin n → Fin n → ℤ) (θ w : ℤ) (hw : 0 ≤ w) (z : Fin (n + n) → ℤ)
    (j : Fin n) :
    (netC W θ w).eval z (Fin.castAdd n j)
      = w * (relu ((∑ b, W j b * z (Fin.castAdd n b)) - θ + 1)
          - relu ((∑ b, W j b * z (Fin.castAdd n b)) - θ)) := by
  set a := ∑ b, W j b * z (Fin.castAdd n b)
  have hl0 : ∀ y : Fin (n + n) → ℤ, layer (fun i k => netC W θ w (0, i, k)) y
      = fun i => Fin.addCases
          (fun c => relu ((∑ b, W c b * y (Fin.castAdd n b)) + (1 - θ)))
          (fun c => relu ((∑ b, W c b * y (Fin.castAdd n b)) + -θ)) i := by
    intro y; funext i
    induction i using Fin.addCases with
    | left c =>
      simp only [layer, Fin.sum_univ_add, v0LL, v0LR, v0LN, zero_mul, sum_const_zero, add_zero,
        Fin.addCases_left]
    | right c =>
      simp only [layer, Fin.sum_univ_add, v0RL, v0RR, v0RN, zero_mul, sum_const_zero, add_zero,
        Fin.addCases_right]
  have hl1 : ∀ y : Fin (n + n) → ℤ,
      layer (fun i k => netC W θ w (1, i, k)) y (Fin.castAdd n j)
        = relu (w * y (Fin.castAdd n j) + -w * y (Fin.natAdd n j)) := by
    intro y
    simp only [layer, Fin.sum_univ_add, v1LL, v1LR, v1LN, add_zero]
    congr 1
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have heval : (netC W θ w).eval z
      = layer (fun i k => netC W θ w (1, i, k)) (layer (fun i k => netC W θ w (0, i, k)) z) := by
    simp [Net.eval, List.finRange_succ, List.finRange_zero]
  rw [heval, hl1, hl0]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have := relu_diff01 a θ w hw
  rw [show a - θ + 1 = a + (1 - θ) by ring, show a - θ = a + -θ by ring] at this
  rw [this]; ring_nf

lemma cost_le_three {a : ℤ} (h : a = 0 ∨ a = 1 ∨ a = -1) : cost a ≤ 3 := by
  rcases h with rfl | rfl | rfl <;> simp [cost]

lemma cost_le_log {a : ℤ} {M : ℕ} (h : a.natAbs ≤ M) : cost a ≤ 3 + 2 * Nat.log 2 M := by
  unfold cost; split_ifs
  · omega
  · have := Nat.log_mono_right (b := 2) h; omega

/-- Bit cost of `netC` when `W` is a 0/1 matrix and `|θ|, |1 - θ|, |w| ≤ M`. -/
theorem netC_size (W : Fin n → Fin n → ℤ) (hW : ∀ a b, W a b = 0 ∨ W a b = 1) (θ w : ℤ) (M : ℕ)
    (hθ : (1 - θ).natAbs ≤ M) (hθ' : θ.natAbs ≤ M) (hw : w.natAbs ≤ M) :
    (netC W θ w).size ≤ 3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 M) := by
  classical
  set N := netC W θ w
  set big : Finset (Fin 2 × Fin (n + n) × Option (Fin (n + n))) :=
    (univ.image fun i : Fin (n + n) => ((0 : Fin 2), i, (none : Option (Fin (n + n)))))
      ∪ (univ.image fun a : Fin n => ((1 : Fin 2), Fin.castAdd n a, some (Fin.castAdd n a)))
      ∪ (univ.image fun a : Fin n => ((1 : Fin 2), Fin.castAdd n a, some (Fin.natAdd n a)))
  have hbig : big.card ≤ 4 * n := by
    have h1 : (univ.image fun i : Fin (n + n) =>
        ((0 : Fin 2), i, (none : Option (Fin (n + n))))).card ≤ n + n :=
      card_image_le.trans (by simp)
    have h2 : (univ.image fun a : Fin n =>
        ((1 : Fin 2), Fin.castAdd n a, some (Fin.castAdd n a))).card ≤ n :=
      card_image_le.trans (by simp)
    have h3 : (univ.image fun a : Fin n =>
        ((1 : Fin 2), Fin.castAdd n a, some (Fin.natAdd n a))).card ≤ n :=
      card_image_le.trans (by simp)
    have := card_union_le (univ.image fun i : Fin (n + n) =>
        ((0 : Fin 2), i, (none : Option (Fin (n + n)))))
      (univ.image fun a : Fin n => ((1 : Fin 2), Fin.castAdd n a, some (Fin.castAdd n a)))
    have := card_union_le ((univ.image fun i : Fin (n + n) =>
        ((0 : Fin 2), i, (none : Option (Fin (n + n)))))
      ∪ (univ.image fun a : Fin n => ((1 : Fin 2), Fin.castAdd n a, some (Fin.castAdd n a))))
      (univ.image fun a : Fin n => ((1 : Fin 2), Fin.castAdd n a, some (Fin.natAdd n a)))
    simp only [big]; omega
  -- every entry outside `big` has cost at most 3
  have hsmall : ∀ e, e ∉ big → cost (N e) ≤ 3 := by
    rintro ⟨l, i, k⟩ he
    apply cost_le_three
    simp only [big, mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at he
    obtain ⟨⟨he0, he1⟩, he2⟩ := he
    have hl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    rcases hl with rfl | rfl
    · induction i using Fin.addCases with
      | left a =>
        cases k with
        | none => exact absurd rfl (he0 (Fin.castAdd n a))
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, v0LL]; rcases hW a b with h | h <;> simp [h]
          | right b => simp only [N, v0LR]; simp
      | right a =>
        cases k with
        | none => exact absurd rfl (he0 (Fin.natAdd n a))
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, v0RL]; rcases hW a b with h | h <;> simp [h]
          | right b => simp only [N, v0RR]; simp
    · induction i using Fin.addCases with
      | left a =>
        cases k with
        | none => simp only [N, v1LN]; simp
        | some jj =>
          induction jj using Fin.addCases with
          | left b =>
            have : b ≠ a := fun hb => he1 a (by subst hb; rfl)
            simp only [N, v1LL, this, if_false]; simp
          | right b =>
            have : b ≠ a := fun hb => he2 a (by subst hb; rfl)
            simp only [N, v1LR, this, if_false]; simp
      | right a => simp only [N, v1R]; simp
  have hall : ∀ e, cost (N e) ≤ 3 + 2 * Nat.log 2 M := by
    rintro ⟨l, i, k⟩
    apply cost_le_log
    have hl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    rcases hl with rfl | rfl
    · induction i using Fin.addCases with
      | left a =>
        cases k with
        | none => simp only [N, v0LN]; exact hθ
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, v0LL]; rcases hW a b with h | h <;> simp [h] <;> omega
          | right b => simp only [N, v0LR]; simp
      | right a =>
        cases k with
        | none => simp only [N, v0RN]; simpa using hθ'
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, v0RL]; rcases hW a b with h | h <;> simp [h] <;> omega
          | right b => simp only [N, v0RR]; simp
    · induction i using Fin.addCases with
      | left a =>
        cases k with
        | none => simp only [N, v1LN]; simp
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, v1LL]; split_ifs <;> simp [hw]
          | right b => simp only [N, v1LR]; split_ifs <;> simp [hw]
      | right a => simp only [N, v1R]; simp
  have hcard : Fintype.card (Fin 2 × Fin (n + n) × Option (Fin (n + n))) = 2 * (n + n) * (n + n + 1) := by
    simp [Fintype.card_prod, Fintype.card_option]; ring
  calc N.size = ∑ e, cost (N e) := rfl
    _ ≤ ∑ e, (3 + if e ∈ big then 2 * Nat.log 2 M else 0) := by
        refine sum_le_sum fun e _ => ?_
        by_cases h : e ∈ big
        · rw [if_pos h]; exact hall e
        · rw [if_neg h]; simpa using hsmall e h
    _ = 3 * Fintype.card (Fin 2 × Fin (n + n) × Option (Fin (n + n)))
        + big.card * (2 * Nat.log 2 M) := by
        rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_ite_mem, univ_inter, sum_const,
          smul_eq_mul]; ring
    _ ≤ 3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 M) := by
        rw [hcard]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbig) _

end NetC

section Bridge
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The input of the `Net`: the superposed input `x` in the first half, zeros in the second. -/
def embedIn (U : κ → Finset (Fin n)) (h : κ → Finset (Fin n)) (A : Finset κ) : Fin (n + n) → ℤ :=
  Fin.addCases (fun b => xin h A b) (fun _ => 0)

/-- The `Net` computes Theorem C's network exactly: its first `n` outputs are `yout`. -/
theorem netC_yout (U h : κ → Finset (Fin n)) (K : ℕ) (w : ℤ) (hw : 0 ≤ w) (A : Finset κ)
    (j : Fin n) :
    (netC (Wm U h) K w).eval (embedIn U h A) (Fin.castAdd n j) = yout U h K w A j := by
  rw [netC_eval (Wm U h) K w hw (embedIn U h A) j]
  simp only [embedIn, Fin.addCases_left, yout, aval]

lemma Wm_01 (U h : κ → Finset (Fin n)) (a b : Fin n) : Wm U h a b = 0 ∨ Wm U h a b = 1 := by
  unfold Wm; split_ifs <;> simp

/-- **Theorem C's network is in the model of Theorem A**, with
`size ≤ 3 · 2 · (2n) · (2n+1) + 8n · log₂ M` when `K, |1 - K|, |w| ≤ M`. -/
theorem netC_mem_nets (U h : κ → Finset (Fin n)) (K : ℕ) (w : ℤ) (M : ℕ)
    (hK : (1 - (K : ℤ)).natAbs ≤ M) (hK' : K ≤ M) (hw : w.natAbs ≤ M) :
    netC (Wm U h) K w ∈ nets 2 (n + n) (3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 M)) :=
  mem_nets.mpr (netC_size (Wm U h) (Wm_01 U h) K w M hK (by simpa using hK') hw)

end Bridge
end SuperGap
