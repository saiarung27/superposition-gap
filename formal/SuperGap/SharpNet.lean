import SuperGap.SharpMain
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem D, part 4: the network as a `Net`, and the matching impossibility

* `netD W θ w` is `netC` with its own output weight `w a` at every position `a`.
* `netD_youtD`: it computes the network of Theorem D exactly.
* `zero_pattern_fails`: if some pattern is all zeros, no function of the input, so no network of
  any size, is read correctly.
* `Pr_no_zero`: the exact probability that no pattern is all zeros.
-/

section NetD
variable {n : ℕ}

/-- Layer 0: two copies of `W x`, with biases `1 - θ` and `-θ`. Layer 1: `w` times their
difference in the first half, zero in the second half. -/
def netD (W : Fin n → Fin n → ℤ) (θ : ℤ) (w : Fin n → ℤ) : Net 2 (n + n) := fun e =>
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
          | some jj => Fin.addCases (fun b => if b = a then w a else 0)
              (fun b => if b = a then -(w a) else 0) jj)
        (fun _ => 0) i


section Vals
variable (W : Fin n → Fin n → ℤ) (θ : ℤ) (w : Fin n → ℤ)
private lemma h10' : (1 : Fin 2) ≠ 0 := by decide
lemma dv0LL (a b : Fin n) : netD W θ w (0, Fin.castAdd n a, some (Fin.castAdd n b)) = W a b := by
  simp only [netD, if_true, Fin.addCases_left]
lemma dv0LR (a b : Fin n) : netD W θ w (0, Fin.castAdd n a, some (Fin.natAdd n b)) = 0 := by
  simp only [netD, if_true, Fin.addCases_left, Fin.addCases_right]
lemma dv0LN (a : Fin n) : netD W θ w (0, Fin.castAdd n a, none) = 1 - θ := by
  simp only [netD, if_true, Fin.addCases_left]
lemma dv0RL (a b : Fin n) : netD W θ w (0, Fin.natAdd n a, some (Fin.castAdd n b)) = W a b := by
  simp only [netD, if_true, Fin.addCases_left, Fin.addCases_right]
lemma dv0RR (a b : Fin n) : netD W θ w (0, Fin.natAdd n a, some (Fin.natAdd n b)) = 0 := by
  simp only [netD, if_true, Fin.addCases_right]
lemma dv0RN (a : Fin n) : netD W θ w (0, Fin.natAdd n a, none) = -θ := by
  simp only [netD, if_true, Fin.addCases_right]
lemma dv1LL (a b : Fin n) :
    netD W θ w (1, Fin.castAdd n a, some (Fin.castAdd n b)) = if b = a then w a else 0 := by
  simp only [netD, h10', if_false, Fin.addCases_left]
lemma dv1LR (a b : Fin n) :
    netD W θ w (1, Fin.castAdd n a, some (Fin.natAdd n b)) = if b = a then -(w a) else 0 := by
  simp only [netD, h10', if_false, Fin.addCases_left, Fin.addCases_right]
lemma dv1LN (a : Fin n) : netD W θ w (1, Fin.castAdd n a, none) = 0 := by
  simp only [netD, h10', if_false, Fin.addCases_left]
lemma dv1R (a : Fin n) (k : Option (Fin (n + n))) : netD W θ w (1, Fin.natAdd n a, k) = 0 := by
  simp only [netD, h10', if_false, Fin.addCases_right]
end Vals

/-- The first `n` outputs of `netD` are the outputs of Theorem C's network. -/
theorem netD_eval (W : Fin n → Fin n → ℤ) (θ : ℤ) (w : Fin n → ℤ) (hw : ∀ i, 0 ≤ w i) (z : Fin (n + n) → ℤ)
    (j : Fin n) :
    (netD W θ w).eval z (Fin.castAdd n j)
      = w j * (relu ((∑ b, W j b * z (Fin.castAdd n b)) - θ + 1)
          - relu ((∑ b, W j b * z (Fin.castAdd n b)) - θ)) := by
  set a := ∑ b, W j b * z (Fin.castAdd n b)
  have hl0 : ∀ y : Fin (n + n) → ℤ, layer (fun i k => netD W θ w (0, i, k)) y
      = fun i => Fin.addCases
          (fun c => relu ((∑ b, W c b * y (Fin.castAdd n b)) + (1 - θ)))
          (fun c => relu ((∑ b, W c b * y (Fin.castAdd n b)) + -θ)) i := by
    intro y; funext i
    induction i using Fin.addCases with
    | left c =>
      simp only [layer, Fin.sum_univ_add, dv0LL, dv0LR, dv0LN, zero_mul, sum_const_zero, add_zero,
        Fin.addCases_left]
    | right c =>
      simp only [layer, Fin.sum_univ_add, dv0RL, dv0RR, dv0RN, zero_mul, sum_const_zero, add_zero,
        Fin.addCases_right]
  have hl1 : ∀ y : Fin (n + n) → ℤ,
      layer (fun i k => netD W θ w (1, i, k)) y (Fin.castAdd n j)
        = relu (w j * y (Fin.castAdd n j) + -(w j) * y (Fin.natAdd n j)) := by
    intro y
    simp only [layer, Fin.sum_univ_add, dv1LL, dv1LR, dv1LN, add_zero]
    congr 1
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have heval : (netD W θ w).eval z
      = layer (fun i k => netD W θ w (1, i, k)) (layer (fun i k => netD W θ w (0, i, k)) z) := by
    simp [Net.eval, List.finRange_succ, List.finRange_zero]
  rw [heval, hl1, hl0]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have := relu_diff01 a θ (w j) (hw j)
  rw [show a - θ + 1 = a + (1 - θ) by ring, show a - θ = a + -θ by ring] at this
  rw [this]; ring_nf

/-- Bit cost of `netD` when `W` is a 0/1 matrix and `|θ|, |1 - θ|, |w| ≤ M`. -/
theorem netD_size (W : Fin n → Fin n → ℤ) (hW : ∀ a b, W a b = 0 ∨ W a b = 1) (θ : ℤ) (w : Fin n → ℤ) (M : ℕ)
    (hθ : (1 - θ).natAbs ≤ M) (hθ' : θ.natAbs ≤ M) (hw : ∀ i, (w i).natAbs ≤ M) :
    (netD W θ w).size ≤ 3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 M) := by
  classical
  set N := netD W θ w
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
          | left b => simp only [N, dv0LL]; rcases hW a b with h | h <;> simp [h]
          | right b => simp only [N, dv0LR]; simp
      | right a =>
        cases k with
        | none => exact absurd rfl (he0 (Fin.natAdd n a))
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, dv0RL]; rcases hW a b with h | h <;> simp [h]
          | right b => simp only [N, dv0RR]; simp
    · induction i using Fin.addCases with
      | left a =>
        cases k with
        | none => simp only [N, dv1LN]; simp
        | some jj =>
          induction jj using Fin.addCases with
          | left b =>
            have : b ≠ a := fun hb => he1 a (by subst hb; rfl)
            simp only [N, dv1LL, this, if_false]; simp
          | right b =>
            have : b ≠ a := fun hb => he2 a (by subst hb; rfl)
            simp only [N, dv1LR, this, if_false]; simp
      | right a => simp only [N, dv1R]; simp
  have hall : ∀ e, cost (N e) ≤ 3 + 2 * Nat.log 2 M := by
    rintro ⟨l, i, k⟩
    apply cost_le_log
    have hl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    rcases hl with rfl | rfl
    · induction i using Fin.addCases with
      | left a =>
        cases k with
        | none => simp only [N, dv0LN]; exact hθ
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, dv0LL]; rcases hW a b with h | h <;> simp [h] <;> omega
          | right b => simp only [N, dv0LR]; simp
      | right a =>
        cases k with
        | none => simp only [N, dv0RN]; simpa using hθ'
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, dv0RL]; rcases hW a b with h | h <;> simp [h] <;> omega
          | right b => simp only [N, dv0RR]; simp
    · induction i using Fin.addCases with
      | left a =>
        cases k with
        | none => simp only [N, dv1LN]; simp
        | some jj =>
          induction jj using Fin.addCases with
          | left b => simp only [N, dv1LL]; split_ifs <;> simp [hw]
          | right b => simp only [N, dv1LR]; split_ifs <;> simp [hw]
      | right a => simp only [N, dv1R]; simp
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

end NetD

section BridgeD
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Input of the network: the superposed input in the first half, zeros in the second. -/
def inpD (h : κ → Fin n → Bool) (A : Finset κ) : Fin (n + n) → ℤ :=
  Fin.addCases (fun b => ∑ k ∈ A, if h k b = true then 1 else 0) (fun _ => 0)

theorem netD_youtD (Fs : Finset (Fin n)) (U : κ → Finset (Fin n)) (h : κ → Fin n → Bool)
    (K : ℕ) (w : ℤ) (hw : 0 ≤ w) (A : Finset κ) (j : Fin n) :
    (netD (Wm U fun k => supp (h k)) K (wv Fs w)).eval (inpD h A) (Fin.castAdd n j)
      = youtD Fs U (fun k => supp (h k)) K w A j := by
  rw [netD_eval _ K _ (fun i => by unfold wv; split_ifs <;> omega) (inpD h A) j]
  have : ∀ b, inpD h A (Fin.castAdd n b) = xin (fun k => supp (h k)) A b := fun b => by
    simp only [inpD, Fin.addCases_left, xin]
    exact sum_congr rfl fun k _ => by simp [supp]
  simp only [this, youtD, aval]

theorem netD_mem_nets (Fs : Finset (Fin n)) (U h : κ → Finset (Fin n)) (K : ℕ) (w : ℤ) (M : ℕ)
    (hM : 1 ≤ M) (hK : K ≤ M) (hw : w.natAbs ≤ M) :
    netD (Wm U h) K (wv Fs w)
      ∈ nets 2 (n + n) (3 * (2 * (n + n) * (n + n + 1)) + 4 * n * (2 * Nat.log 2 M)) :=
  mem_nets.mpr (netD_size (Wm U h) (Wm_01 U h) K _ M (by omega) (by simpa using hK)
    (fun i => by unfold wv; split_ifs; exacts [by simpa using hM, hw]))

end BridgeD

section Zero
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- An all-zero pattern defeats every network: whatever the output `y`, the active set `{π⁻¹ j}`
is read wrongly. -/
theorem zero_pattern_fails (c : κ → δ → Bool) (π : Equiv.Perm κ) (y : Finset κ → δ → ℤ)
    (hz : ∃ j, ones (c j) = 0) :
    ∃ A : Finset κ, A.card ≤ 1 ∧ ¬ ∀ j, thr (y A) (c j) ↔ j ∈ A.image π := by
  obtain ⟨j, hj⟩ := hz
  refine ⟨{π.symm j}, by simp, fun H => ?_⟩
  have h1 : thr (y {π.symm j}) (c j) := (H j).mpr (by simp)
  exact absurd h1.1 (by omega)

lemma ones_eq_zero (x : δ → Bool) : ones x = 0 ↔ x = fun _ => false := by
  unfold ones; rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h; funext i; simpa using h (mem_univ i)
  · rintro rfl i _; simp

lemma wt_nonzero (p : ℝ) :
    ∑ x : δ → Bool, wt p x * (if ones x = 0 then 0 else 1) = 1 - (1 - p) ^ Fintype.card δ := by
  have h1 : ∑ x : δ → Bool, wt p x = 1 := wt_sum p
  have h2 : ∑ x : δ → Bool, wt p x * (if ones x = 0 then 1 else 0)
      = (1 - p) ^ Fintype.card δ := by
    rw [sum_eq_single (fun _ => false)]
    · rw [if_pos ((ones_eq_zero _).mpr rfl), mul_one]; simp [wt, card_univ]
    · intro x _ hx; rw [if_neg (fun h => hx ((ones_eq_zero x).mp h)), mul_zero]
    · simp
  have h3 : ∑ x : δ → Bool, wt p x * (if ones x = 0 then 0 else 1)
      = ∑ x : δ → Bool, wt p x - ∑ x : δ → Bool, wt p x * (if ones x = 0 then 1 else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [h3, h1, h2]

/-- Probability that no pattern is all zeros: exactly `(1 - (1-p)ⁿ)^m`. -/
theorem Pr_no_zero (p : ℝ) :
    Pr p (fun c : κ → δ → Bool => ¬ ∃ j, ones (c j) = 0)
      = (1 - (1 - p) ^ Fintype.card δ) ^ Fintype.card κ := by
  classical
  have : ∀ c : κ → δ → Bool, Wt p c * (if ¬ ∃ j, ones (c j) = 0 then (1:ℝ) else 0)
      = ∏ j, (wt p (c j) * (if ones (c j) = 0 then 0 else 1)) := by
    intro c; rw [prod_mul_distrib]; unfold Wt; congr 1
    by_cases h : ∃ j, ones (c j) = 0
    · obtain ⟨j, hj⟩ := h
      rw [if_neg (not_not.mpr ⟨j, hj⟩)]
      exact (prod_eq_zero (mem_univ j) (by rw [if_pos hj])).symm
    · rw [if_pos h]; push_neg at h
      exact (prod_eq_one fun j _ => by rw [if_neg (h j)]).symm
  rw [Pr_eq, sum_congr rfl fun c _ => this c,
    ← Fintype.prod_sum (fun (_ : κ) (x : δ → Bool) => wt p x * (if ones x = 0 then 0 else 1))]
  rw [prod_congr rfl fun j _ => wt_nonzero p, prod_const, card_univ]

lemma Pr_compl (p : ℝ) (P : (κ → δ → Bool) → Prop) : Pr p P = 1 - Pr p (fun c => ¬ P c) := by
  classical
  have h1 : ∑ c : κ → δ → Bool, Wt p c = 1 := Wt_sum p
  have h3 : Pr p P = ∑ c : κ → δ → Bool, Wt p c - Pr p (fun c => ¬ P c) := by
    unfold Pr
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : P c <;> simp [h]
  rw [h3, h1]

theorem Pr_zero (p : ℝ) :
    Pr p (fun c : κ → δ → Bool => ∃ j, ones (c j) = 0)
      = 1 - (1 - (1 - p) ^ Fintype.card δ) ^ Fintype.card κ := by
  rw [Pr_compl, Pr_no_zero]

end Zero
end SuperGap
