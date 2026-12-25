import SuperGap.SharpDecode
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! # Theorem D, part 2: bounds for the individual events -/

section ColTails
variable {δ : Type*} [Fintype δ] [DecidableEq δ]
open Classical

lemma tail_lo {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) (a : ℕ) :
    ∑ x : δ → Bool, wt p x * (if ones x < a then 1 else 0)
      ≤ Real.exp (p * Fintype.card δ * (l - 1)) / l ^ a := by
  have hb : ∑ x : δ → Bool, wt p x * (if ones x < a then 1 else 0)
      ≤ ∑ x : δ → Bool, wt p x * (l ^ ones x / l ^ a) := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 h1 x)
    split_ifs with h
    · rw [le_div_iff₀ (pow_pos hl0 a), one_mul]; exact pow_le_pow_of_le_one hl0.le hl1 h.le
    · positivity
  refine hb.trans ?_
  simp_rw [← mul_div_assoc]
  rw [← sum_div, wt_moment]
  exact div_le_div_of_nonneg_right (moment_le_exp h0 h1 hl0.le _) (by positivity)

lemma tail_hi {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl1 : 1 ≤ l) (u : ℕ) :
    ∑ x : δ → Bool, wt p x * (if u < ones x then 1 else 0)
      ≤ Real.exp (p * Fintype.card δ * (l - 1)) / l ^ (u + 1) :=
  (upper_tail h0 h1 hl1 (u + 1)).trans
    (div_le_div_of_nonneg_right (moment_le_exp h0 h1 (by linarith) _) (by positivity))

/-- Short and with a one at a given position. -/
lemma tail_pos {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) (a : ℕ) (i : δ) :
    ∑ x : δ → Bool, wt p x * (if ones x < a ∧ x i = true then 1 else 0)
      ≤ 3 * p * (Real.exp (p * Fintype.card δ * (l - 1)) / l ^ a) := by
  have hb : ∑ x : δ → Bool, wt p x * (if ones x < a ∧ x i = true then 1 else 0)
      ≤ ∑ x : δ → Bool, (wt p x * l ^ ones x * (if x i = true then 1 else 0)) / l ^ a := by
    refine sum_le_sum fun x _ => ?_
    rw [mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 h1 x)
    by_cases h : ones x < a ∧ x i = true
    · rw [if_pos h, if_pos h.2, mul_one, le_div_iff₀ (pow_pos hl0 a), one_mul]
      exact pow_le_pow_of_le_one hl0.le hl1 h.1.le
    · rw [if_neg h]; positivity
  refine hb.trans ?_
  rw [← sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hpr : ∀ x : δ → Bool, wt p x * l ^ ones x * (if x i = true then 1 else 0)
      = ∏ j, ((if x j then p * l else 1 - p) * if j = i then (if x j then 1 else 0) else 1) := by
    intro x
    rw [prod_mul_distrib, prod_ite_eq' univ i, if_pos (mem_univ _), ← prod_ite_ones l x, wt,
      ← prod_mul_distrib]
    congr 1
    · refine prod_congr rfl fun j _ => ?_
      split_ifs <;> ring
  simp_rw [hpr]
  have hs := sum_prod (fun (j : δ) (b : Bool) =>
    (if b then p * l else 1 - p) * if j = i then (if b then (1 : ℝ) else 0) else 1)
  rw [hs]
  have hv : ∀ j, ∑ b : Bool, (if b then p * l else 1 - p) *
      (if j = i then (if b then (1 : ℝ) else 0) else 1) = if j = i then p * l else 1 - p + p * l := by
    intro j; by_cases hj : j = i <;> simp [hj]; ring
  simp_rw [hv]
  rw [← mul_prod_erase univ _ (mem_univ i), if_pos rfl,
    prod_congr rfl fun j hj => if_neg (ne_of_mem_erase hj), prod_const, card_erase_of_mem (mem_univ i),
    card_univ]
  set N := Fintype.card δ
  have hN : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨i⟩
  have hm := moment_le_exp h0 h1 hl0.le (N - 1)
  have he : p * ((N - 1 : ℕ) : ℝ) * (l - 1) = p * N * (l - 1) + p * (1 - l) := by
    rw [Nat.cast_sub hN]; push_cast; ring
  rw [he, Real.exp_add] at hm
  have h3 : Real.exp (p * (1 - l)) ≤ 3 := by
    refine (Real.exp_le_exp.mpr (by nlinarith : p * (1 - l) ≤ 1)).trans ?_
    linarith [Real.exp_one_lt_d9]
  have hE := Real.exp_pos (p * N * (l - 1))
  calc p * l * (1 - p + p * l) ^ (N - 1)
      ≤ p * 1 * (Real.exp (p * N * (l - 1)) * 3) := by
        have hb0 : 0 ≤ 1 - p + p * l := by nlinarith
        refine mul_le_mul (mul_le_mul_of_nonneg_left hl1 h0) (hm.trans ?_) (pow_nonneg hb0 _)
          (by linarith)
        exact mul_le_mul_of_nonneg_left h3 hE.le
    _ = 3 * p * Real.exp (p * N * (l - 1)) := by ring

end ColTails

section Events
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
open Classical

/-- Markov's inequality for the number of short patterns. -/
lemma Pr_many_short {p T : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (tS N : ℕ) (hN : 0 < N)
    (hT : ∑ x : δ → Bool, wt p x * (if ones x < tS then 1 else 0) ≤ T) :
    Pr p (fun c : κ → δ → Bool => N < (univ.filter fun j => ones (c j) < tS).card)
      ≤ Fintype.card κ * T / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hN']
  have h2 : Pr p (fun c : κ → δ → Bool => N < (univ.filter fun j => ones (c j) < tS).card) * N
      ≤ ∑ c : κ → δ → Bool, Wt p c * ∑ j, (if ones (c j) < tS then (1 : ℝ) else 0) := by
    unfold Pr; rw [sum_mul]
    refine sum_le_sum fun c _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Wt_nn h0 h1 c)
    rw [sum_boole]
    by_cases h : N < (univ.filter fun j => ones (c j) < tS).card
    · rw [if_pos h, one_mul]; exact_mod_cast h.le
    · rw [if_neg h, zero_mul]; positivity
  refine h2.trans ?_
  simp_rw [mul_sum]; rw [sum_comm]
  calc _ = ∑ _j : κ, ∑ x : δ → Bool, wt p x * (if ones x < tS then (1 : ℝ) else 0) :=
        sum_congr rfl fun j _ => Wt_marginal p j (fun x => if ones x < tS then (1 : ℝ) else 0)
    _ ≤ ∑ _j : κ, T := sum_le_sum fun _ _ => hT
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- Two given patterns are both short and share a position. -/
lemma Pr_pair {p a : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (tS : ℕ)
    (ha : ∀ i : δ, ∑ x : δ → Bool, wt p x * (if ones x < tS ∧ x i = true then 1 else 0) ≤ a)
    (j j' : κ) (hj : j ≠ j') :
    Pr p (fun c : κ → δ → Bool => ones (c j) < tS ∧ ones (c j') < tS ∧
      ¬ Disjoint (spt (c j)) (spt (c j'))) ≤ Fintype.card δ * a ^ 2 := by
  have hmono : Pr p (fun c : κ → δ → Bool => ones (c j) < tS ∧ ones (c j') < tS ∧
      ¬ Disjoint (spt (c j)) (spt (c j')))
      ≤ Pr p (fun c : κ → δ → Bool => ∃ i ∈ (univ : Finset δ),
        (ones (c j) < tS ∧ c j i = true) ∧ (ones (c j') < tS ∧ c j' i = true)) := by
    refine Pr_mono h0 h1 fun c hc => ?_
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp hc.2.2
    simp only [spt, mem_filter, mem_univ, true_and] at hi hi'
    exact ⟨i, mem_univ i, ⟨hc.1, hi⟩, ⟨hc.2.1, hi'⟩⟩
  refine hmono.trans ?_
  rw [← card_univ]
  refine Pr_ex_le h0 h1 univ _ _ fun i _ => ?_
  have hind := GW_indep (wt p) (wt_sum p) ({j} : Finset κ)
    (fun c : κ → δ → Bool => if ones (c j) < tS ∧ c j i = true then (1 : ℝ) else 0)
    (fun c : κ → δ → Bool => if ones (c j') < tS ∧ c j' i = true then (1 : ℝ) else 0)
    (fun c c' h => by simp only [h j (mem_singleton_self j)])
    (fun c c' h => by simp only [h j' (by simpa using hj.symm)])
  have hfac : Pr p (fun c : κ → δ → Bool =>
      (ones (c j) < tS ∧ c j i = true) ∧ (ones (c j') < tS ∧ c j' i = true))
      = ∑ c : κ → δ → Bool, (∏ k, wt p (c k)) *
        ((if ones (c j) < tS ∧ c j i = true then (1 : ℝ) else 0) *
          (if ones (c j') < tS ∧ c j' i = true then (1 : ℝ) else 0)) := by
    unfold Pr Wt; refine sum_congr rfl fun c _ => ?_
    congr 1
    by_cases q1 : ones (c j) < tS ∧ c j i = true <;>
      by_cases q2 : ones (c j') < tS ∧ c j' i = true <;> simp [q1, q2]
  rw [hfac, hind]
  have m1 := Wt_marginal p j (fun x : δ → Bool => if ones x < tS ∧ x i = true then (1 : ℝ) else 0)
  have m2 := Wt_marginal p j' (fun x : δ → Bool => if ones x < tS ∧ x i = true then (1 : ℝ) else 0)
  unfold Wt at m1 m2
  rw [m1, m2, sq]
  have hnn : 0 ≤ ∑ x : δ → Bool, wt p x * (if ones x < tS ∧ x i = true then (1 : ℝ) else 0) :=
    sum_nonneg fun x _ => mul_nonneg (wt_nonneg h0 h1 x) (by split_ifs <;> norm_num)
  exact mul_le_mul (ha i) (ha i) hnn (hnn.trans (ha i))

end Events

section FinN
variable {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ]
open Classical

lemma Pr_load {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℕ) (off : κ → Fin n) (F : ℕ)
    (hF : ∀ o, (univ.filter fun k => off k = o).card ≤ F) (π : Equiv.Perm κ) (t : ℕ) :
    Pr p (fun c : κ → Fin n → Bool => ∃ i ∈ (univ : Finset (Fin n)), t ≤ load s off π c i)
      ≤ n * (Real.exp (F * s) / 2 ^ t) := by
  have := Pr_ex_le h0 h1 (univ : Finset (Fin n))
    (fun i (c : κ → Fin n → Bool) => t ≤ load s off π c i) (Real.exp (F * s) / 2 ^ t)
    fun i _ => by rw [Pr_eq]; exact load_tail h0 h1 s off F hF π i t
  simpa using this

/-- No false positives, for fixed chosen positions `U`. -/
lemma Pr_false {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (U : κ → Finset (Fin n))
    (𝒜 : Finset (Finset κ)) {v : ℕ} (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ v) (θ R : ℕ) :
    Pr q (fun h : κ → Fin n → Bool => ∃ Ai ∈ 𝒜 ×ˢ (univ : Finset (Fin n)),
        Ai.2 ∉ Ai.1.biUnion U ∧
        θ ≤ ∑ k ∈ Ai.1, ((univ.filter fun i => h k i = true) ∩
          row U (fun k => supp (h k)) Ai.2).card ∧
        (row U (fun k => supp (h k)) Ai.2).card ≤ R)
      ≤ (𝒜.card * n : ℕ) * (((v * R).choose θ : ℝ) * q ^ θ) := by
  have := Pr_ex_le h0 h1 (𝒜 ×ˢ (univ : Finset (Fin n)))
    (fun Ai (h : κ → Fin n → Bool) => Ai.2 ∉ Ai.1.biUnion U ∧
        θ ≤ ∑ k ∈ Ai.1, ((univ.filter fun i => h k i = true) ∩
          row U (fun k => supp (h k)) Ai.2).card ∧
        (row U (fun k => supp (h k)) Ai.2).card ≤ R) (((v * R).choose θ : ℝ) * q ^ θ) ?_
  · rwa [card_product, card_univ, Fintype.card_fin] at this
  · rintro ⟨A, i⟩ hAi
    have hA := (mem_product.mp hAi).1
    dsimp only
    by_cases hi : i ∈ A.biUnion U
    · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
      unfold Pr; refine sum_eq_zero fun h _ => ?_
      rw [if_neg (fun hh => hh.1 hi), mul_zero]
    · have hdep : ∀ h h' : κ → Fin n → Bool, (∀ k, k ∉ A → h k = h' k) →
          row U (fun k => supp (h k)) i = row U (fun k => supp (h' k)) i := by
        intro h h' e; unfold row
        refine biUnion_congr rfl fun k hk => ?_
        have hkA : k ∉ A := fun hkA => hi (mem_biUnion.mpr ⟨k, hkA, (mem_filter.mp hk).2⟩)
        simp only [e k hkA]
      have hb := E2_bound h0 h1 A (fun h => row U (fun k => supp (h k)) i) hdep θ R
      rw [← Pr_eq] at hb
      refine (Pr_mono h0 h1 fun h hh => hh.2).trans (hb.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 θ)
      exact_mod_cast Nat.choose_le_choose θ (Nat.mul_le_mul_right _ (h𝒜 A hA))

/-- Keep only the ones of `x` outside `F`. -/
def offm (F : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool := fun i => x i && decide (i ∉ F)

lemma firstS_offm (s r : ℕ) (o : Fin n) (F : Finset (Fin n)) (x : Fin n → Bool)
    (hr : (spt x ∩ F).card ≤ r) : firstS s o (offm F x) ⊆ firstS (s + r) o x := by
  intro i hi
  simp only [firstS, offm, mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
  refine ⟨hi.1.1, ?_⟩
  have hsub : (univ.filter fun i' => x i' = true ∧ rk o i' < rk o i)
      ⊆ (univ.filter fun i' => (x i' = true ∧ i' ∉ F) ∧ rk o i' < rk o i) ∪ (spt x ∩ F) := by
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_inter, spt] at hi' ⊢
    by_cases hf : i' ∈ F
    · right; exact ⟨hi'.1, hf⟩
    · left; exact ⟨⟨hi'.1, hf⟩, hi'.2⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := hi.2
  omega

end FinN
end SuperGap
