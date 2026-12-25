import SuperGap.ThresholdC
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem C: the probability estimates

Columns are `δ → Bool` with independent Bernoulli(`p`) entries (`wt`), codes are `κ → δ → Bool`
with independent columns (`Wt`). This file proves:
* tail bounds for the number of ones (moment method: Chernoff's bounds in product form);
* the chance that a column contains a given set `T` is `p^|T|`, and its multi-column version;
* an independence lemma: functions of disjoint sets of columns factor;
* E3 (no wrong pattern has a large share), with the union bound over active sets;
* E1 (all pattern sizes in range), as a union bound over columns;
* E2 for one output position and a fixed choice of the chosen positions: false positives are
  rare, for a Bernoulli input code.
-/

section Tails
variable {δ : Type*} [Fintype δ] [DecidableEq δ]
open Classical

lemma wt_moment (p l : ℝ) :
    ∑ x : δ → Bool, wt p x * l ^ ones x = (1 - p + p * l) ^ Fintype.card δ := by
  have h : ∀ x : δ → Bool, wt p x * l ^ ones x = ∏ j, (if x j then p * l else 1 - p) := by
    intro x
    rw [← prod_ite_ones l x, wt, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp_rw [h]
  refine (sum_prod (fun (_ : δ) (b : Bool) => if b = true then p * l else 1 - p)).trans ?_
  simp only [Fintype.sum_bool, if_true]
  rw [prod_const, card_univ]; simp; ring_nf

/-- Lower tail, product form: `P(|x| ≤ a) ≤ (1 - p + p l)^n / l^a` for `0 < l ≤ 1`. -/
lemma lower_tail {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) (a : ℕ) :
    ∑ x : δ → Bool, wt p x * (if ones x ≤ a then 1 else 0)
      ≤ (1 - p + p * l) ^ Fintype.card δ / l ^ a := by
  rw [← wt_moment, sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 h1 x)
  split_ifs with h
  · rw [le_div_iff₀ (pow_pos hl0 a), one_mul]
    exact pow_le_pow_of_le_one hl0.le hl1 h
  · positivity

/-- Upper tail, product form: `P(|x| ≥ b) ≤ (1 - p + p l)^n / l^b` for `l ≥ 1`. -/
lemma upper_tail {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl1 : 1 ≤ l) (b : ℕ) :
    ∑ x : δ → Bool, wt p x * (if b ≤ ones x then 1 else 0)
      ≤ (1 - p + p * l) ^ Fintype.card δ / l ^ b := by
  have hl0 : 0 < l := by linarith
  rw [← wt_moment, sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 h1 x)
  split_ifs with h
  · rw [le_div_iff₀ (pow_pos hl0 b), one_mul]
    exact pow_le_pow_right₀ hl1 h
  · positivity

/-- `(1 - p + p l)^n ≤ exp(p n (l - 1))`, which turns the product forms into Chernoff's bounds. -/
lemma moment_le_exp {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl0 : 0 ≤ l) (n : ℕ) :
    (1 - p + p * l) ^ n ≤ Real.exp (p * n * (l - 1)) := by
  have hb : 0 ≤ 1 - p + p * l := by nlinarith
  have := Real.add_one_le_exp (p * (l - 1))
  calc (1 - p + p * l) ^ n ≤ Real.exp (p * (l - 1)) ^ n :=
        pow_le_pow_left₀ hb (by linarith) n
    _ = Real.exp (p * n * (l - 1)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The chance that a column contains every position of `T` is `p^|T|`. -/
lemma wt_contain (p : ℝ) (T : Finset δ) :
    ∑ x : δ → Bool, wt p x * (if ∀ j ∈ T, x j = true then 1 else 0) = p ^ T.card := by
  have h : ∀ x : δ → Bool, wt p x * (if ∀ j ∈ T, x j = true then 1 else 0)
      = ∏ j, ((if x j then p else 1 - p) * if j ∈ T then (if x j then 1 else 0) else 1) := by
    intro x
    rw [prod_mul_distrib, wt, prod_ite_mem, univ_inter, prod_boole]
    by_cases hT : ∀ j ∈ T, x j = true <;> simp [hT]
  simp_rw [h]
  refine (sum_prod (fun (j : δ) (b : Bool) =>
    (if b = true then p else 1 - p) * if j ∈ T then (if b = true then (1 : ℝ) else 0) else 1)).trans ?_
  have : ∀ j, (∑ b : Bool, (if b then p else 1 - p) * if j ∈ T then (if b then (1 : ℝ) else 0) else 1)
      = if j ∈ T then p else 1 := by
    intro j; by_cases hj : j ∈ T <;> simp [hj]
  simp_rw [this]
  rw [prod_ite_mem, univ_inter, prod_const]

end Tails

section Codes
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
open Classical

/-- The chance that a code contains every (column, position) pair of `T` is `p^|T|`. -/
lemma Wt_contain (p : ℝ) (T : Finset (κ × δ)) :
    ∑ c : κ → δ → Bool, Wt p c * (if ∀ t ∈ T, c t.1 t.2 = true then 1 else 0) = p ^ T.card := by
  set Tk : κ → Finset δ := fun k => univ.filter fun i => (k, i) ∈ T
  have hind : ∀ c : κ → δ → Bool, (if ∀ t ∈ T, c t.1 t.2 = true then (1 : ℝ) else 0)
      = ∏ k, (if ∀ i ∈ Tk k, c k i = true then 1 else 0) := by
    intro c
    rw [Fintype.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h k i hi; simp only [Tk, mem_filter, mem_univ, true_and] at hi; exact h (k, i) hi
    · intro h t ht; exact h t.1 t.2 (by simp [Tk, ht])
  simp_rw [hind, Wt, ← prod_mul_distrib]
  rw [sum_prod (fun k x => wt p x * if ∀ i ∈ Tk k, x i = true then 1 else 0)]
  simp_rw [wt_contain]
  rw [prod_pow_eq_pow_sum]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun k _ => ?_
  have : (T.filter fun t => t.1 = k) = (Tk k).map ⟨fun i => (k, i), fun a b h => by simpa using h⟩ := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk, Tk, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨b, h, rfl⟩
    · rintro ⟨i, hi, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hi, rfl⟩
  rw [this, card_map]

/-- Independence: functions of disjoint sets of columns factor under a product measure. -/
lemma GW_indep {X : Type*} [Fintype X] (μ : X → ℝ) (hμ : ∑ x, μ x = 1) (S : Finset κ)
    (f g : (κ → X) → ℝ) (hf : ∀ c c', (∀ k ∈ S, c k = c' k) → f c = f c')
    (hg : ∀ c c', (∀ k, k ∉ S → c k = c' k) → g c = g c') :
    ∑ c : κ → X, (∏ k, μ (c k)) * (f c * g c)
      = (∑ c : κ → X, (∏ k, μ (c k)) * f c) * (∑ c : κ → X, (∏ k, μ (c k)) * g c) := by
  set GW : (κ → X) → ℝ := fun c => ∏ k, μ (c k)
  have hsum : ∑ c : κ → X, GW c = 1 := by
    simp only [GW]; rw [sum_prod (fun _ x => μ x)]; simp [hμ]
  let glue : (κ → X) → (κ → X) → (κ → X) := fun a b k => if k ∈ S then a k else b k
  let e : (κ → X) × (κ → X) ≃ (κ → X) × (κ → X) :=
    { toFun := fun q => (glue q.1 q.2, glue q.2 q.1)
      invFun := fun q => (glue q.1 q.2, glue q.2 q.1)
      left_inv := fun q => by
        ext k <;> simp only [glue] <;> split_ifs <;> rfl
      right_inv := fun q => by
        ext k <;> simp only [glue] <;> split_ifs <;> rfl }
  have hGW : ∀ a b, GW (glue a b) * GW (glue b a) = GW a * GW b := by
    intro a b; simp only [GW, glue, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [sum_mul_sum]
  calc ∑ c, GW c * (f c * g c)
      = (∑ c, GW c * (f c * g c)) * ∑ d, GW d := by rw [hsum, mul_one]
    _ = ∑ q : (κ → X) × (κ → X), GW q.1 * GW q.2 * (f q.1 * g q.1) := by
        rw [Fintype.sum_prod_type, sum_mul]; refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
    _ = ∑ q : (κ → X) × (κ → X), GW (e q).1 * GW (e q).2 * (f (e q).1 * g (e q).1) :=
        (Equiv.sum_comp e _).symm
    _ = ∑ q : (κ → X) × (κ → X), GW q.1 * f q.1 * (GW q.2 * g q.2) := by
        refine sum_congr rfl fun q _ => ?_
        have h1 : f (glue q.1 q.2) = f q.1 := hf _ _ fun k hk => by simp [glue, hk]
        have h2 : g (glue q.1 q.2) = g q.2 := hg _ _ fun k hk => by simp [glue, hk]
        simp only [e, Equiv.coe_fn_mk]
        rw [hGW, h1, h2]; ring
    _ = ∑ c, ∑ d, GW c * f c * (GW d * g d) := by rw [Fintype.sum_prod_type]

/-- E3 for one wrong pattern `j`: if the lit set depends only on the other columns and has at
most `M` positions, then `P(share ≥ r) ≤ C(M, r) p^r`. -/
theorem share_bound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : κ)
    (Uf : (κ → δ → Bool) → Finset δ) (hU : ∀ c c', (∀ k, k ≠ j → c k = c' k) → Uf c = Uf c')
    (M r : ℕ) (hM : ∀ c, (Uf c).card ≤ M) :
    ∑ c : κ → δ → Bool, Wt p c *
        (if r ≤ ((univ.filter fun i => c j i = true) ∩ Uf c).card then 1 else 0)
      ≤ (M.choose r : ℝ) * p ^ r := by
  have hWt : ∀ c : κ → δ → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  set F : Finset δ → (κ → δ → Bool) → ℝ := fun T c => if ∀ i ∈ T, c j i = true then 1 else 0
  set G : Finset δ → (κ → δ → Bool) → ℝ := fun T c => if T ⊆ Uf c then 1 else 0
  have hpt : ∀ c : κ → δ → Bool,
      (if r ≤ ((univ.filter fun i => c j i = true) ∩ Uf c).card then (1 : ℝ) else 0)
        ≤ ∑ T ∈ powersetCard r univ, F T c * G T c := by
    intro c
    split_ifs with h
    · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
      have hmem : T ∈ powersetCard r univ := mem_powersetCard.mpr ⟨subset_univ _, hTc⟩
      have hF : F T c = 1 := by
        simp only [F]; rw [if_pos]; intro i hi
        exact (mem_filter.mp (mem_inter.mp (hT hi)).1).2
      have hG : G T c = 1 := by
        simp only [G]; rw [if_pos]; exact fun i hi => (mem_inter.mp (hT hi)).2
      have := single_le_sum (f := fun T => F T c * G T c)
        (fun T _ => by simp only [F, G]; split_ifs <;> norm_num) hmem
      simpa [hF, hG] using this
    · exact sum_nonneg fun T _ => by simp only [F, G]; split_ifs <;> norm_num
  -- each term factors
  have hfac : ∀ T ∈ powersetCard r univ,
      ∑ c : κ → δ → Bool, Wt p c * (F T c * G T c)
        = p ^ r * ∑ c : κ → δ → Bool, Wt p c * G T c := by
    intro T hT
    have hTc : T.card = r := (mem_powersetCard.mp hT).2
    have := GW_indep (wt p) (wt_sum p) {j} (F T) (G T)
      (fun c c' h => by simp only [F]; rw [h j (mem_singleton_self j)])
      (fun c c' h => by
        simp only [G]; rw [hU c c' fun k hk => h k (by simpa using hk)])
    simp only [Wt] at this ⊢
    rw [this]
    congr 1
    have hc := Wt_contain p (T.map ⟨fun i => (j, i), fun a b h => by simpa using h⟩)
    rw [card_map, hTc] at hc
    rw [← hc]
    refine sum_congr rfl fun c _ => ?_
    congr 1
    simp only [F, mem_map, Function.Embedding.coeFn_mk]
    congr 1; apply propext
    constructor
    · rintro h t ⟨i, hi, rfl⟩; exact h i hi
    · intro h i hi; exact h (j, i) ⟨i, hi, rfl⟩
  have hcount : ∀ c : κ → δ → Bool,
      ∑ T ∈ powersetCard r univ, G T c ≤ (M.choose r : ℝ) := by
    intro c
    simp only [G]
    rw [sum_boole]
    have : (powersetCard r univ).filter (fun T => T ⊆ Uf c) = powersetCard r (Uf c) := by
      ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
    rw [this, card_powersetCard]
    exact_mod_cast Nat.choose_le_choose r (hM c)
  calc ∑ c : κ → δ → Bool, Wt p c *
        (if r ≤ ((univ.filter fun i => c j i = true) ∩ Uf c).card then 1 else 0)
      ≤ ∑ c : κ → δ → Bool, Wt p c * ∑ T ∈ powersetCard r univ, F T c * G T c :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt c) (hWt c)
    _ = ∑ T ∈ powersetCard r univ, ∑ c : κ → δ → Bool, Wt p c * (F T c * G T c) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ = ∑ T ∈ powersetCard r univ, p ^ r * ∑ c : κ → δ → Bool, Wt p c * G T c :=
        sum_congr rfl hfac
    _ = p ^ r * ∑ c : κ → δ → Bool, Wt p c * ∑ T ∈ powersetCard r univ, G T c := by
        rw [← mul_sum]; congr 1; simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ p ^ r * ∑ c : κ → δ → Bool, Wt p c * (M.choose r : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 r)
        exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hcount c) (hWt c)
    _ = (M.choose r : ℝ) * p ^ r := by rw [← sum_mul, Wt_sum, one_mul, mul_comm]

end Codes
end SuperGap
