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

section Unions
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
open Classical

lemma ite_exists_univ {ι : Type*} [Fintype ι] (P : ι → Prop) :
    (if ∃ j, P j then (1 : ℝ) else 0) ≤ ∑ j, if P j then (1 : ℝ) else 0 := by
  have := ite_exists_le (univ : Finset ι) P
  simpa using this

/-- Marginal of one column under the product measure. -/
lemma Wt_marginal (p : ℝ) (j : κ) (f : (δ → Bool) → ℝ) :
    ∑ c : κ → δ → Bool, Wt p c * f (c j) = ∑ x : δ → Bool, wt p x * f x := by
  have h : ∀ c : κ → δ → Bool, Wt p c * f (c j)
      = ∏ k, (wt p (c k) * if k = j then f (c k) else 1) := by
    intro c; rw [prod_mul_distrib, Wt, prod_ite_eq' univ j, if_pos (mem_univ _)]
  simp_rw [h]
  refine (sum_prod (fun (k : κ) (x : δ → Bool) => wt p x * if k = j then f x else 1)).trans ?_
  have : ∀ k, (∑ x : δ → Bool, wt p x * if k = j then f x else 1)
      = if k = j then ∑ x : δ → Bool, wt p x * f x else 1 := by
    intro k; by_cases hk : k = j <;> simp [hk, wt_sum]
  simp_rw [this]; rw [prod_ite_eq' univ j, if_pos (mem_univ _)]

/-- **E1 as a union bound**: `P(some pattern has fewer than ℓ or more than u ones)` is at most
`m` times the two one-column tails. -/
theorem E1_union {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ℓ u : ℕ) :
    ∑ c : κ → δ → Bool, Wt p c *
        (if ∃ j, ones (c j) < ℓ ∨ u < ones (c j) then 1 else 0)
      ≤ Fintype.card κ * (∑ x : δ → Bool, wt p x * (if ones x < ℓ then 1 else 0)
          + ∑ x : δ → Bool, wt p x * (if u < ones x then 1 else 0)) := by
  have hWt : ∀ c : κ → δ → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  set g : (δ → Bool) → ℝ := fun x => (if ones x < ℓ then 1 else 0) + (if u < ones x then 1 else 0)
  have hpt : ∀ c : κ → δ → Bool, (if ∃ j, ones (c j) < ℓ ∨ u < ones (c j) then (1 : ℝ) else 0)
      ≤ ∑ j, g (c j) := by
    intro c
    have hg0 : ∀ x, 0 ≤ g x := fun x => by simp only [g]; split_ifs <;> norm_num
    by_cases h : ∃ j, ones (c j) < ℓ ∨ u < ones (c j)
    · rw [if_pos h]
      obtain ⟨j, hj⟩ := h
      have h1 : (1 : ℝ) ≤ g (c j) := by
        simp only [g]; rcases hj with hj | hj
        · rw [if_pos hj]; split_ifs <;> norm_num
        · rw [if_pos hj]; split_ifs <;> norm_num
      exact h1.trans (single_le_sum (f := fun j => g (c j)) (fun j _ => hg0 _) (mem_univ j))
    · rw [if_neg h]; exact sum_nonneg fun j _ => hg0 _
  calc _ ≤ ∑ c : κ → δ → Bool, Wt p c * ∑ j, g (c j) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt c) (hWt c)
    _ = ∑ j, ∑ c : κ → δ → Bool, Wt p c * g (c j) := by simp_rw [mul_sum]; rw [sum_comm]
    _ = ∑ _j : κ, ∑ x : δ → Bool, wt p x * g x := by simp_rw [Wt_marginal]
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]; congr 1
        simp only [g, mul_add, sum_add_distrib]

/-- **E3 as a union bound** over a family `𝒜` of active sets of size at most `v`, when each
feature's chosen positions are a function `rule k` of its own target column with at most `s`
elements. -/
theorem E3_union {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (π : Equiv.Perm κ)
    (rule : κ → (δ → Bool) → Finset δ) {s v r : ℕ} (hrule : ∀ k x, (rule k x).card ≤ s)
    (𝒜 : Finset (Finset κ)) (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ v) :
    ∑ c : κ → δ → Bool, Wt p c *
        (if ∃ A ∈ 𝒜, ∃ j, j ∉ A.image π ∧
          r ≤ ((univ.filter fun i => c j i = true) ∩ A.biUnion fun k => rule k (c (π k))).card
         then 1 else 0)
      ≤ 𝒜.card * Fintype.card κ * (((v * s).choose r : ℝ) * p ^ r) := by
  have hWt : ∀ c : κ → δ → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  set Q : Finset κ → κ → (κ → δ → Bool) → Prop := fun A j c => j ∉ A.image π ∧
    r ≤ ((univ.filter fun i => c j i = true) ∩ A.biUnion fun k => rule k (c (π k))).card
  have hpt : ∀ c : κ → δ → Bool, (if ∃ A ∈ 𝒜, ∃ j, Q A j c then (1 : ℝ) else 0)
      ≤ ∑ A ∈ 𝒜, ∑ j, if Q A j c then (1 : ℝ) else 0 := by
    intro c
    have hq0 : ∀ A j, (0 : ℝ) ≤ if Q A j c then 1 else 0 := fun A j => by split_ifs <;> norm_num
    by_cases h : ∃ A ∈ 𝒜, ∃ j, Q A j c
    · rw [if_pos h]
      obtain ⟨A, hA, j, hj⟩ := h
      have h1 : (1 : ℝ) ≤ ∑ j', if Q A j' c then 1 else 0 := by
        have := single_le_sum (f := fun j' => if Q A j' c then (1 : ℝ) else 0)
          (fun j' _ => hq0 A j') (mem_univ j)
        simpa [hj] using this
      exact h1.trans (single_le_sum (f := fun A => ∑ j', if Q A j' c then (1 : ℝ) else 0)
        (fun A _ => sum_nonneg fun j _ => hq0 A j) hA)
    · rw [if_neg h]; exact sum_nonneg fun A _ => sum_nonneg fun j _ => hq0 A j
  have hterm : ∀ A ∈ 𝒜, ∀ j, ∑ c : κ → δ → Bool, Wt p c * (if Q A j c then 1 else 0)
      ≤ ((v * s).choose r : ℝ) * p ^ r := by
    intro A hA j
    by_cases hj : j ∈ A.image π
    · have : ∀ c : κ → δ → Bool, Wt p c * (if Q A j c then (1 : ℝ) else 0) = 0 := by
        intro c
        have hq : ¬ Q A j c := fun hq => hq.1 hj
        rw [if_neg hq, mul_zero]
      simp_rw [this]; rw [sum_const_zero]; positivity
    · have hM : ∀ c : κ → δ → Bool, (A.biUnion fun k => rule k (c (π k))).card ≤ v * s := by
        intro c
        refine card_biUnion_le.trans ?_
        calc ∑ k ∈ A, (rule k (c (π k))).card ≤ ∑ _k ∈ A, s := sum_le_sum fun k _ => hrule k _
          _ = A.card * s := by rw [sum_const, smul_eq_mul]
          _ ≤ v * s := Nat.mul_le_mul_right s (h𝒜 A hA)
      have hdep : ∀ c c' : κ → δ → Bool, (∀ k, k ≠ j → c k = c' k) →
          (A.biUnion fun k => rule k (c (π k))) = (A.biUnion fun k => rule k (c' (π k))) := by
        intro c c' h
        refine biUnion_congr rfl fun k hk => ?_
        rw [h (π k) (fun e => hj (mem_image.mpr ⟨k, hk, e⟩))]
      have := share_bound h0 h1 j (fun c => A.biUnion fun k => rule k (c (π k))) hdep (v * s) r hM
      refine le_trans (le_of_eq ?_) this
      refine sum_congr rfl fun c _ => ?_
      simp only [Q, hj, not_false_eq_true, true_and]
  calc _ ≤ ∑ c : κ → δ → Bool, Wt p c * ∑ A ∈ 𝒜, ∑ j, (if Q A j c then (1 : ℝ) else 0) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt c) (hWt c)
    _ = ∑ A ∈ 𝒜, ∑ j, ∑ c : κ → δ → Bool, Wt p c * (if Q A j c then 1 else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun A _ => ?_; rw [sum_comm]
    _ ≤ ∑ _A ∈ 𝒜, ∑ _j : κ, ((v * s).choose r : ℝ) * p ^ r :=
        sum_le_sum fun A hA => sum_le_sum fun j _ => hterm A hA j
    _ = _ := by rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]; ring

/-- **E2 for one output position**, Bernoulli(`q`) input code: if the row `Rf h` of the memory
depends only on input sets of features outside the active set `A`, then
`P(a ≥ θ and |row| ≤ rmax) ≤ C(|A|·rmax, θ) q^θ`, where `a = Σ_{k∈A} |h_k ∩ row|`. -/
theorem E2_bound {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A : Finset κ)
    (Rf : (κ → δ → Bool) → Finset δ) (hR : ∀ h h', (∀ k, k ∉ A → h k = h' k) → Rf h = Rf h')
    (θ rmax : ℕ) :
    ∑ h : κ → δ → Bool, Wt q h *
        (if θ ≤ ∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩ Rf h).card ∧ (Rf h).card ≤ rmax
         then 1 else 0)
      ≤ ((A.card * rmax).choose θ : ℝ) * q ^ θ := by
  have hWt : ∀ h : κ → δ → Bool, 0 ≤ Wt q h := fun h => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  set F : Finset (κ × δ) → (κ → δ → Bool) → ℝ :=
    fun T h => if ∀ t ∈ T, h t.1 t.2 = true then 1 else 0
  set G : Finset (κ × δ) → (κ → δ → Bool) → ℝ :=
    fun T h => if T ⊆ A ×ˢ Rf h ∧ (Rf h).card ≤ rmax then 1 else 0
  have hcard : ∀ h : κ → δ → Bool,
      ((A ×ˢ Rf h).filter fun t => h t.1 t.2 = true).card
        = ∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩ Rf h).card := by
    intro h
    rw [card_filter, sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [← card_filter]; congr 1; ext i; simp [and_comm]
  have hpt : ∀ h : κ → δ → Bool,
      (if θ ≤ ∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩ Rf h).card ∧ (Rf h).card ≤ rmax
        then (1 : ℝ) else 0) ≤ ∑ T ∈ powersetCard θ (A ×ˢ univ), F T h * G T h := by
    intro h
    split_ifs with hc
    · rw [← hcard] at hc
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hc.1
      have hmem : T ∈ powersetCard θ (A ×ˢ univ) := by
        refine mem_powersetCard.mpr ⟨fun t ht => ?_, hTc⟩
        have := (mem_filter.mp (hT ht)).1
        exact mem_product.mpr ⟨(mem_product.mp this).1, mem_univ _⟩
      have hF : F T h = 1 := by
        simp only [F]; rw [if_pos]; intro t ht; exact (mem_filter.mp (hT ht)).2
      have hG : G T h = 1 := by
        simp only [G]; rw [if_pos]; exact ⟨fun t ht => (mem_filter.mp (hT ht)).1, hc.2⟩
      have := single_le_sum (f := fun T => F T h * G T h)
        (fun T _ => by simp only [F, G]; split_ifs <;> norm_num) hmem
      simpa [hF, hG] using this
    · exact sum_nonneg fun T _ => by simp only [F, G]; split_ifs <;> norm_num
  have hfac : ∀ T ∈ powersetCard θ (A ×ˢ univ),
      ∑ h : κ → δ → Bool, Wt q h * (F T h * G T h)
        = q ^ θ * ∑ h : κ → δ → Bool, Wt q h * G T h := by
    intro T hT
    have hTs : T ⊆ A ×ˢ univ := (mem_powersetCard.mp hT).1
    have hTc : T.card = θ := (mem_powersetCard.mp hT).2
    have := GW_indep (wt q) (wt_sum q) A (F T) (G T)
      (fun h h' e => by
        simp only [F]; congr 1; apply propext
        constructor
        · intro H t ht; rw [← e t.1 (mem_product.mp (hTs ht)).1]; exact H t ht
        · intro H t ht; rw [e t.1 (mem_product.mp (hTs ht)).1]; exact H t ht)
      (fun h h' e => by simp only [G]; rw [hR h h' e])
    simp only [Wt] at this ⊢
    rw [this]; congr 1
    have hc := Wt_contain q T
    rw [hTc] at hc; rw [← hc]; rfl
  have hcount : ∀ h : κ → δ → Bool,
      ∑ T ∈ powersetCard θ (A ×ˢ univ), G T h ≤ ((A.card * rmax).choose θ : ℝ) := by
    intro h
    by_cases hr : (Rf h).card ≤ rmax
    · simp only [G, hr, and_true]
      rw [sum_boole]
      have : (powersetCard θ (A ×ˢ univ)).filter (fun T => T ⊆ A ×ˢ Rf h)
          = powersetCard θ (A ×ˢ Rf h) := by
        ext T; simp only [mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨-, hc⟩, hs⟩; exact ⟨hs, hc⟩
        · rintro ⟨hs, hc⟩
          exact ⟨⟨hs.trans (product_subset_product le_rfl (subset_univ _)), hc⟩, hs⟩
      rw [this, card_powersetCard, card_product]
      exact_mod_cast Nat.choose_le_choose θ (Nat.mul_le_mul_left _ hr)
    · simp only [G, hr, and_false, if_false, sum_const_zero]; positivity
  calc _ ≤ ∑ h : κ → δ → Bool, Wt q h * ∑ T ∈ powersetCard θ (A ×ˢ univ), F T h * G T h :=
        sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hpt h) (hWt h)
    _ = ∑ T ∈ powersetCard θ (A ×ˢ univ), ∑ h : κ → δ → Bool, Wt q h * (F T h * G T h) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ = ∑ T ∈ powersetCard θ (A ×ˢ univ), q ^ θ * ∑ h : κ → δ → Bool, Wt q h * G T h :=
        sum_congr rfl hfac
    _ = q ^ θ * ∑ h : κ → δ → Bool, Wt q h * ∑ T ∈ powersetCard θ (A ×ˢ univ), G T h := by
        rw [← mul_sum]; congr 1; simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ q ^ θ * ∑ h : κ → δ → Bool, Wt q h * ((A.card * rmax).choose θ : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 θ)
        exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hcount h) (hWt h)
    _ = _ := by rw [← sum_mul, Wt_sum, one_mul, mul_comm]

end Unions
end SuperGap
