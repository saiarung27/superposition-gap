import SuperGap.SgnDet
open Finset
namespace SuperGap.Sgn
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# ±1 codes at the borderline, part 2: the typical situation is likely
-/

section Gen
variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X]
open Classical

/-- Expectation over independent columns with law `μ`. -/
noncomputable def Ex (μ : X → ℝ) (F : (κ → X) → ℝ) : ℝ := ∑ C : κ → X, (∏ k, μ (C k)) * F C

/-- Probability over independent columns with law `μ`. -/
noncomputable def PG (μ : X → ℝ) (Q : (κ → X) → Prop) : ℝ := Ex μ fun C => if Q C then 1 else 0

/-- Probability of an event for one column. -/
noncomputable def PC (μ : X → ℝ) (A : X → Prop) : ℝ := ∑ x, μ x * (if A x then 1 else 0)

variable {μ : X → ℝ} (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
include h0

lemma W_nn (C : κ → X) : 0 ≤ ∏ k, μ (C k) := prod_nonneg fun _ _ => h0 _

lemma Ex_mono {F G : (κ → X) → ℝ} (h : ∀ C, F C ≤ G C) : Ex μ F ≤ Ex μ G :=
  sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (h C) (W_nn h0 C)

omit h0 in
lemma Ex_sum {ι : Type*} (T : Finset ι) (F : ι → (κ → X) → ℝ) :
    Ex μ (fun C => ∑ a ∈ T, F a C) = ∑ a ∈ T, Ex μ (F a) := by
  unfold Ex; simp_rw [mul_sum]; exact sum_comm

omit h0 in
lemma Ex_mul (b : ℝ) (F : (κ → X) → ℝ) : Ex μ (fun C => F C * b) = Ex μ F * b := by
  unfold Ex; rw [sum_mul]; exact sum_congr rfl fun C _ => by ring

lemma PG_mono {P Q : (κ → X) → Prop} (h : ∀ C, P C → Q C) : PG μ P ≤ PG μ Q :=
  Ex_mono h0 fun C => by
    by_cases hp : P C
    · rw [if_pos hp, if_pos (h C hp)]
    · rw [if_neg hp]; split_ifs <;> norm_num

lemma PG_nonneg (P : (κ → X) → Prop) : 0 ≤ PG μ P :=
  sum_nonneg fun C _ => mul_nonneg (W_nn h0 C) (by dsimp only; split_ifs <;> norm_num)

lemma PG_or (P Q : (κ → X) → Prop) : PG μ (fun C => P C ∨ Q C) ≤ PG μ P + PG μ Q := by
  unfold PG Ex; rw [← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (W_nn h0 C)
  by_cases hp : P C <;> by_cases hq : Q C <;> simp [hp, hq]

lemma PG_ex {ι : Type*} (T : Finset ι) (P : ι → (κ → X) → Prop) (b : ℝ)
    (hb : ∀ a ∈ T, PG μ (P a) ≤ b) : PG μ (fun C => ∃ a ∈ T, P a C) ≤ T.card * b := by
  have h2 : PG μ (fun C => ∃ a ∈ T, P a C) ≤ ∑ a ∈ T, PG μ (P a) := by
    unfold PG; rw [← Ex_sum]
    refine Ex_mono h0 fun C => ?_
    by_cases h : ∃ a ∈ T, P a C
    · obtain ⟨a, ha, hP⟩ := h
      rw [if_pos ⟨a, ha, hP⟩]
      have := single_le_sum (f := fun a => if P a C then (1 : ℝ) else 0)
        (fun a _ => by split_ifs <;> norm_num) ha
      simpa [hP] using this
    · rw [if_neg h]; exact sum_nonneg fun a _ => by split_ifs <;> norm_num
  refine h2.trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul]

include h1
omit h0 in
/-- Integrate one column out. -/
lemma Ex_int (l : κ) (F : (κ → X) → ℝ) :
    Ex μ F = Ex μ fun C => ∑ y, μ y * F (Function.update C l y) := by
  have e := (Equiv.funSplitAt l X).symm
  have hs : ∀ G : (κ → X) → ℝ, ∑ C, G C = ∑ y : X, ∑ r : {k // k ≠ l} → X,
      G ((Equiv.funSplitAt l X).symm (y, r)) := fun G => by
    rw [← Fintype.sum_prod_type' (fun y r => G ((Equiv.funSplitAt l X).symm (y, r)))]
    exact (Equiv.sum_comp (Equiv.funSplitAt l X).symm G).symm
  have hv : ∀ y (r : {k // k ≠ l} → X), (Equiv.funSplitAt l X).symm (y, r) l = y := fun y r => by
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have hr : ∀ y (r : {k // k ≠ l} → X) (k : {k // k ≠ l}),
      (Equiv.funSplitAt l X).symm (y, r) k = r k := fun y r k => by
    simp [Equiv.funSplitAt, Equiv.piSplitAt, k.2]
  have hp : ∀ y (r : {k // k ≠ l} → X), ∏ k, μ ((Equiv.funSplitAt l X).symm (y, r) k)
      = μ y * ∏ k, μ (r k) := fun y r => by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ l, hv]; simp_rw [hr]
  have hu : ∀ y y' (r : {k // k ≠ l} → X), Function.update ((Equiv.funSplitAt l X).symm (y, r)) l y'
      = (Equiv.funSplitAt l X).symm (y', r) := fun y y' r => by
    funext k; by_cases hk : k = l
    · subst hk; rw [Function.update_self, hv]
    · rw [Function.update_of_ne hk, hr y r ⟨k, hk⟩, hr y' r ⟨k, hk⟩]
  unfold Ex
  rw [hs, hs]
  simp_rw [hp, hu]
  have : ∀ y : X, ∑ r : {k // k ≠ l} → X, μ y * (∏ k, μ (r k)) *
      ∑ y', μ y' * F ((Equiv.funSplitAt l X).symm (y', r))
      = μ y * ∑ r : {k // k ≠ l} → X, (∏ k, μ (r k)) *
          ∑ y', μ y' * F ((Equiv.funSplitAt l X).symm (y', r)) := fun y => by
    rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
  simp_rw [this]
  rw [← sum_mul, h1, one_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun y _ => by ring

omit h0 in
lemma Ex_one : Ex (κ := κ) μ (fun _ => 1) = 1 := by
  unfold Ex; simp_rw [mul_one]; rw [sum_prod (fun _ x => μ x)]; simp [h1]

omit h0 in
lemma Ex_col (j : κ) (f : X → ℝ) : Ex (κ := κ) μ (fun C => f (C j)) = ∑ x, μ x * f x := by
  rw [Ex_int h1 j]
  simp only [Function.update_self]
  have := Ex_mul (κ := κ) (μ := μ) (∑ x, μ x * f x) fun _ => 1
  simp only [one_mul] at this
  rw [this, Ex_one h1, one_mul]

/-- Two different columns. -/
lemma PG_two {j l : κ} (hjl : j ≠ l) (A : X → Prop) (R : X → X → Prop) {a b : ℝ} (hb0 : 0 ≤ b)
    (hA : PC μ A ≤ a)
    (hR : ∀ x, A x → PC μ (R x) ≤ b) :
    PG μ (fun C : κ → X => A (C j) ∧ R (C j) (C l)) ≤ a * b := by
  unfold PG
  rw [Ex_int h1 l]
  refine (Ex_mono h0 (G := fun C => (if A (C j) then (1 : ℝ) else 0) * b) fun C => ?_).trans ?_
  · simp only [Function.update_self, Function.update_of_ne hjl]
    by_cases h : A (C j)
    · simp only [h, true_and, if_true, one_mul]; exact hR _ h
    · simp [h]
  · rw [Ex_mul, Ex_col h1 j fun x => if A x then (1 : ℝ) else 0]
    exact mul_le_mul_of_nonneg_right hA hb0

/-- Three different columns. -/
lemma PG_three {j j₂ l : κ} (h12 : j₂ ≠ j) (h13 : j ≠ l) (h23 : j₂ ≠ l) (A : X → Prop)
    (R : X → X → X → Prop) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hA : PC μ A ≤ a)
    (hR : ∀ x x₂, A x → A x₂ → PC μ (R x x₂) ≤ b) :
    PG μ (fun C : κ → X => A (C j) ∧ A (C j₂) ∧ R (C j) (C j₂) (C l)) ≤ a * (a * b) := by
  unfold PG
  rw [Ex_int h1 l]
  refine (Ex_mono h0 (G := fun C => (if A (C j) ∧ A (C j₂) then (1 : ℝ) else 0) * b)
    fun C => ?_).trans ?_
  · simp only [Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23]
    by_cases h : A (C j) <;> by_cases h' : A (C j₂)
    · simp only [h, h', true_and, and_self, if_true, one_mul]; exact hR _ _ h h'
    · simp [h, h']
    · simp [h, h']
    · simp [h, h']
  · rw [Ex_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hb0
    refine le_trans (le_of_eq ?_) (PG_two h0 h1 (Ne.symm h12) A (fun _ y => A y) ha0 hA fun _ _ => hA)
    unfold PG; congr 1; funext C; split_ifs <;> rfl

/-- Markov's inequality for a number of columns. -/
lemma PG_markov (Q : (κ → X) → κ → Prop) (N : ℕ) (hN : 0 < N) (b : ℝ)
    (hb : ∀ l, PG μ (fun C => Q C l) ≤ b) :
    PG μ (fun C => N < (univ.filter fun l => Q C l).card) ≤ Fintype.card κ * b / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hN']
  unfold PG at *
  rw [← Ex_mul]
  refine (Ex_mono h0 (G := fun C => ∑ l, if Q C l then (1 : ℝ) else 0) fun C => ?_).trans ?_
  · rw [sum_boole]
    split_ifs with h
    · rw [one_mul]; exact_mod_cast h.le
    · simp
  · rw [Ex_sum]
    refine (sum_le_sum fun l _ => hb l).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
end Gen

section Col
variable {n : ℕ} [NeZero n]
open Classical

/-- Law of a ±1 column. -/
noncomputable abbrev mu (n : ℕ) (p : ℝ) : Col n → ℝ := sgnLawC p

/-- The single column estimate behind every bound. -/
lemma col_bd {p α β : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hα0 : 0 ≤ α) (hα : α ≤ 2) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 2) (Q : Finset (Fin n)) :
    ∑ x : Col n, mu n p x * (if Q ⊆ S x then α ^ (P x).card * β ^ (M x).card else 0)
      ≤ (4 * p) ^ Q.card * Real.exp (p * n * (α + β - 2) / 2) := by
  let φ : Fin n → Bool → Bool → ℝ := fun i b s =>
    (if b then p else 1 - p) * (if s then 1 / 2 else 1 - 1 / 2) *
      ((if i ∈ Q → b = true then 1 else 0) * ((if b = true ∧ s = true then α else 1) *
        (if b = true ∧ s = false then β else 1)))
  have h : ∀ x : Col n, mu n p x * (if Q ⊆ S x then α ^ (P x).card * β ^ (M x).card else 0)
      = ∏ i, φ i (x.1 i) (x.2 i) := by
    intro x
    simp only [φ, prod_mul_distrib]
    rw [← prod_filter, ← prod_filter, prod_const, prod_const, Fintype.prod_boole]
    have hQ : (Q ⊆ S x) ↔ ∀ i, i ∈ Q → x.1 i = true := by
      simp only [subset_iff, mem_S]
    simp only [mu, sgnLawC, wt, P, M, hQ]
    split_ifs <;> ring
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  rw [sum_pair_prod φ]
  set Z := 1 - p + p * (α + β) / 2
  have hZ : 1 / 2 ≤ Z := by simp only [Z]; nlinarith [mul_nonneg hp0 (add_nonneg hα0 hβ0)]
  have hZe : Z ≤ Real.exp (p * (α + β - 2) / 2) := by
    have := Real.add_one_le_exp (p * (α + β - 2) / 2)
    refine le_trans (le_of_eq ?_) this; simp only [Z]; ring
  have hφ : ∀ i, ∑ a, ∑ b, φ i a b ≤ (if i ∈ Q then 4 * p else 1) * Z := by
    intro i
    simp only [Fintype.sum_bool, φ]
    by_cases hi : i ∈ Q
    · simp only [hi]; norm_num
      nlinarith [mul_nonneg hp0 (add_nonneg hα0 hβ0)]
    · simp only [hi]; norm_num
      simp only [Z]; nlinarith
  have hφ0 : ∀ i, 0 ≤ ∑ a, ∑ b, φ i a b := fun i => sum_nonneg fun a _ => sum_nonneg fun b _ => by
    simp only [φ]
    refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ (mul_nonneg ?_ ?_)) <;> split_ifs <;> linarith
  refine (prod_le_prod₀ (fun i _ => hφ0 i) fun i _ => hφ i).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem, univ_inter, prod_const]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by linarith) hZe n).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- From an event to `col_bd`. -/
lemma col_ev {p α β K : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hα0 : 0 ≤ α) (hα : α ≤ 2) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 2) (hK : 0 ≤ K) (Q : Finset (Fin n)) (ev : Col n → Prop)
    (hev : ∀ x, ev x → Q ⊆ S x ∧ 1 ≤ K * (α ^ (P x).card * β ^ (M x).card)) :
    PC (mu n p) ev
      ≤ (4 * p) ^ Q.card * (K * Real.exp (p * n * (α + β - 2) / 2)) := by
  have h1 : p ≤ 1 := by linarith
  unfold PC
  calc _ ≤ ∑ x : Col n, K * (mu n p x *
        (if Q ⊆ S x then α ^ (P x).card * β ^ (M x).card else 0)) := by
        refine sum_le_sum fun x _ => ?_
        have hm := sgnLawC_nonneg hp0 h1 x
        by_cases h : ev x
        · obtain ⟨a, b⟩ := hev x h
          rw [if_pos h, if_pos a]; simp only [mu]; nlinarith
        · rw [if_neg h, mul_zero]
          refine mul_nonneg hK (mul_nonneg hm ?_)
          split_ifs <;> positivity
    _ ≤ K * ((4 * p) ^ Q.card * Real.exp (p * n * (α + β - 2) / 2)) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (col_bd hp0 hp hα0 hα hβ0 hβ Q) hK
    _ = _ := by ring

lemma card_PM (x : Col n) : (S x).card = (P x).card + (M x).card := by
  rw [← card_union_of_disjoint (disjoint_left.mpr fun i h h' => PM x h h')]
  congr 1; ext i; simp only [mem_S, mem_union, mem_P, mem_M]
  cases x.1 i <;> cases x.2 i <;> simp

/-- The positions `Q` are nonzero. -/
lemma col_Q {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (Q : Finset (Fin n)) (ev : Col n → Prop)
    (hev : ∀ x, ev x → Q ⊆ S x) :
    PC (mu n p) ev ≤ (4 * p) ^ Q.card := by
  have := col_ev (α := 1) (β := 1) (K := 1) hp0 hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) Q ev fun x hx => ⟨hev x hx, by simp⟩
  refine this.trans (le_of_eq ?_)
  rw [show p * (n : ℝ) * (1 + 1 - 2) / 2 = 0 by ring]; simp

/-- Short. -/
lemma col_short {p a : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (ha : 0 < a) (ha1 : a ≤ 1) (τ : ℕ)
    (Q : Finset (Fin n)) (ev : Col n → Prop) (hev : ∀ x, ev x → Q ⊆ S x ∧ (P x).card < τ) :
    PC (mu n p) ev
      ≤ (4 * p) ^ Q.card * (Real.exp (p * n * (a - 1) / 2) / a ^ τ) := by
  have := col_ev (α := a) (β := 1) (K := (a ^ τ)⁻¹) hp0 hp ha.le (by linarith) (by norm_num)
    (by norm_num) (by positivity) Q ev fun x hx => ⟨(hev x hx).1, by
      rw [one_pow, mul_one, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one ha.le ha1 (hev x hx).2.le⟩
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - 2 = a - 1 by ring, div_eq_inv_mul (Real.exp _) (a ^ τ)]

/-- At most `z` nonzero entries. -/
lemma col_light {p a : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (ha : 0 < a) (ha1 : a ≤ 1) (z : ℕ)
    (Q : Finset (Fin n)) (ev : Col n → Prop) (hev : ∀ x, ev x → Q ⊆ S x ∧ (S x).card ≤ z) :
    PC (mu n p) ev
      ≤ (4 * p) ^ Q.card * (Real.exp (p * n * (a - 1)) / a ^ z) := by
  have := col_ev (α := a) (β := a) (K := (a ^ z)⁻¹) hp0 hp ha.le (by linarith) ha.le
    (by linarith) (by positivity) Q ev fun x hx => ⟨(hev x hx).1, by
      rw [← pow_add, ← card_PM, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one ha.le ha1 (hev x hx).2⟩
  refine this.trans (le_of_eq ?_)
  rw [show p * (n : ℝ) * (a + a - 2) / 2 = p * n * (a - 1) by ring, div_eq_inv_mul (Real.exp _) (a ^ z)]

/-- Fewer than `t` entries `-1`. -/
lemma col_fewM {p a : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (ha : 0 < a) (ha1 : a ≤ 1) (t : ℕ)
    (Q : Finset (Fin n)) (ev : Col n → Prop) (hev : ∀ x, ev x → Q ⊆ S x ∧ (M x).card < t) :
    PC (mu n p) ev
      ≤ (4 * p) ^ Q.card * (Real.exp (p * n * (a - 1) / 2) / a ^ t) := by
  have := col_ev (α := 1) (β := a) (K := (a ^ t)⁻¹) hp0 hp (by norm_num) (by norm_num) ha.le
    (by linarith) (by positivity) Q ev fun x hx => ⟨(hev x hx).1, by
      rw [one_pow, one_mul, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one ha.le ha1 (hev x hx).2.le⟩
  refine this.trans (le_of_eq ?_)
  rw [show 1 + a - 2 = a - 1 by ring, div_eq_inv_mul (Real.exp _) (a ^ t)]

/-- Many nonzero entries. -/
lemma col_heavy {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (u : ℕ) (ev : Col n → Prop)
    (hev : ∀ x, ev x → u < (S x).card) :
    PC (mu n p) ev ≤ Real.exp (p * n) / 2 ^ u := by
  have := col_ev (α := 2) (β := 2) (K := (2 ^ u)⁻¹) hp0 hp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by positivity) ∅ ev fun x hx => ⟨by simp, by
      rw [← pow_add, ← card_PM, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) (hev x hx).le⟩
  refine this.trans (le_of_eq ?_)
  rw [card_empty, pow_zero, one_mul, show p * (n : ℝ) * (2 + 2 - 2) / 2 = p * n by ring,
    div_eq_inv_mul]

/-- Short, and yet many nonzero entries. -/
lemma col_cap {p a b : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hb2 : b ≤ 2) (τ z₁ : ℕ) (ev : Col n → Prop)
    (hev : ∀ x, ev x → (P x).card < τ ∧ z₁ < (S x).card) :
    PC (mu n p) ev
      ≤ b ^ τ * Real.exp (p * n * (a + b - 2) / 2) / (a ^ τ * b ^ z₁) := by
  have := col_ev (α := a) (β := b) (K := b ^ τ / (a ^ τ * b ^ z₁)) hp0 hp ha.le (by linarith)
    (by linarith) hb2 (by positivity) ∅ ev fun x hx => ⟨by simp, by
      obtain ⟨h1, h2⟩ := hev x hx
      have e1 : a ^ τ ≤ a ^ (P x).card := pow_le_pow_of_le_one ha.le ha1 h1.le
      have e2 : b ^ z₁ ≤ b ^ τ * b ^ (M x).card := by
        rw [← pow_add]; exact pow_le_pow_right₀ hb (by rw [card_PM] at h2; omega)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc a ^ τ * b ^ z₁ ≤ a ^ (P x).card * (b ^ τ * b ^ (M x).card) := by gcongr
        _ = _ := by ring⟩
  refine this.trans (le_of_eq ?_)
  rw [card_empty, pow_zero, one_mul]; ring

/-- A fixed set `G` contains `r` nonzero entries. -/
lemma col_share {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (G : Finset (Fin n)) (K r : ℕ)
    (hG : G.card ≤ K) (ev : Col n → Prop) (hev : ∀ x, ev x → r ≤ (S x ∩ G).card) :
    PC (mu n p) ev ≤ (K.choose r : ℝ) * (4 * p) ^ r := by
  have h1 : p ≤ 1 := by linarith
  unfold PC
  calc _ ≤ ∑ x : Col n, mu n p x * ∑ Q ∈ powersetCard r G, (if Q ⊆ S x then (1 : ℝ) else 0) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (sgnLawC_nonneg hp0 h1 x)
        by_cases h : ev x
        · rw [if_pos h]
          obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq (hev x h)
          have hm : Q ∈ powersetCard r G := mem_powersetCard.mpr ⟨hQ.trans inter_subset_right, hc⟩
          have := single_le_sum (f := fun Q => if Q ⊆ S x then (1 : ℝ) else 0)
            (fun Q _ => by split_ifs <;> norm_num) hm
          simpa [hQ.trans inter_subset_left] using this
        · rw [if_neg h]; exact sum_nonneg fun Q _ => by split_ifs <;> norm_num
    _ = ∑ Q ∈ powersetCard r G, PC (mu n p) (fun x => Q ⊆ S x) := by
        unfold PC; simp_rw [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun Q _ => sum_congr rfl fun x _ => ?_
        congr 1; split_ifs <;> rfl
    _ ≤ ∑ _Q ∈ powersetCard r G, (4 * p) ^ r := sum_le_sum fun Q hQ => by
        have := col_Q hp0 hp Q (fun x => Q ⊆ S x) fun x h => h
        rwa [(mem_powersetCard.mp hQ).2] at this
    _ ≤ _ := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
        gcongr
end Col

section Typical
variable {n : ℕ} [NeZero n] {κ : Type} [Fintype κ] [DecidableEq κ]
open Classical

lemma Bad_mono {τ z : ℕ} {J J' : Finset κ} (hJ : J ⊆ J') {C : κ → Col n} {l : κ}
    (h : Bad τ z J C l) : Bad τ z J' C l := by
  obtain ⟨j, hj, h1, h2, h3, h4⟩ := h
  refine ⟨j, hJ hj, h1, h2, h3, h4.imp id ?_⟩
  rintro ⟨j₂, hj₂, h5⟩; exact ⟨j₂, hJ hj₂, h5⟩

lemma Bad_dep {τ z : ℕ} (i₀ : κ) (C : κ → Col n) (y : Col n) {l : κ} (hl : l ≠ i₀) :
    Bad τ z (univ.erase i₀) (Function.update C i₀ y) l ↔ Bad τ z (univ.erase i₀) C l := by
  unfold Bad
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hj' := (mem_erase.mp hj).1
  rw [Function.update_of_ne hj', Function.update_of_ne hl]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => or_congr Iff.rfl ?_
  refine exists_congr fun j₂ => and_congr_right fun hj₂ => ?_
  rw [Function.update_of_ne (mem_erase.mp hj₂).1]

lemma Gex_dep {τ z : ℕ} (i₀ : κ) (C : κ → Col n) (y : Col n) :
    Gex τ z (Function.update C i₀ y) i₀ = Gex τ z C i₀ := by
  ext i; rw [mem_Gex, mem_Gex]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  rw [Bad_dep i₀ C y hl, Function.update_of_ne hl]

lemma Gex_card {τ z N u : ℕ} (C : κ → Col n) (hu : ∀ j, (S (C j)).card ≤ u)
    (hN : (univ.filter fun l => Bad τ z univ C l).card ≤ N) (i₀ : κ) :
    (Gex τ z C i₀).card ≤ N * u := by
  have : Gex τ z C i₀ ⊆ (univ.filter fun l => Bad τ z univ C l).biUnion fun l => S (C l) := by
    intro i hi; obtain ⟨l, -, hb, h⟩ := mem_Gex.mp hi
    exact mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, Bad_mono (erase_subset _ _) hb⟩, h⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _l ∈ univ.filter (fun l => Bad τ z univ C l), u := sum_le_sum fun l _ => hu l
    _ ≤ N * u := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hN

set_option maxHeartbeats 1000000 in
/-- **The typical situation fails with small probability**, apart from columns without `+1`. -/
theorem Pr_typ {p a a₂ a₃ a₄ b : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (ha : 0 < a) (ha1 : a ≤ 1)
    (ha₂ : 0 < a₂) (ha₂1 : a₂ ≤ 1) (ha₃ : 0 < a₃) (ha₃1 : a₃ ≤ 1) (ha₄ : 0 < a₄) (ha₄1 : a₄ ≤ 1)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) {τ z z₁ ℓ u m₁ s N : ℕ} (hN : 0 < N)
    (Uf : κ → Col n → Finset (Fin n)) (hUf : ∀ k x, (Uf k x).card ≤ s) {m T Lt H Z3 : ℝ}
    (hm : m = Fintype.card κ) (hT : T = Real.exp (p * n * (a - 1) / 2) / a ^ τ)
    (hLt : Lt = Real.exp (p * n * (a₂ - 1)) / a₂ ^ z)
    (hH : H = Real.exp (p * n * (a₃ - 1) / 2) / a₃ ^ m₁)
    (hZ : Z3 = b ^ τ * Real.exp (p * n * (a + b - 2) / 2) / (a ^ τ * b ^ z₁)) :
    PG (mu n p) (fun C : κ → Col n => ¬ Typ τ z z₁ ℓ u m₁ C fun k => Uf k (C k))
      ≤ PG (mu n p) (fun C : κ → Col n => ∃ j, ¬ (P (C j)).Nonempty)
        + (m * (Real.exp (p * n) / 2 ^ u) + m * (Real.exp (p * n * (a₄ - 1)) / a₄ ^ ℓ) + m * Z3
          + m ^ 2 * (T * (4 * p * T)) + m ^ 2 * (T * (4 * p * H))
          + m ^ 2 * (T * (u * ((4 * p) ^ 2 * Lt)))
          + m ^ 3 * (T * (T * (u * (4 * p) ^ 3)))
          + m * (m * (T * (4 * p * Lt)) + m ^ 2 * (T * (T * (4 * p) ^ 2))) / N
          + m * (((N * u).choose 10 : ℝ) * (4 * p) ^ 10)
          + m ^ 2 * ((s.choose 5 : ℝ) * (4 * p) ^ 5)) := by
  have h1 : p ≤ 1 := by linarith
  have μ0 : ∀ x : Col n, 0 ≤ mu n p x := sgnLawC_nonneg hp0 h1
  have μ1 : ∑ x : Col n, mu n p x = 1 := sgnLawC_sum p
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hLt0 : 0 ≤ Lt := by rw [hLt]; positivity
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hoff : ((univ : Finset κ).offDiag.card : ℝ) ≤ m ^ 2 := by
    rw [offDiag_card, card_univ, hm, sq]; exact_mod_cast Nat.sub_le _ _
  have cS : PC (mu n p) (fun x : Col n => (P x).card < τ) ≤ T := by
    have := col_short hp0 hp ha ha1 τ ∅ (fun x : Col n => (P x).card < τ) fun x h => ⟨by simp, h⟩
    rwa [card_empty, pow_zero, one_mul, ← hT] at this
  have one : ∀ (ev : Col n → Prop) (β : ℝ),
      PC (mu n p) ev ≤ β →
      PG (mu n p) (fun C : κ → Col n => ∃ j ∈ (univ : Finset κ), ev (C j)) ≤ m * β := by
    intro ev β h
    refine (PG_ex μ0 univ (fun j C => ev (C j)) β fun j _ => ?_).trans (le_of_eq (by
      rw [card_univ, hm]))
    unfold PG; rw [Ex_col μ1 j fun x => if ev x then (1 : ℝ) else 0]; exact h
  have two : ∀ (R : Col n → Col n → Prop) (β : ℝ), 0 ≤ β →
      (∀ x, (P x).card < τ → PC (mu n p) (R x) ≤ β) →
      PG (mu n p) (fun C : κ → Col n => ∃ e ∈ (univ : Finset κ).offDiag,
        (P (C e.1)).card < τ ∧ R (C e.1) (C e.2)) ≤ m ^ 2 * (T * β) := by
    intro R β hβ h
    have hall : ∀ e ∈ (univ : Finset κ).offDiag, PG (mu n p) (fun C : κ → Col n =>
        (P (C e.1)).card < τ ∧ R (C e.1) (C e.2)) ≤ T * β := fun e he =>
      PG_two μ0 μ1 (mem_offDiag.mp he).2.2 (fun x => (P x).card < τ) R hβ cS h
    have h3 := PG_ex μ0 (univ : Finset κ).offDiag (fun (e : κ × κ) (C : κ → Col n) =>
      (P (C e.1)).card < τ ∧ R (C e.1) (C e.2)) (T * β) hall
    exact h3.trans (mul_le_mul_of_nonneg_right hoff (mul_nonneg hT0 hβ))
  have three : ∀ (R : Col n → Col n → Col n → Prop) (β : ℝ), 0 ≤ β → (∀ x x₂, (P x).card < τ →
      (P x₂).card < τ → PC (mu n p) (R x x₂) ≤ β) →
      ∀ j j₂ l : κ, j₂ ≠ j → j ≠ l → j₂ ≠ l → PG (mu n p) (fun C : κ → Col n =>
        (P (C j)).card < τ ∧ (P (C j₂)).card < τ ∧ R (C j) (C j₂) (C l)) ≤ T * (T * β) :=
    fun R β hβ h j j₂ l e1 e2 e3 =>
      PG_three μ0 μ1 e1 e2 e3 (fun x => (P x).card < τ) R hT0 hβ cS h
  -- the bad events
  have b1 := one (fun x => u < (S x).card) _ (col_heavy hp0 hp u _ fun x h => h)
  have b2 := one (fun x => (S x).card ≤ ℓ) (Real.exp (p * n * (a₄ - 1)) / a₄ ^ ℓ) (by
    have := col_light hp0 hp ha₄ ha₄1 ℓ ∅ (fun x : Col n => (S x).card ≤ ℓ) fun x h => ⟨by simp, h⟩
    rwa [card_empty, pow_zero, one_mul] at this)
  have b3 := one (fun x => (P x).card < τ ∧ z₁ < (S x).card) _
    (col_cap hp0 hp ha ha1 hb hb2 τ z₁ _ fun x h => h)
  have b5 := two (fun x y => pos x ∈ S y ∧ (P y).card < τ) (4 * p * T) (by positivity) fun x _ => by
    have := col_short hp0 hp ha ha1 τ {pos x} (fun y : Col n => pos x ∈ S y ∧ (P y).card < τ)
      fun y h => ⟨by simpa using h.1, h.2⟩
    rwa [card_singleton, pow_one, ← hT] at this
  have b6 := two (fun x y => pos x ∈ S y ∧ (M y).card < m₁) (4 * p * H) (by positivity)
    fun x _ => by
    have := col_fewM hp0 hp ha₃ ha₃1 m₁ {pos x} (fun y : Col n => pos x ∈ S y ∧ (M y).card < m₁)
      fun y h => ⟨by simpa using h.1, h.2⟩
    rwa [card_singleton, pow_one, ← hH] at this
  have sumb : ∀ (x : Col n) (R : Fin n → Col n → Prop) (β : ℝ), 0 ≤ β →
      (∀ b ∈ (S x).erase (pos x), PC (mu n p) (R b) ≤ β) →
      PC (mu n p) (fun y => (S x).card ≤ u ∧ ∃ b ∈ (S x).erase (pos x), R b y) ≤ u * β := by
    intro x R β hβ h
    unfold PC at h ⊢
    by_cases hx : (S x).card ≤ u
    · calc _ ≤ ∑ y : Col n, mu n p y * ∑ b ∈ (S x).erase (pos x), (if R b y then (1 : ℝ) else 0) := by
            refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (μ0 y)
            by_cases hy : ∃ b ∈ (S x).erase (pos x), R b y
            · rw [if_pos ⟨hx, hy⟩]; obtain ⟨b, hb, hR⟩ := hy
              have := single_le_sum (f := fun b => if R b y then (1 : ℝ) else 0)
                (fun b _ => by split_ifs <;> norm_num) hb
              simpa [hR] using this
            · rw [if_neg fun h => hy h.2]; exact sum_nonneg fun b _ => by split_ifs <;> norm_num
        _ = ∑ b ∈ (S x).erase (pos x), ∑ y : Col n, mu n p y * (if R b y then (1 : ℝ) else 0) := by
            simp_rw [mul_sum]; exact sum_comm
        _ ≤ ∑ _b ∈ (S x).erase (pos x), β := sum_le_sum h
        _ ≤ u * β := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le.trans hx) hβ
    · simp only [hx, false_and, if_false, mul_zero, sum_const_zero]; positivity
  have b10 := two (fun x y => (S x).card ≤ u ∧ ∃ b ∈ (S x).erase (pos x),
      ((pos x ∈ S y ∧ b ∈ S y) ∧ (S y).card ≤ z)) (u * ((4 * p) ^ 2 * Lt)) (by positivity)
    fun x _ => sumb x _ _ (by positivity) fun b hb => by
      have := col_light hp0 hp ha₂ ha₂1 z {pos x, b}
        (fun y : Col n => (pos x ∈ S y ∧ b ∈ S y) ∧ (S y).card ≤ z)
        fun y h => ⟨by intro i hi; simp only [mem_insert, mem_singleton] at hi
                       rcases hi with rfl | rfl; exacts [h.1.1, h.1.2], h.2⟩
      rwa [card_pair (Ne.symm (mem_erase.mp hb).1), ← hLt] at this
  have b11 : PG (mu n p) (fun C : κ → Col n => ∃ e ∈ ((univ : Finset κ) ×ˢ (univ : Finset κ)) ×ˢ
      (univ : Finset κ), (e.1.2 ≠ e.1.1 ∧ e.1.1 ≠ e.2 ∧ e.1.2 ≠ e.2) ∧ (P (C e.1.1)).card < τ ∧
        (P (C e.1.2)).card < τ ∧ pos (C e.1.2) ∉ S (C e.1.1) ∧ pos (C e.1.1) ∈ S (C e.1.1) ∧
        (S (C e.1.1)).card ≤ u ∧ ∃ b ∈ (S (C e.1.1)).erase (pos (C e.1.1)),
          pos (C e.1.1) ∈ S (C e.2) ∧ pos (C e.1.2) ∈ S (C e.2) ∧ b ∈ S (C e.2))
      ≤ m ^ 3 * (T * (T * (u * (4 * p) ^ 3))) := by
    refine (PG_ex μ0 _ _ (T * (T * (u * (4 * p) ^ 3))) fun e _ => ?_).trans (le_of_eq (by
      rw [card_product, card_product, card_univ, hm]; push_cast; ring))
    by_cases he : e.1.2 ≠ e.1.1 ∧ e.1.1 ≠ e.2 ∧ e.1.2 ≠ e.2
    · refine (PG_mono μ0 fun C h => h.2).trans ?_
      refine three (fun x x₂ y => pos x₂ ∉ S x ∧ pos x ∈ S x ∧ (S x).card ≤ u ∧
        ∃ b ∈ (S x).erase (pos x), pos x ∈ S y ∧ pos x₂ ∈ S y ∧ b ∈ S y) _ (by positivity)
        (fun x x₂ _ _ => ?_) _ _ _ he.1 he.2.1 he.2.2
      by_cases hx : pos x₂ ∉ S x ∧ pos x ∈ S x
      · refine le_trans (le_of_eq (by simp only [hx.1, hx.2, not_false_iff, true_and])) (sumb x
            (fun b y => pos x ∈ S y ∧ pos x₂ ∈ S y ∧ b ∈ S y) ((4 * p) ^ 3) (by positivity)
              fun b hb => ?_)
        have hb1 := (mem_erase.mp hb).1
        have hb2 := (mem_erase.mp hb).2
        have hd1 : pos x ≠ pos x₂ := fun e => hx.1 (e ▸ hx.2)
        have hd2 : pos x₂ ≠ b := fun e => hx.1 (e ▸ hb2)
        have := col_Q hp0 hp {pos x, pos x₂, b}
          (fun y : Col n => pos x ∈ S y ∧ pos x₂ ∈ S y ∧ b ∈ S y) fun y h => by
            intro i hi; simp only [mem_insert, mem_singleton] at hi
            rcases hi with rfl | rfl | rfl; exacts [h.1, h.2.1, h.2.2]
        rwa [card_eq_three.mpr ⟨_, _, _, hd1, hb1.symm, hd2, rfl⟩] at this
      · have : ∀ y : Col n, ¬ (pos x₂ ∉ S x ∧ pos x ∈ S x ∧ (S x).card ≤ u ∧
            ∃ b ∈ (S x).erase (pos x), pos x ∈ S y ∧ pos x₂ ∈ S y ∧ b ∈ S y) :=
          fun y h => hx ⟨h.1, h.2.1⟩
        simp only [PC, this, if_false, mul_zero, sum_const_zero]; positivity
    · unfold PG Ex
      simp only [he, false_and, if_false, mul_zero, sum_const_zero]; positivity
  have b7 : PG (mu n p) (fun C : κ → Col n => N < (univ.filter fun l => Bad τ z univ C l).card)
      ≤ m * (m * (T * (4 * p * Lt)) + m ^ 2 * (T * (T * (4 * p) ^ 2))) / N := by
    rw [hm]
    refine PG_markov μ0 μ1 (fun C l => Bad τ z univ C l) N hN _ fun l => ?_
    rw [← hm]
    refine (PG_mono μ0 (Q := fun C => (∃ j ∈ univ.erase l, (P (C j)).card < τ ∧
        (pos (C j) ∈ S (C l) ∧ (S (C l)).card ≤ z)) ∨
      (∃ e ∈ (univ : Finset κ) ×ˢ (univ : Finset κ), (e.2 ≠ e.1 ∧ e.1 ≠ l ∧ e.2 ≠ l) ∧
        (P (C e.1)).card < τ ∧ (P (C e.2)).card < τ ∧
          (pos (C e.2) ≠ pos (C e.1) ∧ pos (C e.1) ∈ S (C l) ∧ pos (C e.2) ∈ S (C l)))) ?_).trans ?_
    · rintro C ⟨j, -, a1, a2, a3, a4⟩
      rcases a4 with a4 | ⟨j₂, -, c1, c2, c3, c4, c5⟩
      · exact Or.inl ⟨j, mem_erase.mpr ⟨a1, mem_univ _⟩, a2, a3, a4⟩
      · exact Or.inr ⟨(j, j₂), by simp, ⟨c2, a1, c1⟩, a2, c3, c5, a3, c4⟩
    · refine (PG_or μ0 _ _).trans (add_le_add ?_ ?_)
      · refine (PG_ex μ0 _ _ (T * (4 * p * Lt)) fun j hj => ?_).trans
          (mul_le_mul_of_nonneg_right ?_ (by positivity))
        · refine PG_two μ0 μ1 (mem_erase.mp hj).1 (fun x => (P x).card < τ)
            (fun x y => pos x ∈ S y ∧ (S y).card ≤ z) (by positivity) cS fun x _ => ?_
          have := col_light hp0 hp ha₂ ha₂1 z {pos x}
            (fun y : Col n => pos x ∈ S y ∧ (S y).card ≤ z) fun y h => ⟨by simpa using h.1, h.2⟩
          rwa [card_singleton, pow_one, ← hLt] at this
        · rw [hm]; exact_mod_cast card_erase_le.trans (by rw [card_univ])
      · refine (PG_ex μ0 _ _ (T * (T * (4 * p) ^ 2)) fun e _ => ?_).trans (le_of_eq (by
          rw [card_product, card_univ, hm]; push_cast; ring))
        by_cases he : e.2 ≠ e.1 ∧ e.1 ≠ l ∧ e.2 ≠ l
        · refine (PG_mono μ0 fun C h => h.2).trans ?_
          refine three (fun x x₂ y => pos x₂ ≠ pos x ∧ pos x ∈ S y ∧ pos x₂ ∈ S y) _ (by positivity)
            (fun x x₂ _ _ => ?_) _ _ _ he.1 he.2.1 he.2.2
          by_cases hx : pos x₂ ≠ pos x
          · have := col_Q hp0 hp {pos x, pos x₂}
              (fun y : Col n => pos x₂ ≠ pos x ∧ pos x ∈ S y ∧ pos x₂ ∈ S y) fun y h => by
                intro i hi; simp only [mem_insert, mem_singleton] at hi
                rcases hi with rfl | rfl; exacts [h.2.1, h.2.2]
            rwa [card_pair hx.symm] at this
          · simp only [PC, hx, false_and, if_false, mul_zero, sum_const_zero]; positivity
        · unfold PG Ex
          simp only [he, false_and, if_false, mul_zero, sum_const_zero]; positivity
  have b8 : PG (mu n p) (fun C : κ → Col n => ∃ l ∈ (univ : Finset κ),
      (Gex τ z C l).card ≤ N * u ∧ 10 ≤ (S (C l) ∩ Gex τ z C l).card)
      ≤ m * (((N * u).choose 10 : ℝ) * (4 * p) ^ 10) := by
    refine (PG_ex μ0 univ _ (((N * u).choose 10 : ℝ) * (4 * p) ^ 10) fun l _ => ?_).trans
      (le_of_eq (by rw [card_univ, hm]))
    unfold PG
    rw [Ex_int μ1 l]
    refine (Ex_mono μ0 (G := fun _ => 1 * (((N * u).choose 10 : ℝ) * (4 * p) ^ 10))
      fun C => ?_).trans (le_of_eq (by rw [Ex_mul, Ex_one μ1, one_mul]))
    simp only [Function.update_self, Gex_dep, one_mul]
    by_cases hG : (Gex τ z C l).card ≤ N * u
    · have h9 := col_share hp0 hp (Gex τ z C l) (N * u) 10 hG
        (fun x : Col n => 10 ≤ (S x ∩ Gex τ z C l).card) fun x h => h
      refine le_trans (le_of_eq ?_) h9
      unfold PC; refine sum_congr rfl fun y _ => ?_
      congr 1; simp only [hG, true_and]
      by_cases h : 10 ≤ (S y ∩ Gex τ z C l).card
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    · simp only [hG, false_and, if_false, mul_zero, sum_const_zero]; positivity
  have b9 : PG (mu n p) (fun C : κ → Col n => ∃ e ∈ (univ : Finset κ).offDiag,
      5 ≤ (S (C e.1) ∩ Uf e.2 (C e.2)).card) ≤ m ^ 2 * ((s.choose 5 : ℝ) * (4 * p) ^ 5) := by
    refine (PG_ex μ0 _ _ ((s.choose 5 : ℝ) * (4 * p) ^ 5) fun e he => ?_).trans
      (mul_le_mul_of_nonneg_right hoff (by positivity))
    have hne := (mem_offDiag.mp he).2.2
    unfold PG
    rw [Ex_int μ1 e.1]
    refine (Ex_mono μ0 (G := fun _ => 1 * ((s.choose 5 : ℝ) * (4 * p) ^ 5))
      fun C => ?_).trans (le_of_eq (by rw [Ex_mul, Ex_one μ1, one_mul]))
    simp only [Function.update_self, Function.update_of_ne hne.symm, one_mul]
    have h9 := col_share hp0 hp (Uf e.2 (C e.2)) s 5 (hUf _ _)
      (fun x : Col n => 5 ≤ (S x ∩ Uf e.2 (C e.2)).card) fun x h => h
    refine le_trans (le_of_eq ?_) h9
    unfold PC; refine sum_congr rfl fun y _ => ?_
    congr 1; dsimp only
    by_cases h : 5 ≤ (S y ∩ Uf e.2 (C e.2)).card
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  -- all together
  have ball := (PG_or μ0 _ _).trans (add_le_add b1 ((PG_or μ0 _ _).trans (add_le_add b2
      ((PG_or μ0 _ _).trans (add_le_add b3 ((PG_or μ0 _ _).trans (add_le_add b5
      ((PG_or μ0 _ _).trans (add_le_add b6 ((PG_or μ0 _ _).trans (add_le_add b10
      ((PG_or μ0 _ _).trans (add_le_add b11 ((PG_or μ0 _ _).trans (add_le_add b7
      ((PG_or μ0 _ _).trans (add_le_add b8 b9)))))))))))))))))
  refine (PG_mono μ0 ?_).trans ((PG_or μ0 (fun C : κ → Col n => ∃ j, ¬ (P (C j)).Nonempty) _).trans
    (add_le_add le_rfl (ball.trans (le_of_eq (by rw [hZ]; ring)))))
  intro C hC
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨d0, d1, d2, d3, d5, d6, d10, d11, d7, d8, d9⟩ := hcon
  push_neg at d0 d1 d2 d3 d7 d8 d9
  have gu : ∀ j, (S (C j)).card ≤ u := fun j => d1 j (mem_univ j)
  have hS0 : ∀ j, pos (C j) ∈ S (C j) := fun j => P_sub _ (pos_mem (d0 j))
  have g5 : ∀ j l, j ≠ l → (P (C j)).card < τ → (P (C l)).card < τ → pos (C j) ∉ S (C l) :=
    fun j l hjl hj hl hin => d5 ⟨(j, l), by simp [hjl], hj, hin, hl⟩
  refine hC ⟨d0, gu, fun j => (d2 j (mem_univ j)).le, fun j hj => ?_, g5, fun j l hjl hj hin => ?_,
    fun l => ?_, fun j k hjk => ?_, fun j l hjl hj hin hz b hb hbp hbl => ?_,
    fun j j₂ l h1 h2 h3 hj hj₂ hin hin₂ b hb hbp hbl => ?_⟩
  · exact d3 j (mem_univ j) hj
  · by_contra hc; exact d6 ⟨(j, l), by simp [hjl], hj, hin, not_le.mp hc⟩
  · have := d8 l (mem_univ l) (Gex_card C gu d7 l); omega
  · have := d9 (j, k) (by simp [hjk])
    have h' : (S (C j) ∩ Uf k (C k)).card < 5 := this
    omega
  · exact d10 ⟨(j, l), by simp [hjl], hj, gu j, b, mem_erase.mpr ⟨hbp, hb⟩, ⟨hin, hbl⟩, hz⟩
  · exact d11 ⟨((j, j₂), l), by simp, ⟨h3, h1, h2⟩, hj, hj₂, g5 j₂ j h3 hj₂ hj, hS0 j, gu j, b,
      mem_erase.mpr ⟨hbp, hb⟩, hin, hin₂, hbl⟩
end Typical

end SuperGap.Sgn
