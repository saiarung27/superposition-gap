import SuperGap.Threshold
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem B: outputs that make every `muT` large (triple construction)

Part 1: columns with exactly `τ` ones, written as indicator columns of `τ`-sets; the weight
`wt` is constant on them; the threshold rule with outputs `w · 1_{P k}` captures such a column
exactly when it contains the triple `P k`.
-/

section Part1
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- Indicator column of a set of positions. -/
def ind (S : Finset δ) : δ → Bool := fun j => decide (j ∈ S)

lemma ones_ind (S : Finset δ) : ones (ind S) = S.card := by
  unfold ones ind; congr 1; ext j; simp

lemma ind_inj : Function.Injective (ind : Finset δ → δ → Bool) := by
  intro S T h; ext j; have := congrFun h j; simpa [ind] using this

lemma wt_ind (p : ℝ) (S : Finset δ) :
    wt p (ind S) = p ^ S.card * (1 - p) ^ (Fintype.card δ - S.card) := by
  unfold wt ind
  rw [prod_ite]
  have h1 : (univ.filter fun j => decide (j ∈ S) = true) = S := by ext j; simp
  have h2 : (univ.filter fun j => ¬ decide (j ∈ S) = true) = Sᶜ := by ext j; simp
  rw [h1, h2, prod_const, prod_const, card_compl]

/-- Outputs of the construction: weight `w` on the triple `P k`, zero elsewhere. -/
def yv (P : κ → Finset δ) (w : ℤ) (k : κ) : δ → ℤ := fun j => if j ∈ P k then w else 0

lemma overlap_ind (P : κ → Finset δ) (w : ℤ) (k : κ) (S : Finset δ) :
    (∑ j, if ind S j then yv P w k j else 0) = w * ((S ∩ P k).card : ℤ) := by
  have : ∀ j, (if ind S j then yv P w k j else 0) = if j ∈ S ∩ P k then w else 0 := by
    intro j; by_cases a : j ∈ S <;> by_cases b : j ∈ P k <;> simp [ind, yv, a, b]
  simp_rw [this]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- Step 4 of the proof: a column with `τ` ones is captured by `yv P w k` iff it contains `P k`. -/
lemma thr_ind_iff (P : κ → Finset δ) {w : ℤ} {τ : ℕ} (k : κ) (hP : (P k).card = 3)
    (hw1 : (τ : ℤ) ≤ 6 * w) (hw2 : 4 * w < τ) (hτ : 0 < τ) (S : Finset δ) (hS : S.card = τ) :
    thr (yv P w k) (ind S) ↔ P k ⊆ S := by
  unfold thr
  rw [overlap_ind, ones_ind, hS]
  have hw0 : 0 < w := by have : (0 : ℤ) < τ := by exact_mod_cast hτ
                         linarith
  constructor
  · rintro ⟨-, h⟩
    by_contra hsub
    have hlt : (S ∩ P k).card < 3 := by
      rw [← hP]
      refine card_lt_card ⟨inter_subset_right, fun hh => hsub ?_⟩
      exact fun x hx => (mem_inter.mp (hh hx)).1
    have : ((S ∩ P k).card : ℤ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hlt
    nlinarith
  · intro h
    refine ⟨hτ, ?_⟩
    rw [inter_eq_right.mpr h, hP]; push_cast; linarith

/-- The good `τ`-sets for output `k`: they contain `P k` and no other chosen triple. -/
noncomputable def good (P : κ → Finset δ) (τ : ℕ) (k : κ) : Finset (Finset δ) :=
  ((powersetCard τ univ).filter fun S => P k ⊆ S).filter fun S => ∀ l, l ≠ k → ¬ P l ⊆ S

lemma good_mem_T (P : κ → Finset δ) {w : ℤ} {τ : ℕ} (k : κ) (hP : ∀ l, (P l).card = 3)
    (hw1 : (τ : ℤ) ≤ 6 * w) (hw2 : 4 * w < τ) (hτ : 0 < τ) {S : Finset δ} (hS : S ∈ good P τ k) :
    Tset thr (yv P w) k (ind S) := by
  simp only [good, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
  obtain ⟨⟨hc, hk⟩, hl⟩ := hS
  refine ⟨(thr_ind_iff P k (hP k) hw1 hw2 hτ S hc).2 hk, fun l hlk h => hl l hlk ?_⟩
  exact (thr_ind_iff P l (hP l) hw1 hw2 hτ S hc).1 h

/-- The probability of `Tset` is at least the weight of the good sets. -/
lemma muT_ge_good {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : κ → Finset δ) {w : ℤ} {τ : ℕ}
    (k : κ) (hP : ∀ l, (P l).card = 3) (hw1 : (τ : ℤ) ≤ 6 * w) (hw2 : 4 * w < τ) (hτ : 0 < τ) :
    p ^ τ * (1 - p) ^ (Fintype.card δ - τ) * (good P τ k).card ≤ muT p thr (yv P w) k := by
  classical
  have hsum : ∑ S ∈ good P τ k, wt p (ind S)
      = p ^ τ * (1 - p) ^ (Fintype.card δ - τ) * (good P τ k).card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun S hS => ?_
    simp only [good, mem_filter, mem_powersetCard] at hS
    rw [wt_ind, hS.1.1.2]
  rw [← hsum, ← sum_image (fun S _ T _ h => ind_inj h)]
  unfold muT
  calc ∑ x ∈ (good P τ k).image ind, wt p x
      = ∑ x ∈ (good P τ k).image ind, wt p x * (if Tset thr (yv P w) k x then 1 else 0) := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
        rw [if_pos (good_mem_T P k hP hw1 hw2 hτ hS), mul_one]
    _ ≤ ∑ x : δ → Bool, wt p x * (if Tset thr (yv P w) k x then 1 else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          mul_nonneg (wt_nonneg h0 h1 x) (by split_ifs <;> norm_num)

end Part1

section Part2
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- At most `C(d-|U|, t-|U|)` of the `t`-sets contain `U`. -/
lemma card_super_le (U : Finset δ) (t : ℕ) :
    ((powersetCard t univ).filter fun S => U ⊆ S).card
      ≤ (Fintype.card δ - U.card).choose (t - U.card) := by
  have h : (univ \ U).card = Fintype.card δ - U.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  rw [← h, ← card_powersetCard]
  refine card_le_card_of_injOn (fun S => S \ U) (fun S hS => ?_) (fun S hS T hT hST => ?_)
  · simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hS.2, hS.1]
  · simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hS hT
    have := congrArg (· ∪ U) hST
    simpa [sdiff_union_of_subset hS.2, sdiff_union_of_subset hT.2] using this

/-- At least `C(d-|U|, t-|U|)` of the `t`-sets contain `U`, when `|U| ≤ t`. -/
lemma card_super_ge (U : Finset δ) (t : ℕ) (hU : U.card ≤ t) :
    (Fintype.card δ - U.card).choose (t - U.card)
      ≤ ((powersetCard t univ).filter fun S => U ⊆ S).card := by
  have h : (univ \ U).card = Fintype.card δ - U.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  rw [← h, ← card_powersetCard]
  refine card_le_card_of_injOn (fun T => T ∪ U) (fun T hT => ?_) (fun S hS T hT hST => ?_)
  · simp only [mem_coe, mem_powersetCard] at hT
    have hd : Disjoint T U := disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (hT.1 ha)).2 hb
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, subset_union_right⟩
    rw [card_union_of_disjoint hd, hT.2]; omega
  · simp only [mem_coe, mem_powersetCard] at hS hT
    have hdS : Disjoint S U := disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (hS.1 ha)).2 hb
    have hdT : Disjoint T U := disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (hT.1 ha)).2 hb
    have := congrArg (· \ U) hST
    simpa [union_sdiff_cancel_right hdS, union_sdiff_cancel_right hdT] using this

/-- Number of other triples that meet `P k`. -/
noncomputable def meets (P : κ → Finset δ) (k : κ) : ℕ :=
  ((univ.erase k).filter fun l => (P l ∩ P k).Nonempty).card

/-- Step 6 of the proof, as a count: the good sets number at least
`C(d-3,τ-3) - A·C(d-5,τ-5) - m·C(d-6,τ-6)`. -/
lemma good_card_ge (P : κ → Finset δ) (τ : ℕ) (k : κ) (hτ : 6 ≤ τ)
    (hP : ∀ l, (P l).card = 3) (hint : ∀ l, l ≠ k → (P l ∩ P k).card ≤ 1) :
    ((Fintype.card δ - 3).choose (τ - 3) : ℝ)
      - meets P k * (Fintype.card δ - 5).choose (τ - 5)
      - Fintype.card κ * (Fintype.card δ - 6).choose (τ - 6)
      ≤ (good P τ k).card := by
  classical
  set d := Fintype.card δ
  set A := (powersetCard τ univ).filter fun S => P k ⊆ S
  set F : κ → Finset (Finset δ) := fun l => (powersetCard τ univ).filter fun S => P k ∪ P l ⊆ S
  have hA : (d - 3).choose (τ - 3) ≤ A.card := by
    have := card_super_ge (P k) τ (by rw [hP k]; omega); rwa [hP k] at this
  have hsplit := card_filter_add_card_filter_not (s := A) (fun S => ∀ l, l ≠ k → ¬ P l ⊆ S)
  have hbad : (A.filter fun S => ¬ ∀ l, l ≠ k → ¬ P l ⊆ S) ⊆ (univ.erase k).biUnion F := by
    intro S hS
    simp only [A, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    push_neg at hS
    obtain ⟨⟨hc, hk⟩, l, hlk, hl⟩ := hS
    simp only [mem_biUnion, mem_erase, mem_univ, and_true, F, mem_filter, mem_powersetCard,
      subset_univ, true_and]
    exact ⟨l, hlk, hc, union_subset hk hl⟩
  have hF : ∀ l ∈ univ.erase k, ((F l).card : ℝ)
      ≤ if (P l ∩ P k).Nonempty then ((d - 5).choose (τ - 5) : ℝ) else (d - 6).choose (τ - 6) := by
    intro l hl
    have hlk : l ≠ k := ne_of_mem_erase hl
    have hu := card_union_add_card_inter (P k) (P l)
    rw [hP k, hP l, inter_comm] at hu
    split_ifs with hne
    · have h5 : 5 ≤ (P k ∪ P l).card := by have := hint l hlk; omega
      obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq h5
      have hsub : F l ⊆ (powersetCard τ univ).filter fun S => U ⊆ S :=
        fun S hS => by
          simp only [F, mem_filter] at hS ⊢; exact ⟨hS.1, hU.trans hS.2⟩
      have := (card_le_card hsub).trans (card_super_le U τ)
      rw [hUc] at this; exact_mod_cast this
    · have h0 : (P l ∩ P k).card = 0 := by
        rw [card_eq_zero]; exact not_nonempty_iff_eq_empty.mp hne
      have h6 : (P k ∪ P l).card = 6 := by omega
      have := card_super_le (P k ∪ P l) τ
      rw [h6] at this; exact_mod_cast this
  have hsum : ((A.filter fun S => ¬ ∀ l, l ≠ k → ¬ P l ⊆ S).card : ℝ)
      ≤ meets P k * (d - 5).choose (τ - 5) + Fintype.card κ * (d - 6).choose (τ - 6) := by
    have h1 : ((A.filter fun S => ¬ ∀ l, l ≠ k → ¬ P l ⊆ S).card : ℝ)
        ≤ ∑ l ∈ univ.erase k, ((F l).card : ℝ) := by
      exact_mod_cast (card_le_card hbad).trans card_biUnion_le
    refine h1.trans ((sum_le_sum hF).trans ?_)
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, meets]
    have hc : (((univ.erase k).filter fun l => ¬ (P l ∩ P k).Nonempty).card : ℝ)
        ≤ Fintype.card κ := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans
        ((card_le_card (erase_subset _ _)).trans (by rw [card_univ]))
    have hC : (0 : ℝ) ≤ (d - 6).choose (τ - 6) := by positivity
    nlinarith
  have : (A.card : ℝ) = (good P τ k).card
      + (A.filter fun S => ¬ ∀ l, l ≠ k → ¬ P l ⊆ S).card := by
    rw [← hsplit]; push_cast; rfl
  have hA' : ((d - 3).choose (τ - 3) : ℝ) ≤ A.card := by exact_mod_cast hA
  linarith

end Part2

section Part3
/-! Part 3: binomial-coefficient ratios and the error terms (steps 6–8 of the proof). -/

lemma choose3_cast (n : ℕ) (h : 3 ≤ n) :
    (n.choose 3 : ℝ) = n * (n - 1) * (n - 2) / 6 := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h2 : n.descFactorial 3 = (n - 2) * ((n - 1) * (n * 1)) := by
    simp [Nat.descFactorial_succ]
  rw [h2] at h1
  have h3 : (((n - 2) * ((n - 1) * (n * 1)) : ℕ) : ℝ) = ((Nat.factorial 3 * n.choose 3 : ℕ) : ℝ) := by
    rw [h1]
  push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)] at h3
  simp [Nat.factorial] at h3
  linarith

lemma choose2_cast (n : ℕ) : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n

/-- `C(d-3, τ-3) · d(d-1)(d-2) = C(d, τ) · τ(τ-1)(τ-2)`. -/
lemma ratio3 {d τ : ℕ} (h3 : 3 ≤ τ) (hτd : τ ≤ d) :
    ((d - 3).choose (τ - 3) : ℝ) * (d * (d - 1) * (d - 2))
      = (d.choose τ : ℝ) * (τ * (τ - 1) * (τ - 2)) := by
  have h := Nat.choose_mul (n := d) (k := τ) (s := 3) h3
  have hc : ((d.choose τ * τ.choose 3 : ℕ) : ℝ) = ((d.choose 3 * (d - 3).choose (τ - 3) : ℕ) : ℝ) := by
    rw [h]
  push_cast at hc
  rw [choose3_cast τ h3, choose3_cast d (h3.trans hτd)] at hc
  linarith

/-- `C(d-5, τ-5) · (d-3)(d-4) = C(d-3, τ-3) · (τ-3)(τ-4)`. -/
lemma ratio5 {d τ : ℕ} (h5 : 5 ≤ τ) (hτd : τ ≤ d) :
    ((d - 5).choose (τ - 5) : ℝ) * ((d - 3) * (d - 4))
      = ((d - 3).choose (τ - 3) : ℝ) * ((τ - 3) * (τ - 4)) := by
  have h := Nat.choose_mul (n := d - 3) (k := τ - 3) (s := 2) (by omega)
  rw [show d - 3 - 2 = d - 5 by omega, show τ - 3 - 2 = τ - 5 by omega] at h
  have hc : (((d - 3).choose (τ - 3) * (τ - 3).choose 2 : ℕ) : ℝ)
      = (((d - 3).choose 2 * (d - 5).choose (τ - 5) : ℕ) : ℝ) := by rw [h]
  push_cast at hc
  rw [choose2_cast, choose2_cast] at hc
  push_cast [Nat.cast_sub (by omega : 3 ≤ τ), Nat.cast_sub (by omega : 3 ≤ d)] at hc
  linarith

/-- `C(d-6, τ-6) · (d-3)(d-4)(d-5) = C(d-3, τ-3) · (τ-3)(τ-4)(τ-5)`. -/
lemma ratio6 {d τ : ℕ} (h6 : 6 ≤ τ) (hτd : τ ≤ d) :
    ((d - 6).choose (τ - 6) : ℝ) * ((d - 3) * (d - 4) * (d - 5))
      = ((d - 3).choose (τ - 3) : ℝ) * ((τ - 3) * (τ - 4) * (τ - 5)) := by
  have h := Nat.choose_mul (n := d - 3) (k := τ - 3) (s := 3) (by omega)
  rw [show d - 3 - 3 = d - 6 by omega, show τ - 3 - 3 = τ - 6 by omega] at h
  have hc : (((d - 3).choose (τ - 3) * (τ - 3).choose 3 : ℕ) : ℝ)
      = (((d - 3).choose 3 * (d - 6).choose (τ - 6) : ℕ) : ℝ) := by rw [h]
  push_cast at hc
  rw [choose3_cast (τ - 3) (by omega), choose3_cast (d - 3) (by omega)] at hc
  push_cast [Nat.cast_sub (by omega : 3 ≤ τ), Nat.cast_sub (by omega : 3 ≤ d)] at hc
  linarith

/-- Step 7: both error terms are at most `1/4`. -/
lemma err1 {A D T : ℝ} (hA0 : 0 ≤ A) (hAd : A ≤ D) (hT : 11 ≤ T) (hD : 25 ≤ D)
    (hC4 : 8 * T ^ 2 ≤ D) : A * ((T - 3) * (T - 4)) ≤ (1 / 4) * ((D - 3) * (D - 4)) := by
  have h1 : (T - 3) * (T - 4) ≤ T ^ 2 := by nlinarith
  have h2 : A * ((T - 3) * (T - 4)) ≤ D * T ^ 2 :=
    mul_le_mul hAd h1 (by nlinarith) (by linarith)
  have h3 : D * T ^ 2 ≤ D ^ 2 / 8 := by nlinarith
  nlinarith

lemma err2 {m D T : ℝ} (hm0 : 0 ≤ m) (hT : 11 ≤ T) (hD : 25 ≤ D)
    (hC5 : 8 * m * T ^ 3 ≤ D ^ 3) :
    m * ((T - 3) * (T - 4) * (T - 5)) ≤ (1 / 4) * ((D - 3) * (D - 4) * (D - 5)) := by
  have h1 : (T - 3) * (T - 4) * (T - 5) ≤ T ^ 3 := by nlinarith
  have h2 : m * ((T - 3) * (T - 4) * (T - 5)) ≤ m * T ^ 3 := mul_le_mul_of_nonneg_left h1 hm0
  have h3 : D ^ 3 ≤ 2 * ((D - 3) * (D - 4) * (D - 5)) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ D - 25) (by linarith : (0:ℝ) ≤ D - 25),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ D - 25) (by linarith : (0:ℝ) ≤ D - 25))
        (by linarith : (0:ℝ) ≤ D - 25)]
  nlinarith

/-- Step 8: `τ(τ-1)(τ-2) d³ ≥ (τ-2)³ d(d-1)(d-2)`. -/
lemma falling_ge {D T : ℝ} (hT : 2 ≤ T) (hTD : T ≤ D) :
    (T - 2) ^ 3 * (D * (D - 1) * (D - 2)) ≤ T * (T - 1) * (T - 2) * D ^ 3 := by
  have a : T * D ≥ (T - 2) * (D - 2) := by nlinarith
  have b : (T - 1) * D ≥ (T - 2) * (D - 1) := by nlinarith
  have hab : (T - 2) * (D - 2) * ((T - 2) * (D - 1)) ≤ T * D * ((T - 1) * D) :=
    mul_le_mul a b (by nlinarith) (by nlinarith)
  have hc : 0 ≤ (T - 2) * D := by nlinarith
  have := mul_le_mul_of_nonneg_left hab hc
  nlinarith

end Part3

section Part4
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- **Theorem B, abstract form.** For any family of triples with pairwise intersections of size at
most 1, each meeting at most `d` others, and any `τ ≥ 11` with `8τ² ≤ d` and `8mτ³ ≤ d³`
(`d ≥ 25`), the outputs `w · 1_{P k}` with `w = ⌈τ/6⌉` give, for every `k`,
`muT k ≥ ½ ((τ-2)/d)³ · C(d,τ) p^τ (1-p)^(d-τ)`. -/
theorem tripleB_abstract (P : κ → Finset δ) (hP : ∀ l, (P l).card = 3)
    (hint : ∀ k l, l ≠ k → (P l ∩ P k).card ≤ 1) (hmeet : ∀ k, meets P k ≤ Fintype.card δ)
    {τ : ℕ} (hτ : 11 ≤ τ) (hd : 25 ≤ Fintype.card δ) (hC4 : 8 * τ ^ 2 ≤ Fintype.card δ)
    (hC5 : 8 * Fintype.card κ * τ ^ 3 ≤ Fintype.card δ ^ 3)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : κ) :
    (1 / 2) * (((τ : ℝ) - 2) / Fintype.card δ) ^ 3
        * ((Fintype.card δ).choose τ * (p ^ τ * (1 - p) ^ (Fintype.card δ - τ)))
      ≤ muT p thr (yv P (((τ + 5) / 6 : ℕ) : ℤ)) k := by
  set d := Fintype.card δ with hdd
  set m := Fintype.card κ
  have hw1 : (τ : ℤ) ≤ 6 * (((τ + 5) / 6 : ℕ) : ℤ) := by
    have : τ ≤ 6 * ((τ + 5) / 6) := by omega
    exact_mod_cast this
  have hw2 : 4 * (((τ + 5) / 6 : ℕ) : ℤ) < τ := by
    have : 4 * ((τ + 5) / 6) < τ := by omega
    exact_mod_cast this
  have hτd : τ ≤ d := by nlinarith
  set c : ℝ := p ^ τ * (1 - p) ^ (d - τ)
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  have hmu := muT_ge_good h0 h1 P k hP hw1 hw2 (by omega)
  have hG := good_card_ge P τ k (by omega) hP (fun l hl => hint k l hl)
  set C3 : ℝ := ((d - 3).choose (τ - 3) : ℝ)
  set C5 : ℝ := ((d - 5).choose (τ - 5) : ℝ)
  set C6 : ℝ := ((d - 6).choose (τ - 6) : ℝ)
  set Cd : ℝ := (d.choose τ : ℝ)
  have hAd : (meets P k : ℝ) ≤ d := by exact_mod_cast hmeet k
  set A : ℝ := (meets P k : ℝ)
  have T11 : (11 : ℝ) ≤ τ := by exact_mod_cast hτ
  have D25 : (25 : ℝ) ≤ d := by exact_mod_cast hd
  have hC3 : 0 ≤ C3 := by positivity
  have hC4' : 8 * (τ : ℝ) ^ 2 ≤ d := by exact_mod_cast hC4
  have hC5' : 8 * (m : ℝ) * (τ : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := by exact_mod_cast hC5
  -- A·C5 ≤ C3/4
  have hAC5 : A * C5 ≤ C3 / 4 := by
    have e := err1 (A := A) (by positivity) hAd T11 D25 hC4'
    have r := ratio5 (d := d) (τ := τ) (by omega) hτd
    have hpos : (0 : ℝ) < ((d : ℝ) - 3) * ((d : ℝ) - 4) := by nlinarith
    have : A * C5 * (((d : ℝ) - 3) * ((d : ℝ) - 4)) ≤ C3 / 4 * (((d : ℝ) - 3) * ((d : ℝ) - 4)) := by
      calc A * C5 * (((d : ℝ) - 3) * ((d : ℝ) - 4)) = C3 * (A * (((τ : ℝ) - 3) * ((τ : ℝ) - 4))) := by
            rw [mul_assoc, r]; ring
        _ ≤ C3 * ((1 / 4) * (((d : ℝ) - 3) * ((d : ℝ) - 4))) := mul_le_mul_of_nonneg_left e hC3
        _ = C3 / 4 * (((d : ℝ) - 3) * ((d : ℝ) - 4)) := by ring
    exact le_of_mul_le_mul_right this hpos
  have hmC6 : (m : ℝ) * C6 ≤ C3 / 4 := by
    have e := err2 (m := (m : ℝ)) (by positivity) T11 D25 hC5'
    have r := ratio6 (d := d) (τ := τ) (by omega) hτd
    have hpos : (0 : ℝ) < ((d : ℝ) - 3) * ((d : ℝ) - 4) * ((d : ℝ) - 5) := by
      have : (0 : ℝ) < (d : ℝ) - 5 := by linarith
      have : (0 : ℝ) < ((d : ℝ) - 3) * ((d : ℝ) - 4) := by nlinarith
      positivity
    have : (m : ℝ) * C6 * (((d : ℝ) - 3) * ((d : ℝ) - 4) * ((d : ℝ) - 5))
        ≤ C3 / 4 * (((d : ℝ) - 3) * ((d : ℝ) - 4) * ((d : ℝ) - 5)) := by
      calc (m : ℝ) * C6 * (((d : ℝ) - 3) * ((d : ℝ) - 4) * ((d : ℝ) - 5))
          = C3 * ((m : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 4) * ((τ : ℝ) - 5))) := by
            rw [mul_assoc, r]; ring
        _ ≤ C3 * ((1 / 4) * (((d : ℝ) - 3) * ((d : ℝ) - 4) * ((d : ℝ) - 5))) :=
            mul_le_mul_of_nonneg_left e hC3
        _ = C3 / 4 * (((d : ℝ) - 3) * ((d : ℝ) - 4) * ((d : ℝ) - 5)) := by ring
    exact le_of_mul_le_mul_right this hpos
  have hgood : C3 / 2 ≤ ((good P τ k).card : ℝ) := by linarith
  -- C3 ≥ Cd ((τ-2)/d)³
  have hC3ge : Cd * (((τ : ℝ) - 2) / d) ^ 3 ≤ C3 := by
    have r := ratio3 (d := d) (τ := τ) (by omega) hτd
    have f := falling_ge (D := (d : ℝ)) (T := (τ : ℝ)) (by linarith) (by exact_mod_cast hτd)
    have hD : (0 : ℝ) < d := by linarith
    have hpos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      have : (0 : ℝ) < (d : ℝ) - 2 := by linarith
      have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      positivity
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hCd : 0 ≤ Cd := by positivity
    have key : Cd * ((τ : ℝ) - 2) ^ 3 * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2))
        ≤ C3 * (d : ℝ) ^ 3 * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
      calc Cd * ((τ : ℝ) - 2) ^ 3 * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2))
          = Cd * (((τ : ℝ) - 2) ^ 3 * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2))) := by ring
        _ ≤ Cd * ((τ : ℝ) * ((τ : ℝ) - 1) * ((τ : ℝ) - 2) * (d : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left f hCd
        _ = C3 * (d : ℝ) ^ 3 * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
            rw [show Cd * ((τ : ℝ) * ((τ : ℝ) - 1) * ((τ : ℝ) - 2) * (d : ℝ) ^ 3)
              = Cd * ((τ : ℝ) * ((τ : ℝ) - 1) * ((τ : ℝ) - 2)) * (d : ℝ) ^ 3 by ring, ← r]; ring
    exact le_of_mul_le_mul_right key hpos
  calc (1 / 2) * (((τ : ℝ) - 2) / d) ^ 3 * (Cd * c)
      = c * ((Cd * (((τ : ℝ) - 2) / d) ^ 3) / 2) := by ring
    _ ≤ c * (C3 / 2) := mul_le_mul_of_nonneg_left (by linarith) hc
    _ ≤ c * (good P τ k).card := mul_le_mul_of_nonneg_left hgood hc
    _ ≤ muT p thr (yv P (((τ + 5) / 6 : ℕ) : ℤ)) k := hmu

end Part4

section Part5
/-! Part 5: the triple system `{(a,0), (b,1), (a+b mod q, 2)}`. -/
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
variable {q : ℕ} [NeZero q]

/-- Coordinate `i` of the pair `(a, b)`: `a`, `b`, or `a + b` (mod `q`). -/
def coord (i : Fin 3) (u : Fin q × Fin q) : Fin q := ![u.1, u.2, u.1 + u.2] i

/-- Any two coordinates determine the pair. -/
lemma coord_det {i j : Fin 3} (hij : i ≠ j) {u v : Fin q × Fin q}
    (hi : coord i u = coord i v) (hj : coord j u = coord j v) : u = v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  fin_cases i <;> fin_cases j <;> simp [coord] at hi hj hij ⊢
  · exact ⟨hi, hj⟩
  · exact ⟨hi, by rw [hi] at hj; exact add_left_cancel hj⟩
  · exact ⟨hj, hi⟩
  · exact ⟨by rw [hi] at hj; exact add_right_cancel hj, hi⟩
  · exact ⟨hj, by rw [hj] at hi; exact add_left_cancel hi⟩
  · exact ⟨by rw [hj] at hi; exact add_right_cancel hi, hj⟩

/-- The triple of feature `k`, through an injective placement `e` of the `3q` points. -/
def triple (e : Fin 3 × Fin q → δ) (f : κ → Fin q × Fin q) (k : κ) : Finset δ :=
  univ.image fun i : Fin 3 => e (i, coord i (f k))

lemma triple_card {e : Fin 3 × Fin q → δ} (he : Function.Injective e) (f : κ → Fin q × Fin q)
    (k : κ) : (triple e f k).card = 3 := by
  unfold triple
  rw [card_image_of_injective _ (fun i j h => (Prod.ext_iff.mp (he h)).1)]
  simp

lemma mem_triple {e : Fin 3 × Fin q → δ} {f : κ → Fin q × Fin q} {k : κ} {x : δ} :
    x ∈ triple e f k ↔ ∃ i, e (i, coord i (f k)) = x := by
  simp [triple]

lemma triple_inter {e : Fin 3 × Fin q → δ} (he : Function.Injective e) {f : κ → Fin q × Fin q}
    (hf : Function.Injective f) (k l : κ) (hlk : l ≠ k) :
    (triple e f l ∩ triple e f k).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  rw [mem_inter, mem_triple, mem_triple] at hx hy
  obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hx
  obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hy
  have e1 := he (hi.trans hi'.symm); have e2 := he (hj.trans hj'.symm)
  simp only [Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, c1⟩ := e1; obtain ⟨rfl, c2⟩ := e2
  by_cases hij : i = j
  · subst hij; rw [← hi, ← hj]
  · exact absurd (hf (coord_det hij c1 c2)) hlk

lemma meets_triple_le {e : Fin 3 × Fin q → δ} (he : Function.Injective e)
    {f : κ → Fin q × Fin q} (hf : Function.Injective f) (k : κ) :
    meets (triple e f) k ≤ 3 * (q - 1) := by
  classical
  unfold meets
  have hsub : ((univ.erase k).filter fun l => (triple e f l ∩ triple e f k).Nonempty)
      ⊆ univ.biUnion fun i : Fin 3 =>
          (univ.erase k).filter fun l => coord i (f l) = coord i (f k) := by
    intro l hl
    simp only [mem_filter, mem_erase, mem_univ, and_true] at hl
    obtain ⟨hlk, x, hx⟩ := hl
    rw [mem_inter, mem_triple, mem_triple] at hx
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hx
    have e1 := he (hi.trans hi'.symm)
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, c⟩ := e1
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_erase, and_true]
    exact ⟨i, hlk, c⟩
  have hone : ∀ i : Fin 3,
      ((univ.erase k).filter fun l => coord i (f l) = coord i (f k)).card ≤ q - 1 := by
    intro i
    have hne : i + 1 ≠ i := by fin_cases i <;> decide
    have hq : (univ.erase (coord (i + 1) (f k))).card = q - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [← hq]
    refine card_le_card_of_injOn (fun l => coord (i + 1) (f l)) (fun l hl => ?_)
      (fun l hl l' hl' h => ?_)
    · simp only [mem_coe, mem_filter, mem_erase, mem_univ, and_true] at hl ⊢
      exact fun h => hl.1 (hf (coord_det hne.symm hl.2 h))
    · simp only [mem_coe, mem_filter, mem_erase, mem_univ, and_true] at hl hl'
      exact hf (coord_det hne.symm (hl.2.trans hl'.2.symm) h)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i : Fin 3, ((univ.erase k).filter fun l => coord i (f l) = coord i (f k)).card :=
        card_biUnion_le
    _ ≤ ∑ _i : Fin 3, (q - 1) := sum_le_sum fun i _ => hone i
    _ = 3 * (q - 1) := by simp

end Part5

section Part6
/-! Part 6: the most likely number of ones (step 1 of the proof). -/

/-- `P(|x| = t)` for a column with independent Bernoulli(`p`) entries. -/
noncomputable def pmf (d t : ℕ) (p : ℝ) : ℝ := (d.choose t : ℝ) * (p ^ t * (1 - p) ^ (d - t))

lemma pmf_sum (d : ℕ) (p : ℝ) : ∑ t ∈ range (d + 1), pmf d t p = 1 := by
  have h := add_pow p (1 - p) d
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]; refine sum_congr rfl fun t _ => ?_; unfold pmf; ring

lemma pmf_pos {d t : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (ht : t ≤ d) : 0 < pmf d t p := by
  unfold pmf
  have : (0 : ℝ) < d.choose t := by exact_mod_cast Nat.choose_pos ht
  have : (0 : ℝ) < 1 - p := by linarith
  positivity

/-- `pmf (t+1) · (t+1)(1-p) = pmf t · (d-t) p`. -/
lemma pmf_step {d t : ℕ} (p : ℝ) (ht : t + 1 ≤ d) :
    pmf d (t + 1) p * ((t + 1) * (1 - p)) = pmf d t p * ((d - t) * p) := by
  unfold pmf
  have hc := Nat.choose_succ_right_eq d t
  have hc' : ((d.choose (t + 1) : ℝ)) * (t + 1) = (d.choose t : ℝ) * ((d : ℝ) - t) := by
    have : (((d.choose (t + 1) * (t + 1) : ℕ)) : ℝ) = ((d.choose t * (d - t) : ℕ) : ℝ) := by rw [hc]
    push_cast [Nat.cast_sub (by omega : t ≤ d)] at this; exact this
  have hpow : (1 - p) ^ (d - t) = (1 - p) ^ (d - (t + 1)) * (1 - p) := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow]
  calc (d.choose (t + 1) : ℝ) * (p ^ (t + 1) * (1 - p) ^ (d - (t + 1))) * ((t + 1) * (1 - p))
      = ((d.choose (t + 1) : ℝ) * (t + 1)) * (p ^ t * (1 - p) ^ (d - (t + 1)) * (1 - p) * p) := by
        ring
    _ = (d.choose t : ℝ) * (p ^ t * ((1 - p) ^ (d - (t + 1)) * (1 - p))) * ((d - t) * p) := by
        rw [hc']; ring

/-- A most likely value `τ` of the number of ones: `P(|x| = τ) ≥ 1/(d+1)` and
`(d+1)p - 1 ≤ τ ≤ (d+1)p`. -/
theorem mode_exists (d : ℕ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ∃ τ : ℕ, τ ≤ d ∧ 1 / ((d : ℝ) + 1) ≤ pmf d τ p ∧
      ((d : ℝ) + 1) * p - 1 ≤ τ ∧ (τ : ℝ) ≤ ((d : ℝ) + 1) * p := by
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image (range (d + 1)) (fun t => pmf d t p)
    ⟨0, mem_range.mpr (Nat.succ_pos d)⟩
  have hτd : τ ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hτ)
  refine ⟨τ, hτd, ?_, ?_, ?_⟩
  · have hs : (1 : ℝ) ≤ ((d : ℝ) + 1) * pmf d τ p := by
      calc (1 : ℝ) = ∑ t ∈ range (d + 1), pmf d t p := (pmf_sum d p).symm
        _ ≤ ∑ _t ∈ range (d + 1), pmf d τ p := sum_le_sum hmax
        _ = ((d : ℝ) + 1) * pmf d τ p := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [div_le_iff₀ (by positivity)]; linarith
  · rcases Nat.lt_or_ge τ d with hlt | hge
    · have hle := hmax (τ + 1) (mem_range.mpr (by omega))
      have hstep := pmf_step (d := d) (t := τ) p (by omega)
      have hpos := pmf_pos h0 h1 hτd
      have h1p : 0 ≤ ((τ : ℝ) + 1) * (1 - p) := by
        have : (0 : ℝ) ≤ 1 - p := by linarith
        positivity
      have : pmf d τ p * (((d : ℝ) - τ) * p) ≤ pmf d τ p * (((τ : ℝ) + 1) * (1 - p)) := by
        rw [← hstep]; exact mul_le_mul_of_nonneg_right hle h1p
      have := le_of_mul_le_mul_left this hpos
      nlinarith
    · have : (d : ℝ) ≤ τ := by exact_mod_cast hge
      nlinarith
  · rcases Nat.eq_zero_or_pos τ with h | h
    · rw [h]; push_cast; positivity
    · obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
      have hle := hmax t (mem_range.mpr (by omega))
      have hstep := pmf_step (d := d) (t := t) p hτd
      have hpos := pmf_pos h0 h1 (by omega : t ≤ d)
      have h1p : 0 ≤ ((t : ℝ) + 1) * (1 - p) := by
        have : (0 : ℝ) ≤ 1 - p := by linarith
        positivity
      have : pmf d t p * (((t : ℝ) + 1) * (1 - p)) ≤ pmf d t p * (((d : ℝ) - t) * p) := by
        rw [← hstep]; exact mul_le_mul_of_nonneg_right hle h1p
      have := le_of_mul_le_mul_left this hpos
      push_cast; nlinarith

end Part6

section Part7
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- **Theorem B.** Let `d = |δ|` positions, `m = |κ|` features, `L = p d`, `q = ⌊d/3⌋`.
Assume `L ≥ 13`, `q² ≥ m`, `d ≥ 30`, `d ≥ 8(L+1)²` and `d³ ≥ 8m(L+1)³`. Then there are a
`τ ≥ 12` (a most likely number of ones) and outputs `y` with
`muT k ≥ (1/(2(d+1))) ((τ-2)/d)³` for every feature `k`, under the threshold rule. -/
theorem thresholdB {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hd : 30 ≤ Fintype.card δ) (hq : Fintype.card κ ≤ (Fintype.card δ / 3) ^ 2)
    (hL : 13 ≤ p * Fintype.card δ)
    (hC4 : 8 * (p * Fintype.card δ + 1) ^ 2 ≤ (Fintype.card δ : ℝ))
    (hC5 : 8 * (Fintype.card κ : ℝ) * (p * Fintype.card δ + 1) ^ 3 ≤ (Fintype.card δ : ℝ) ^ 3) :
    ∃ τ : ℕ, 12 ≤ τ ∧ (τ : ℝ) ≤ p * Fintype.card δ + 1 ∧ ∃ y : κ → δ → ℤ, ∀ k,
      1 / (2 * ((Fintype.card δ : ℝ) + 1)) * (((τ : ℝ) - 2) / Fintype.card δ) ^ 3
        ≤ muT p thr y k := by
  set d := Fintype.card δ with hdd
  set m := Fintype.card κ with hmm
  have D30 : (30 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by
    by_contra h; push_neg at h; nlinarith
  have hp1 : p < 1 := by
    by_contra h; push_neg at h
    have : p = 1 := le_antisymm h1 h
    rw [this] at hC4; nlinarith
  obtain ⟨τ, hτd, hpm, hlo, hhi⟩ := mode_exists d hp0 hp1
  have hτ12r : (12 : ℝ) ≤ τ := by nlinarith
  have hτ12 : 12 ≤ τ := by exact_mod_cast hτ12r
  have hτL : (τ : ℝ) ≤ p * d + 1 := by nlinarith
  have hτ0 : (0 : ℝ) ≤ τ := by positivity
  have hC4n : 8 * τ ^ 2 ≤ d := by
    have : 8 * (τ : ℝ) ^ 2 ≤ d := by nlinarith [pow_le_pow_left₀ hτ0 hτL 2]
    exact_mod_cast this
  have hC5n : 8 * m * τ ^ 3 ≤ d ^ 3 := by
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have h3 := pow_le_pow_left₀ hτ0 hτL 3
    have : 8 * (m : ℝ) * (τ : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h3 hm0]
    exact_mod_cast this
  -- the triple system
  set q := d / 3 with hqq
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e⟩ : Nonempty (Fin 3 × Fin q ↪ δ) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨f⟩ : Nonempty (κ ↪ Fin q × Fin q) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin]; rw [← hmm]; nlinarith)
  set P := triple e f
  have hP : ∀ l, (P l).card = 3 := triple_card e.injective f
  have hint : ∀ k l, l ≠ k → (P l ∩ P k).card ≤ 1 :=
    fun k l hlk => triple_inter e.injective f.injective k l hlk
  have hmeet : ∀ k, meets P k ≤ d := fun k =>
    (meets_triple_le e.injective f.injective k).trans (by omega)
  refine ⟨τ, hτ12, hτL, yv P (((τ + 5) / 6 : ℕ) : ℤ), fun k => ?_⟩
  have hB := tripleB_abstract P hP hint hmeet (by omega) (by omega) hC4n hC5n h0 h1 k
  have hpmf : pmf d τ p = (d.choose τ : ℝ) * (p ^ τ * (1 - p) ^ (d - τ)) := rfl
  rw [← hpmf] at hB
  have hX : 0 ≤ (1 / 2 : ℝ) * (((τ : ℝ) - 2) / d) ^ 3 := by
    have : (0 : ℝ) ≤ (τ : ℝ) - 2 := by linarith
    positivity
  calc 1 / (2 * ((d : ℝ) + 1)) * (((τ : ℝ) - 2) / d) ^ 3
      = (1 / 2) * (((τ : ℝ) - 2) / d) ^ 3 * (1 / ((d : ℝ) + 1)) := by field_simp
    _ ≤ (1 / 2) * (((τ : ℝ) - 2) / d) ^ 3 * pmf d τ p := mul_le_mul_of_nonneg_left hpm hX
    _ ≤ muT p thr (yv P (((τ + 5) / 6 : ℕ) : ℤ)) k := hB

end Part7
end SuperGap
