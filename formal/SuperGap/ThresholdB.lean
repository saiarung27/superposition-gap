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
end SuperGap
