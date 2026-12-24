import SuperGap.Gates
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Family
/-- Averaging: if every pair of distinct keys collides for at most `|H|/n` of the hash functions,
some function has at most `|K|(|K|-1)/n` colliding ordered pairs. -/
lemma exists_few {H X : Type*} [Fintype H] [Nonempty H] [DecidableEq X] (K : Finset X) (n : ℕ)
    (col : H → X → X → Prop) [∀ h x y, Decidable (col h x y)]
    (hcol : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → n * (univ.filter fun h => col h x y).card ≤ Fintype.card H) :
    ∃ h, n * (K.offDiag.filter fun z => col h z.1 z.2).card ≤ K.card * (K.card - 1) := by
  by_contra hn; push Not at hn
  have h1 : ∑ h : H, n * (K.offDiag.filter fun z => col h z.1 z.2).card
      = ∑ z ∈ K.offDiag, n * (univ.filter fun h => col h z.1 z.2).card := by
    simp only [card_filter, mul_sum]; rw [sum_comm]
  have h2 : ∑ z ∈ K.offDiag, n * (univ.filter fun h => col h z.1 z.2).card
      ≤ K.offDiag.card * Fintype.card H := by
    rw [← smul_eq_mul]; refine sum_le_card_nsmul _ _ _ fun z hz => ?_
    rw [mem_offDiag] at hz; exact hcol _ hz.1 _ hz.2.1 hz.2.2
  have h3 : Fintype.card H * (K.card * (K.card - 1)) < ∑ h : H, n * (K.offDiag.filter fun z => col h z.1 z.2).card := by
    rw [← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_lt_sum_of_nonempty univ_nonempty fun h _ => hn h
  rw [h1] at h3
  have h4 : K.offDiag.card = K.card * (K.card - 1) := by rw [offDiag_card, Nat.mul_sub, mul_one]
  rw [h4, mul_comm] at h2
  omega
end Family

section Net
variable {ι ω : Type*} [Fintype ι] [DecidableEq ι]
/-- Last layers of the dictionary: compare the key that was read with the input and mask the value. -/
def dist (κ x : ι → ℤ) : ℤ := ∑ j, (relu (κ j - x j) + relu (x j - κ j))

/-- Lemma 6, final step. The cell read holds `(κ, y, f)`; empty cells hold zeros. -/
theorem dict_output (κ x : ι → Bool) (y f : Bool) (hy : f = false → y = false) :
    relu (bi y + (bi f - dist (fun j => bi (κ j)) (fun j => bi (x j))) - 1)
        = bi (y && decide (κ = x)) ∧
    relu (bi f - dist (fun j => bi (κ j)) (fun j => bi (x j))) = bi (f && decide (κ = x)) := by
  have h : dist (fun j => bi (κ j)) (fun j => bi (x j)) = ((univ.filter fun j => κ j ≠ x j).card : ℤ) := by
    rw [dist, card_filter]; push_cast
    refine sum_congr rfl fun j _ => ?_
    cases κ j <;> cases x j <;> simp [relu]
  rw [h]
  by_cases hk : κ = x
  · subst hk; cases f <;> cases y <;> simp_all [relu]
  · have : 0 < (univ.filter fun j => κ j ≠ x j).card := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hk; exact card_pos.mpr ⟨j, by simp [hj]⟩
    simp only [hk, decide_false, Bool.and_false, bi_false]
    unfold relu; rcases bi_cases y with h1 | h1 <;> rcases bi_cases f with h2 | h2 <;> rw [h1, h2] <;> constructor <;> omega

/-- Product of three bits. -/
theorem and3 (a b c : Bool) : relu (bi a + bi b + bi c - 2) = bi (a && b && c) := by
  cases a <;> cases b <;> cases c <;> simp [relu]

/-- Offset plus masked hash: no carries when the offset vanishes where the mask is one. -/
theorem no_carry (o μ h : Bool) (hm : μ = true → o = false) : bi o + bi (μ && h) = bi (o ^^ (μ && h)) := by
  cases o <;> cases μ <;> cases h <;> simp_all
end Net

/-- The two-level scheme as a function: a key is looked up in cell `off (h₁ x) + h₂ (h₁ x) x`.
If no two keys share a cell, a lookup followed by the comparison returns the value of `x` for keys
and nothing for all other `x`. -/
theorem lookup_correct {X Cl V : Type*} [DecidableEq X] [DecidableEq Cl] (K : Finset X) (val : X → V)
    (addr : X → Cl) (hinj : Set.InjOn addr K) :
    ∃ mem : Cl → Option (X × V),
      ∀ x, (∀ v, (mem (addr x) = some (x, v)) ↔ (x ∈ K ∧ v = val x)) := by
  classical
  refine ⟨fun c => if h : ∃ x ∈ K, addr x = c then some (h.choose, val h.choose) else none, fun x v => ?_⟩
  by_cases h : ∃ x' ∈ K, addr x' = addr x
  · have hs := h.choose_spec
    simp only [dif_pos h, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ hs.1, by rw [← h2, h1]⟩
    · rintro ⟨h1, rfl⟩
      have := hinj hs.1 h1 hs.2
      exact ⟨this, by rw [this]⟩
  · simp only [dif_neg h, reduceCtorEq, false_iff, not_and]
    exact fun hx _ => h ⟨x, hx, rfl⟩
end SuperGap
