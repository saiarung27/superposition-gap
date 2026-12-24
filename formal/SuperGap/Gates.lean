import SuperGap.Count
open Finset
namespace SuperGap
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-- A bit as an integer. -/
def bi (b : Bool) : ℤ := if b then 1 else 0
@[simp] lemma bi_true : bi true = 1 := rfl
@[simp] lemma bi_false : bi false = 0 := rfl
lemma bi_cases (b : Bool) : bi b = 0 ∨ bi b = 1 := by cases b <;> simp

/-- Equation (1): the matching neuron. -/
theorem matching {ι : Type*} [Fintype ι] [DecidableEq ι] (x u : ι → Bool) (v : Bool) :
    relu (∑ j, (if u j then bi (x j) else -bi (x j)) - ∑ j, bi (u j) + bi v)
      = if v = true ∧ x = u then 1 else 0 := by
  have h : ∑ j, (if u j then bi (x j) else -bi (x j)) - ∑ j, bi (u j)
      = -((univ.filter fun j => x j ≠ u j).card : ℤ) := by
    rw [← sum_sub_distrib, card_filter]; push_cast; rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases x j <;> cases u j <;> simp
  rw [h]
  by_cases hx : x = u
  · subst hx; cases v <;> simp [relu]
  · have : 0 < (univ.filter fun j => x j ≠ u j).card := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      exact card_pos.mpr ⟨j, by simp [hj]⟩
    rw [if_neg (by tauto), relu]
    rcases bi_cases v with h | h <;> rw [h] <;> omega

/-- Equation (2): parity of a count `z ≤ k`. -/
theorem parity (k z : ℕ) (hz : z ≤ k) :
    (z : ℤ) + 2 * ∑ t ∈ Ico 1 k, (-1) ^ t * relu ((z : ℤ) - t) = (z % 2 : ℕ) := by
  induction z with
  | zero =>
    have : ∑ t ∈ Ico 1 k, (-1 : ℤ) ^ t * relu (((0 : ℕ) : ℤ) - t) = 0 :=
      sum_eq_zero fun t _ => by simp [relu]
    rw [this]; simp
  | succ z ih =>
    have ih := ih (by omega)
    have alt : ∀ z : ℕ, 1 + 2 * ∑ t ∈ Ico 1 (z + 1), (-1 : ℤ) ^ t = (-1) ^ z := by
      intro z
      induction z with
      | zero => simp
      | succ z ih => rw [sum_Ico_succ_top (by omega), mul_add, ← add_assoc, ih, pow_succ]; ring
    have d : ∑ t ∈ Ico 1 k, (-1 : ℤ) ^ t * relu (((z + 1 : ℕ) : ℤ) - t)
        = ∑ t ∈ Ico 1 k, (-1 : ℤ) ^ t * relu ((z : ℤ) - t) + ∑ t ∈ Ico 1 (z + 1), (-1 : ℤ) ^ t := by
      have e : Ico 1 (z + 1) = (Ico 1 k).filter (fun t => t ≤ z) := by
        ext t; simp only [mem_Ico, mem_filter]; omega
      rw [e, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : t ≤ z
      · rw [if_pos h]
        have : relu (((z + 1 : ℕ) : ℤ) - t) = relu ((z : ℤ) - t) + 1 := by unfold relu; push_cast; omega
        rw [this]; ring
      · rw [if_neg h]
        have : relu (((z + 1 : ℕ) : ℤ) - t) = relu ((z : ℤ) - t) := by unfold relu; push_cast; omega
        rw [this]; ring
    have a := alt z
    rw [d]
    have m : (((z + 1) % 2 : ℕ) : ℤ) = (z % 2 : ℕ) + (-1) ^ z := by
      rcases Nat.even_or_odd z with h | h
      · rw [h.neg_one_pow]; have := Nat.even_iff.mp h; omega
      · rw [h.neg_one_pow]; have := Nat.odd_iff.mp h; omega
    rw [m, ← a]; push_cast at ih ⊢; linarith

/-- Lemma 5: the rectangular lookup table, for one output bit. -/
theorem table {U G : Type*} [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]
    (T : U → G → Bool) (x : U) (y : G) (v : Bool) :
    ∑ g, relu (∑ u, bi (T u g) * (if v = true ∧ x = u then 1 else 0)
      + (if v = true ∧ y = g then 1 else 0) - 1) = bi (v && T x y) := by
  cases v
  · simp [relu]
  · simp only [true_and, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, Bool.true_and]
    rw [sum_eq_single y]
    · rcases bi_cases (T x y) with h | h <;> simp [h, relu]
    · intro g _ hg
      rw [if_neg (Ne.symm hg)]
      rcases bi_cases (T x g) with h | h <;> simp [h, relu]
    · simp

section Separation
variable {L : ℕ}
/-- Lemma 7: the formulas of the separation stage, from the three kinds of entries of `c(S)`. -/
def nu2 (ν : ℤ) : ℤ := relu (ν - 1)
def del (s : Fin L → ℤ) (ν : ℤ) (l : Fin L) : ℤ := relu (s l - 2 * relu (s l - 1) + nu2 ν - 1)
def fst (s : Fin L → ℤ) (ν : ℤ) (l : Fin L) : ℤ := relu (del s ν l - ∑ l' ∈ univ.filter (· < l), del s ν l')
def regA (s : Fin L → ℤ) (Q : Fin L → Fin L → ℤ) (ν : ℤ) (l : Fin L) : ℤ :=
  ∑ k ∈ univ.filter (· ≠ l), relu (2 * fst s ν k + Q k l - 2) + relu (s l - 2 * nu2 ν)
def regB (s : Fin L → ℤ) (Q : Fin L → Fin L → ℤ) (ν : ℤ) (l : Fin L) : ℤ := s l - regA s Q ν l

/-- `(1 - i_k) i_l` -/
def prd (i : Fin L → Bool) (k l : Fin L) : ℤ := (1 - bi (i k)) * bi (i l)

/-- Two features `i < j` (in the order of their digits, most significant first). -/
theorem separation_two (i j : Fin L → Bool) (l₀ : Fin L) (h0 : i l₀ = false) (h1 : j l₀ = true)
    (hlt : ∀ l < l₀, i l = j l) (l : Fin L) :
    regA (fun l => bi (i l) + bi (j l)) (fun k l => prd i k l + prd j k l) 2 l = bi (i l) ∧
    regB (fun l => bi (i l) + bi (j l)) (fun k l => prd i k l + prd j k l) 2 l = bi (j l) := by
  set s : Fin L → ℤ := fun l => bi (i l) + bi (j l) with hs
  have hd : ∀ l, del s 2 l = if i l = j l then 0 else 1 := by
    intro l; simp only [del, nu2, hs]; cases i l <;> cases j l <;> simp [relu]
  have hf : ∀ l, fst s 2 l = if l = l₀ then 1 else 0 := by
    intro l
    have nn : ∀ l', 0 ≤ del s 2 l' := fun l' => by rw [hd]; split_ifs <;> simp
    rcases lt_trichotomy l l₀ with h | h | h
    · have hz : del s 2 l = 0 := by rw [hd, if_pos (hlt l h)]
      have : 0 ≤ ∑ l' ∈ univ.filter (· < l), del s 2 l' := sum_nonneg fun l' _ => nn l'
      rw [if_neg h.ne, fst, hz, relu]; omega
    · subst h
      have : ∑ l' ∈ univ.filter (· < l), del s 2 l' = 0 :=
        sum_eq_zero fun l' hl' => by rw [hd, if_pos (hlt l' (mem_filter.mp hl').2)]
      rw [if_pos rfl, fst, this, hd, h0, h1]; simp [relu]
    · have : 1 ≤ ∑ l' ∈ univ.filter (· < l), del s 2 l' := by
        have e : del s 2 l₀ = 1 := by rw [hd, h0, h1]; simp
        rw [← e]
        exact single_le_sum (f := del s 2) (fun l' _ => nn l') (mem_filter.mpr ⟨mem_univ _, h⟩)
      have : del s 2 l ≤ 1 := by rw [hd]; split_ifs <;> simp
      rw [if_neg h.ne', fst, relu]; omega
  have hA : regA s (fun k l => prd i k l + prd j k l) 2 l = bi (i l) := by
    have z : relu (s l - 2 * nu2 2) = 0 := by
      simp only [hs, nu2]; cases i l <;> cases j l <;> simp [relu]
    rw [regA, z, add_zero]
    have t : ∀ k, relu (2 * fst s 2 k + (prd i k l + prd j k l) - 2) = if k = l₀ then bi (i l) else 0 := by
      intro k; rw [hf]
      by_cases hk : k = l₀
      · subst hk; simp only [if_true, prd, h0, h1]; cases i l <;> simp [relu]
      · simp only [if_neg hk, prd]
        cases i k <;> cases j k <;> cases i l <;> cases j l <;> simp [relu]
    simp only [t]
    by_cases hl : l = l₀
    · subst hl; rw [h0]; simp
    · rw [sum_ite_eq', if_pos (by simp [Ne.symm hl])]
  refine ⟨hA, ?_⟩
  rw [regB, hA]; simp [hs]

/-- At most one feature: the first register holds it (or zeros), the second is zero. -/
theorem separation_le_one (s : Fin L → ℤ) (Q : Fin L → Fin L → ℤ) (ν : ℤ) (hν : ν = 0 ∨ ν = 1)
    (hs : ∀ l, s l = 0 ∨ s l = 1) (hQ : ∀ k l, Q k l ≤ 2) (l : Fin L) :
    regA s Q ν l = s l ∧ regB s Q ν l = 0 := by
  have n0 : nu2 ν = 0 := by rcases hν with h | h <;> simp [nu2, h, relu]
  have hd : ∀ l, del s ν l = 0 := by
    intro l; rw [del, n0]; rcases hs l with h | h <;> simp [h, relu]
  have hf : ∀ l, fst s ν l = 0 := by intro l; simp [fst, hd, relu]
  have hA : regA s Q ν l = s l := by
    rw [regA, n0, sum_eq_zero fun k _ => by have := hQ k l; rw [hf, relu]; omega]
    rcases hs l with h | h <;> simp [h, relu]
  exact ⟨hA, by rw [regB, hA, sub_self]⟩

/-- Lemma 8, products: `ReLU(i_l - i_k) = (1 - i_k) i_l`. -/
theorem write_products (i : Fin L → Bool) (k l : Fin L) : relu (bi (i l) - bi (i k)) = prd i k l := by
  rw [prd]; cases i k <;> cases i l <;> simp [relu]
end Separation
end SuperGap
