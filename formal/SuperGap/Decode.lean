import SuperGap.Gates
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- One-hot vector of an optional position. -/
def oh {q : ℕ} (o : Option (Fin q)) (p : Fin q) : ℤ := if o = some p then 1 else 0

section Vec
variable {q : ℕ}
def uu (x : Fin q → ℤ) (p : Fin q) : ℤ := relu (x p - 1)
def ff (x : Fin q → ℤ) (p : Fin q) : ℤ := relu (x p - uu x p - ∑ p' ∈ univ.filter (· < p), x p')
def ss (x : Fin q → ℤ) (p : Fin q) : ℤ := x p - ff x p
def so (x : Fin q → ℤ) (p : Fin q) : ℤ := relu (ss x p - ff x p)

lemma sum_lt_ind (a p : Fin q) : ∑ p' ∈ univ.filter (· < p), (if a = p' then (1 : ℤ) else 0) = if a < p then 1 else 0 := by
  rw [sum_ite_eq]; simp

lemma vec_zero (p : Fin q) : ff (fun _ => 0) p = 0 ∧ ss (fun _ => 0) p = 0 ∧ so (fun _ => 0) p = 0 := by
  simp [ff, ss, so, uu, relu]

lemma vec_one (a p : Fin q) :
    ff (fun p => if a = p then 1 else 0) p = oh (some a) p ∧ ss (fun p => if a = p then 1 else 0) p = 0
      ∧ so (fun p => if a = p then 1 else 0) p = 0 := by
  have h : ff (fun p => if a = p then 1 else 0) p = oh (some a) p := by
    rw [ff, uu, sum_lt_ind, oh]; simp only [Option.some.injEq]
    by_cases h : a = p
    · subst h; simp [relu]
    · simp only [if_neg h]; split_ifs <;> simp [relu]
  have h2 : ss (fun p => if a = p then 1 else 0) p = 0 := by rw [ss, h]; simp [oh]
  refine ⟨h, h2, ?_⟩
  rw [so, h2, h, oh]; split_ifs <;> simp [relu]

lemma vec_two (a b p : Fin q) :
    ff (fun p => (if a = p then 1 else 0) + if b = p then 1 else 0) p = oh (some (min a b)) p ∧
    ss (fun p => (if a = p then 1 else 0) + if b = p then 1 else 0) p = oh (some (max a b)) p ∧
    so (fun p => (if a = p then 1 else 0) + if b = p then 1 else 0) p
      = oh (if a = b then none else some (max a b)) p := by
  wlog hab : a ≤ b generalizing a b with H
  · have := H b a (le_of_not_ge hab)
    simp only [add_comm (if b = _ then (1 : ℤ) else 0), min_comm b a, max_comm b a, eq_comm (a := b) (b := a)] at this
    exact this
  rw [min_eq_left hab, max_eq_right hab]
  have h : ff (fun p => (if a = p then 1 else 0) + if b = p then 1 else 0) p = oh (some a) p := by
    rw [ff, uu, sum_add_distrib, sum_lt_ind, sum_lt_ind, oh]; simp only [Option.some.injEq]
    by_cases h1 : a = p
    · subst h1
      have : ¬ b < a := not_lt.mpr hab
      by_cases h2 : b = a <;> simp [h2, relu, this]
    · by_cases h2 : b = p
      · subst h2
        have : a < b := lt_of_le_of_ne hab h1
        simp [h1, relu, this]
      · simp only [if_neg h1, if_neg h2]; split_ifs <;> simp [relu]
  have h2 : ss (fun p => (if a = p then 1 else 0) + if b = p then 1 else 0) p = oh (some b) p := by
    rw [ss, h]; simp [oh]
  refine ⟨h, h2, ?_⟩
  rw [so, h2, h]; simp only [oh]
  by_cases h3 : a = b
  · subst h3; simp [relu]
  · by_cases h4 : a = p
    · subst h4; simp [h3, Ne.symm h3, relu]
    · by_cases h5 : b = p <;> simp [h3, h4, h5, relu]
end Vec

variable {κ β δ ζ : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
variable {q G τ : ℕ}

/-- The input `c(S)` of a block code with positions `P`. -/
def inp (P : κ → β → Fin q) (S : Finset κ) (b : β) (p : Fin q) : ℤ := ∑ i ∈ S, if P i b = p then 1 else 0

/-- Step 1: the first and the other position of every block. -/
lemma step_one (P : κ → β → Fin q) (S : Finset κ) (hS : S.card ≤ 2) :
    ∃ F E O : β → Option (Fin q),
      (∀ b, ff (inp P S b) = oh (F b)) ∧ (∀ b, ss (inp P S b) = oh (E b)) ∧ (∀ b, so (inp P S b) = oh (O b)) ∧
      (∀ b p, (F b = some p ∨ O b = some p) ↔ ∃ i ∈ S, P i b = p) ∧
      (∀ b p, ¬ (F b = some p ∧ O b = some p)) ∧
      (∀ b p, O b = some p → E b = some p) ∧ (∀ b p, E b = some p → ∃ i ∈ S, P i b = p) ∧
      (∀ b b', (F b).isSome = (F b').isSome) ∧ (∀ b b', (E b).isSome = (E b').isSome) := by
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with h | h | h
  · rw [card_eq_zero] at h; subst h
    have e : ∀ b, inp P ∅ b = fun _ => 0 := fun b => by funext p; simp [inp]
    refine ⟨fun _ => none, fun _ => none, fun _ => none, ?_, ?_, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩ <;>
      intro b <;> funext p <;> rw [e] <;> simp [vec_zero, oh]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have e : ∀ b, inp P {i} b = fun p => if P i b = p then 1 else 0 := fun b => by funext p; rw [inp, sum_singleton]
    refine ⟨fun b => some (P i b), fun _ => none, fun _ => none, ?_, ?_, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩ <;>
      intro b <;> funext p <;> rw [e]
    · exact (vec_one _ _).1
    · rw [(vec_one _ _).2.1]; simp [oh]
    · rw [(vec_one _ _).2.2]; simp [oh]
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
    have e : ∀ b, inp P {i, j} b = fun p => (if P i b = p then 1 else 0) + if P j b = p then 1 else 0 :=
      fun b => by funext p; rw [inp, sum_pair hij]
    refine ⟨fun b => some (min (P i b) (P j b)), fun b => some (max (P i b) (P j b)),
      fun b => if P i b = P j b then none else some (max (P i b) (P j b)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · intro b; funext p; rw [e]; exact (vec_two _ _ _).1
    · intro b; funext p; rw [e]; exact (vec_two _ _ _).2.1
    · intro b; funext p; rw [e]; exact (vec_two _ _ _).2.2
    · intro b p
      simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, Option.some.injEq]
      by_cases h1 : P i b = P j b
      · simp [h1]
      · rcases le_total (P i b) (P j b) with h2 | h2 <;> simp [h1, h2]
        tauto
    · intro b p
      by_cases h1 : P i b = P j b
      · simp [h1]
      · rcases le_total (P i b) (P j b) with h2 | h2 <;> simp only [if_neg h1, min_eq_left h2, max_eq_right h2,
          min_eq_right h2, max_eq_left h2, Option.some.injEq]
        · rintro ⟨rfl, h⟩; exact h1 h.symm
        · rintro ⟨rfl, h⟩; exact h1 h
    · intro b p
      by_cases h1 : P i b = P j b <;> simp [h1]
    · intro b p
      simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, Option.some.injEq]
      rcases le_total (P i b) (P j b) with h2 | h2 <;> simp [h2] <;> tauto

/-- Step 2: reading the cell selected by two one-hot vectors, for one payload bit. -/
def readBit (T : Fin q → Fin G → ℤ) (cls : Fin q → Fin G) (A B : Fin q → ℤ) : ℤ :=
  ∑ g, relu (∑ p, T p g * A p + ∑ p ∈ univ.filter (fun p => cls p = g), B p - 1)

lemma read_spec (T : Fin q → Fin G → ℤ) (hT : ∀ p g, T p g = 0 ∨ T p g = 1) (cls : Fin q → Fin G)
    (a b : Option (Fin q)) :
    readBit T cls (oh a) (oh b) = match a, b with
      | some a, some b => T a (cls b)
      | _, _ => 0 := by
  have hA : ∀ g, ∑ p, T p g * oh a p = match a with | some a => T a g | none => 0 := by
    intro g; cases a <;> simp [oh]
  have hB : ∀ g, ∑ p ∈ univ.filter (fun p => cls p = g), oh b p
      = match b with | some b => (if cls b = g then 1 else 0) | none => 0 := by
    intro g; cases b <;> simp [oh]
  unfold readBit
  simp only [hA, hB]
  cases a with
  | none => cases b with
    | none => simp [relu]
    | some b => exact sum_eq_zero fun g _ => by dsimp only; split_ifs <;> simp [relu]
  | some a => cases b with
    | none => exact sum_eq_zero fun g _ => by rcases hT a g with h | h <;> simp [h, relu]
    | some b =>
      dsimp only
      rw [sum_eq_single (cls b)]
      · rcases hT a (cls b) with h | h <;> simp [h, relu]
      · intro g _ hg; rw [if_neg (Ne.symm hg)]; rcases hT a g with h | h <;> simp [h, relu]
      · simp

/-- Step 3: comparing a stored word with the digits of a position, with valid bit `v = Σ_p o_p`. -/
def cmp (dig : Fin q → δ → Bool) (v : ℤ) (k : δ → ℤ) (o : Fin q → ℤ) : ℤ :=
  relu (v - ∑ j, (relu (k j - ∑ p, bi (dig p j) * o p) + relu (∑ p, bi (dig p j) * o p - k j)))

lemma cmp_spec (dig : Fin q → δ → Bool) (o : Option (Fin q)) (k : δ → Bool) :
    cmp dig (if o.isSome then 1 else 0) (fun j => bi (k j)) (oh o)
      = if ∃ p, o = some p ∧ k = dig p then 1 else 0 := by
  cases o with
  | none =>
    simp only [cmp, oh, Option.isSome_none, reduceCtorEq, false_and, exists_false, if_false, mul_zero, sum_const_zero]
    have : 0 ≤ ∑ j, (relu (bi (k j) - 0) + relu (0 - bi (k j))) :=
      sum_nonneg fun j _ => by unfold relu; omega
    rw [relu]; omega
  | some p =>
    have e : ∀ j, ∑ p', bi (dig p' j) * oh (some p) p' = bi (dig p j) := by intro j; simp [oh]
    simp only [cmp, e, Option.isSome_some, if_true, Option.some.injEq, exists_eq_left']
    have h : ∑ j, (relu (bi (k j) - bi (dig p j)) + relu (bi (dig p j) - bi (k j)))
        = ((univ.filter fun j => k j ≠ dig p j).card : ℤ) := by
      rw [card_filter]; push_cast
      refine sum_congr rfl fun j _ => ?_
      cases k j <;> cases dig p j <;> simp [relu]
    rw [h]
    by_cases hk : k = dig p
    · simp [hk, relu]
    · have : 0 < (univ.filter fun j => k j ≠ dig p j).card := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
        exact card_pos.mpr ⟨j, by simp [hj]⟩
      rw [if_neg hk, relu]; omega

/-- Data of the construction: `τ` tables, table `t` addressed by blocks `b₁ t`, `b₂ t`. -/
structure Setup (κ β δ ζ : Type*) (q G τ : ℕ) where
  P : κ → β → Fin q
  b₁ : Fin τ → β
  b₂ : Fin τ → β
  ne : ∀ t, b₁ t ≠ b₂ t
  b₀ : β
  cls : Fin q → Fin G
  dig : Fin q → δ → Bool
  dig_inj : Function.Injective dig
  θ : κ → Fin τ
  Λ : κ → ζ → Bool
  /-- (P1) -/
  p1 : ∀ i j k, k ≠ i → k ≠ j → ∃ b, P k b ≠ P i b ∧ P k b ≠ P j b
  /-- (P2) -/
  p2 : ∀ k k', θ k = θ k' → P k (b₁ (θ k)) = P k' (b₁ (θ k)) →
    cls (P k (b₂ (θ k))) = cls (P k' (b₂ (θ k))) → k = k'

namespace Setup
variable (C : Setup κ β δ ζ q G τ)

/-- Payload of a feature: flag, digits of all positions, and the word `Λ`. -/
def pay (k : κ) : Option ((β × δ) ⊕ ζ) → Bool
  | none => true
  | some (.inl (b, j)) => C.dig (C.P k b) j
  | some (.inr z) => C.Λ k z

/-- Table `t`: the payload of `k` in its cell if `θ k = t`, zeros elsewhere. -/
def T (t : Fin τ) (e : Option ((β × δ) ⊕ ζ)) (p : Fin q) (g : Fin G) : ℤ :=
  ∑ k, if C.θ k = t ∧ C.P k (C.b₁ t) = p ∧ C.cls (C.P k (C.b₂ t)) = g then bi (C.pay k e) else 0

lemma T_at (k : κ) (e) : C.T (C.θ k) e (C.P k (C.b₁ (C.θ k))) (C.cls (C.P k (C.b₂ (C.θ k)))) = bi (C.pay k e) := by
  rw [T, sum_eq_single k]
  · simp
  · intro k' _ hk'
    rw [if_neg]; rintro ⟨h1, h2, h3⟩
    exact hk' (C.p2 k k' h1.symm h2.symm h3.symm).symm
  · simp

lemma T_empty (t : Fin τ) (p g) (h : ¬ ∃ k, C.θ k = t ∧ C.P k (C.b₁ t) = p ∧ C.cls (C.P k (C.b₂ t)) = g) (e) :
    C.T t e p g = 0 := sum_eq_zero fun k _ => if_neg fun hk => h ⟨k, hk⟩

lemma T_bit (t e p g) : C.T t e p g = 0 ∨ C.T t e p g = 1 := by
  by_cases h : ∃ k, C.θ k = t ∧ C.P k (C.b₁ t) = p ∧ C.cls (C.P k (C.b₂ t)) = g
  · obtain ⟨k, rfl, rfl, rfl⟩ := h; rw [T_at]; exact bi_cases _
  · left; exact C.T_empty t p g h e

/-- The selected vector: `true` is `f`, `false` is `s°`. -/
def sel (a : Bool) (x : Fin q → ℤ) : Fin q → ℤ := if a then ff x else so x

/-- Payload read for index `γ = (t, α, β)`. -/
def rd (S : Finset κ) (γ : Fin τ × Bool × Bool) (e : Option ((β × δ) ⊕ ζ)) : ℤ :=
  readBit (C.T γ.1 e) C.cls (sel γ.2.1 (inp C.P S (C.b₁ γ.1))) (sel γ.2.2 (inp C.P S (C.b₂ γ.1)))

def muF (S : Finset κ) (γ : Fin τ × Bool × Bool) (b : β) : ℤ :=
  cmp C.dig (∑ p, ff (inp C.P S C.b₀) p) (fun j => C.rd S γ (some (.inl (b, j)))) (ff (inp C.P S b))
def muS (S : Finset κ) (γ : Fin τ × Bool × Bool) (b : β) : ℤ :=
  cmp C.dig (∑ p, ss (inp C.P S C.b₀) p) (fun j => C.rd S γ (some (.inl (b, j)))) (ss (inp C.P S b))

def hh (S : Finset κ) (γ : Fin τ × Bool × Bool) (b : β) : ℤ :=
  if b = C.b₁ γ.1 then (if γ.2.1 then C.muF S γ b else C.muS S γ b)
  else if b = C.b₂ γ.1 then (if γ.2.2 then C.muF S γ b else C.muS S γ b)
  else C.muF S γ b + C.muS S γ b - relu (C.muF S γ b + C.muS S γ b - 1)

def eps (S : Finset κ) (γ : Fin τ × Bool × Bool) : ℤ := relu (C.rd S γ none + ∑ b, C.hh S γ b - Fintype.card β)
def lam (S : Finset κ) (γ : Fin τ × Bool × Bool) (z : ζ) : ℤ := C.rd S γ (some (.inr z))

lemma sum_oh (o : Option (Fin q)) : ∑ p, oh o p = if o.isSome then 1 else 0 := by cases o <;> simp [oh]

/-- Lemma 10 (Decoding). For at most two active features, exactly `|S|` indices accept, one for each
active feature, and the word read there is its `Λ`. -/
theorem decoding (S : Finset κ) (hS : S.card ≤ 2) :
    (∀ γ, C.eps S γ = 0 ∨ C.eps S γ = 1) ∧
    ∃ g : κ → Fin τ × Bool × Bool, Set.InjOn g S ∧ (∀ γ, C.eps S γ = 1 ↔ ∃ k ∈ S, g k = γ) ∧
      ∀ k ∈ S, ∀ z, C.lam S (g k) z = bi (C.Λ k z) := by
  classical
  obtain ⟨F, E, O, hF, hE, hO, hcov, hdis, hOE, hEin, hFs, hEs⟩ := step_one C.P S hS
  let sl : Bool → β → Option (Fin q) := fun a b => if a then F b else O b
  have hsl : ∀ a b, sel a (inp C.P S b) = oh (sl a b) := by
    intro a b; cases a <;> simp [sel, sl, hF, hO]
  have hrd : ∀ γ e, C.rd S γ e = match sl γ.2.1 (C.b₁ γ.1), sl γ.2.2 (C.b₂ γ.1) with
      | some a, some b => C.T γ.1 e a (C.cls b) | _, _ => 0 := by
    intro γ e; rw [rd, hsl, hsl]; exact read_spec _ (fun p g => C.T_bit _ _ p g) _ _ _
  have hbit : ∀ γ e, C.rd S γ e = 0 ∨ C.rd S γ e = 1 := by
    intro γ e; rw [hrd]; split
    · exact C.T_bit _ _ _ _
    · left; rfl
  -- comparison bits
  have hmu : ∀ γ, ∀ k : κ, (∀ e, C.rd S γ e = bi (C.pay k e)) → ∀ b,
      (C.muF S γ b = if F b = some (C.P k b) then 1 else 0) ∧
      (C.muS S γ b = if E b = some (C.P k b) then 1 else 0) := by
    intro γ k hk b
    have hp : ∀ o : Option (Fin q), (∃ p, o = some p ∧ (fun j => C.dig (C.P k b) j) = C.dig p) ↔ o = some (C.P k b) := by
      intro o; constructor
      · rintro ⟨p, rfl, h⟩; rw [C.dig_inj h]
      · intro h; exact ⟨_, h, rfl⟩
    constructor
    · rw [muF, hF, hF, sum_oh, hFs C.b₀ b]; simp only [hk, pay]; rw [cmp_spec]; simp only [hp]
    · rw [muS, hE, hE, sum_oh, hEs C.b₀ b]; simp only [hk, pay]; rw [cmp_spec]; simp only [hp]
  have hcmp01 : ∀ γ b, (0 ≤ C.hh S γ b ∧ C.hh S γ b ≤ 1) := by
    have key : ∀ (o : Option (Fin q)) (k : δ → ℤ), 0 ≤ cmp C.dig (if o.isSome then 1 else 0) k (oh o)
        ∧ cmp C.dig (if o.isSome then 1 else 0) k (oh o) ≤ 1 := by
      intro o k
      have : 0 ≤ ∑ j, (relu (k j - ∑ p, bi (C.dig p j) * oh o p) + relu (∑ p, bi (C.dig p j) * oh o p - k j)) :=
        sum_nonneg fun j _ => by unfold relu; omega
      rw [cmp, relu]; split_ifs <;> omega
    intro γ b
    have a1 : 0 ≤ C.muF S γ b ∧ C.muF S γ b ≤ 1 := by rw [muF, hF, hF, sum_oh, hFs C.b₀ b]; exact key _ _
    have a2 : 0 ≤ C.muS S γ b ∧ C.muS S γ b ≤ 1 := by rw [muS, hE, hE, sum_oh, hEs C.b₀ b]; exact key _ _
    rw [hh]; split_ifs <;> (try unfold relu) <;> omega
  have heps : ∀ γ, C.eps S γ = if C.rd S γ none = 1 ∧ ∀ b, C.hh S γ b = 1 then 1 else 0 := by
    intro γ
    have e : ∑ b, C.hh S γ b - Fintype.card β = -∑ b, (1 - C.hh S γ b) := by
      rw [sum_sub_distrib]; simp
    have nn : ∀ b, 0 ≤ 1 - C.hh S γ b := fun b => by linarith [(hcmp01 γ b).2]
    rw [eps, add_sub_assoc, e]
    by_cases h : ∀ b, C.hh S γ b = 1
    · have : ∑ b, (1 - C.hh S γ b) = 0 := sum_eq_zero fun b _ => by rw [h b]; ring
      rw [this]; rcases hbit γ none with h' | h' <;> simp [h', h, relu]
    · rw [if_neg (fun hc => h hc.2)]
      obtain ⟨b, hb⟩ := not_forall.mp h
      have h1 : 1 - C.hh S γ b ≤ ∑ b, (1 - C.hh S γ b) :=
        single_le_sum (f := fun b => 1 - C.hh S γ b) (fun b _ => nn b) (mem_univ b)
      have := hcmp01 γ b
      rcases hbit γ none with h' | h' <;> rw [h', relu] <;> omega
  -- acceptance in terms of features
  have hacc : ∀ γ, C.eps S γ = 1 ↔ ∃ k ∈ S, C.θ k = γ.1 ∧ sl γ.2.1 (C.b₁ γ.1) = some (C.P k (C.b₁ γ.1))
      ∧ sl γ.2.2 (C.b₂ γ.1) = some (C.P k (C.b₂ γ.1)) := by
    rintro ⟨t, α, β'⟩
    rw [heps]
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := h1; rw [hrd] at h3; dsimp only at h3
      cases hA : sl α (C.b₁ t) with
      | none => rw [hA] at h3; simp at h3
      | some a => cases hB : sl β' (C.b₂ t) with
        | none => rw [hA, hB] at h3; simp at h3
        | some b =>
          rw [hA, hB] at h3; dsimp only at h3
          have hex : ∃ k, C.θ k = t ∧ C.P k (C.b₁ t) = a ∧ C.cls (C.P k (C.b₂ t)) = C.cls b := by
            by_contra hn; rw [C.T_empty t a _ hn] at h3; exact zero_ne_one h3
          obtain ⟨k, rfl, rfl, h6⟩ := hex
          have hk : ∀ e, C.rd S (C.θ k, α, β') e = bi (C.pay k e) := by
            intro e; rw [hrd]; dsimp only; rw [hA, hB]; dsimp only; rw [← h6]; exact C.T_at k e
          have mu := hmu _ k hk
          -- every position of k is active
          have hact : ∀ b, ∃ i ∈ S, C.P i b = C.P k b := by
            intro b
            have := h2 b
            have hor : F b = some (C.P k b) ∨ E b = some (C.P k b) := by
              by_contra hn; push Not at hn
              rw [hh, (mu b).1, (mu b).2, if_neg hn.1, if_neg hn.2] at this
              simp [relu] at this
            rcases hor with h | h
            · exact (hcov b _).mp (Or.inl h)
            · exact hEin b _ h
          have hkS : k ∈ S := by
            by_contra hn
            have : ∃ i j, S ⊆ {i, j} ∧ k ≠ i ∧ k ≠ j := by
              have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
              rcases hc with h | h | h
              · obtain ⟨i, hi, _⟩ := hact C.b₀; rw [card_eq_zero.mp h] at hi; simp at hi
              · obtain ⟨i, rfl⟩ := card_eq_one.mp h
                exact ⟨i, i, by simp, by simpa using hn, by simpa using hn⟩
              · obtain ⟨i, j, _, rfl⟩ := card_eq_two.mp h
                simp only [mem_insert, mem_singleton, not_or] at hn
                exact ⟨i, j, subset_rfl, hn.1, hn.2⟩
            obtain ⟨i, j, hs, hi, hj⟩ := this
            obtain ⟨b, hb1, hb2⟩ := C.p1 i j k hi hj
            obtain ⟨l, hl, hl2⟩ := hact b
            have := hs hl; simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl
            · exact hb1 hl2.symm
            · exact hb2 hl2.symm
          refine ⟨k, hkS, rfl, rfl, ?_⟩
          have h7 := h2 (C.b₂ (C.θ k))
          rw [hh, if_neg (C.ne _).symm, if_pos rfl, (mu _).1, (mu _).2] at h7
          cases β' with
          | true =>
            simp only [if_true] at h7
            have h8 : F (C.b₂ (C.θ k)) = some (C.P k (C.b₂ (C.θ k))) := by
              by_contra hn; rw [if_neg hn] at h7; exact zero_ne_one h7
            have h9 : F (C.b₂ (C.θ k)) = some b := by simpa [sl] using hB
            rw [← h9, h8]
          | false =>
            simp only [Bool.false_eq_true, if_false] at h7
            have h8 : E (C.b₂ (C.θ k)) = some (C.P k (C.b₂ (C.θ k))) := by
              by_contra hn; rw [if_neg hn] at h7; exact zero_ne_one h7
            have h9 := hOE _ _ (show O (C.b₂ (C.θ k)) = some b by simpa [sl] using hB)
            rw [← h9, h8]
    · rintro ⟨k, hkS, rfl, hA, hB⟩
      have hk : ∀ e, C.rd S (C.θ k, α, β') e = bi (C.pay k e) := by
        intro e; rw [hrd]; dsimp only; rw [hA, hB]; exact C.T_at k e
      have mu := hmu _ k hk
      refine ⟨by rw [hk]; rfl, fun b => ?_⟩
      have side : ∀ a b, sl a b = some (C.P k b) →
          (if a then C.muF S (C.θ k, α, β') b else C.muS S (C.θ k, α, β') b) = 1 := by
        intro a b h; cases a with
        | true => simp only [if_true]; rw [(mu b).1, if_pos (by simpa [sl] using h)]
        | false => simp only [Bool.false_eq_true, if_false]; rw [(mu b).2, if_pos (hOE _ _ (by simpa [sl] using h))]
      by_cases h1 : b = C.b₁ (C.θ k)
      · rw [hh, if_pos h1]; subst h1; exact side α _ hA
      by_cases h2 : b = C.b₂ (C.θ k)
      · rw [hh, if_neg h1, if_pos h2]; subst h2; exact side β' _ hB
      rw [hh, if_neg h1, if_neg h2]
      rcases (hcov b (C.P k b)).mpr ⟨k, hkS, rfl⟩ with h | h
      · rw [(mu b).1, (mu b).2, if_pos h]; split_ifs <;> simp [relu]
      · rw [(mu b).1, (mu b).2, if_pos (hOE _ _ h)]; split_ifs <;> simp [relu]
  -- the unique side of an active position
  have huniq : ∀ k ∈ S, ∀ b, ∃ a, sl a b = some (C.P k b) ∧ ∀ a', sl a' b = some (C.P k b) → a' = a := by
    intro k hk b
    rcases (hcov b (C.P k b)).mpr ⟨k, hk, rfl⟩ with h | h
    · refine ⟨true, by simpa [sl] using h, fun a' h' => ?_⟩
      cases a' with
      | true => rfl
      | false => exact absurd ⟨h, by simpa [sl] using h'⟩ (hdis b _)
    · refine ⟨false, by simpa [sl] using h, fun a' h' => ?_⟩
      cases a' with
      | false => rfl
      | true => exact absurd ⟨by simpa [sl] using h', h⟩ (hdis b _)
  choose! side hside hside' using huniq
  let g : κ → Fin τ × Bool × Bool := fun k => (C.θ k, side k (C.b₁ (C.θ k)), side k (C.b₂ (C.θ k)))
  refine ⟨fun γ => ?_, g, ?_, ?_, ?_⟩
  · rw [heps]; split_ifs <;> simp
  · intro k hk k' hk' h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have a1 := hside k hk (C.b₁ (C.θ k)); have a2 := hside k' hk' (C.b₁ (C.θ k'))
    have b1 := hside k hk (C.b₂ (C.θ k)); have b2 := hside k' hk' (C.b₂ (C.θ k'))
    rw [← h1] at a2 b2 h2 h3
    rw [h2, a2] at a1; rw [h3, b2] at b1
    exact C.p2 k k' h1 (Option.some.inj a1).symm (congrArg C.cls (Option.some.inj b1).symm)
  · intro γ; rw [hacc]
    constructor
    · rintro ⟨k, hk, h1, h2, h3⟩
      refine ⟨k, hk, ?_⟩
      obtain ⟨t, α, β'⟩ := γ; dsimp only at h1 h2 h3; subst h1
      simp only [g]; rw [hside' k hk _ _ h2, hside' k hk _ _ h3]
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl, hside k hk _, hside k hk _⟩
  · intro k hk z
    rw [lam, hrd]; simp only [g]
    rw [hside k hk, hside k hk]; dsimp only; rw [C.T_at]; rfl

/-- Theorem 2(a), output: if `Λ` holds the digits of the positions of an output block code `P'`, one
matching neuron per index, block and position writes the sum of the output codes of the active features. -/
theorem write_out {β' : Type*} [Fintype β'] [DecidableEq β'] {q' : ℕ} {δ' : Type*} [Fintype δ'] [DecidableEq δ']
    (C : Setup κ β δ (β' × δ') q G τ) (P' : κ → β' → Fin q') (dig' : Fin q' → δ' → Bool)
    (hd : Function.Injective dig') (hΛ : ∀ k b j, C.Λ k (b, j) = dig' (P' k b) j)
    (S : Finset κ) (hS : S.card ≤ 2) (b : β') (p : Fin q') :
    ∑ γ, relu (∑ j, (if dig' p j then C.lam S γ (b, j) else -C.lam S γ (b, j)) - ∑ j, bi (dig' p j) + C.eps S γ)
      = inp P' S b p := by
  classical
  obtain ⟨h01, g, hinj, hacc, hlam⟩ := C.decoding S hS
  have lam01 : ∀ γ z, C.lam S γ z = 0 ∨ C.lam S γ z = 1 := by
    intro γ z
    obtain ⟨F, E, O, hF, hE, hO, -⟩ := step_one C.P S hS
    have hsl : ∀ a b, sel a (inp C.P S b) = oh (if a then F b else O b) := by
      intro a b; cases a <;> simp [sel, hF, hO]
    rw [lam, rd, hsl, hsl, read_spec _ (fun p g => C.T_bit _ _ p g)]
    split
    · exact C.T_bit _ _ _ _
    · left; rfl
  have term : ∀ γ, relu (∑ j, (if dig' p j then C.lam S γ (b, j) else -C.lam S γ (b, j)) - ∑ j, bi (dig' p j) + C.eps S γ)
      = if C.eps S γ = 1 ∧ ∀ j, C.lam S γ (b, j) = bi (dig' p j) then 1 else 0 := by
    intro γ
    have e1 : ∀ j, C.lam S γ (b, j) = bi (decide (C.lam S γ (b, j) = 1)) := by
      intro j; rcases lam01 γ (b, j) with h | h <;> simp [h]
    have e2 : C.eps S γ = bi (decide (C.eps S γ = 1)) := by rcases h01 γ with h | h <;> simp [h]
    have hm := matching (fun j => decide (C.lam S γ (b, j) = 1)) (dig' p) (decide (C.eps S γ = 1))
    simp only [← e1, ← e2, decide_eq_true_eq] at hm
    rw [hm]
    congr 1
    refine propext (and_congr_right fun _ => ?_)
    constructor
    · intro h j; rw [e1 j, congrFun h j]
    · intro h; funext j; rw [h j]; cases dig' p j <;> simp
  simp only [term]
  have himg : univ.filter (fun γ => C.eps S γ = 1) = S.image g := by
    ext γ; simp only [mem_filter, mem_univ, true_and, mem_image]; exact hacc γ
  calc _ = ∑ γ ∈ univ.filter (fun γ => C.eps S γ = 1), if ∀ j, C.lam S γ (b, j) = bi (dig' p j) then (1 : ℤ) else 0 := by
        rw [sum_filter]; refine sum_congr rfl fun γ _ => ?_
        by_cases h : C.eps S γ = 1 <;> simp [h]
    _ = ∑ k ∈ S, if ∀ j, C.lam S (g k) (b, j) = bi (dig' p j) then (1 : ℤ) else 0 := by
        rw [himg, sum_image hinj]
    _ = _ := by
        rw [inp]; refine sum_congr rfl fun k hk => ?_
        congr 1; refine propext ⟨fun h => hd ?_, fun h j => ?_⟩
        · funext j
          have := h j; rw [hlam k hk, hΛ] at this
          revert this; cases dig' (P' k b) j <;> cases dig' p j <;> simp
        · rw [hlam k hk, hΛ, h]
end Setup
end SuperGap
