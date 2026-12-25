import SuperGap.DepthMain
import SuperGap.GateLimit
/-!
# AND gates in two layers per step

State: `Q` slots, each empty or holding a feature `j`. A slot stores the one-hot digits of `j` as in `DepthUpper.lean`, every bit of
these digits together with its negation, and one neuron that says that the slot is taken.

A gate `k` is found from its first input. Layer 1 is a layer of ANDs of literals: one neuron for every output slot, every pattern `o` of taken
slots, every second address digit and every table entry. It looks up the bits of `k` and marks every bit in which another
input of `k` is not what a slot holds. Layer 2 compares the bits of `k` with those of the target and subtracts the marks.
-/
open Finset
namespace SuperGap.And2
open SuperGap.Depth
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {Q s D l q m r F v : ℕ}

/-- Names of table bits: digit and bit number. -/
abbrev Th (s l : ℕ) := Fin (s + 2) × Fin l
/-- Contents of a slot: digits, signed bits, "taken". -/
abbrev Co (s D l : ℕ) := (Fin (s + 2) × Fin D) ⊕ ((Th s l × Bool) ⊕ Unit)

def tab (dig : Fin m → Fin (s + 2) → Fin D) (θ : Th s l) (j : Fin m) : Bool := (dig j θ.1).val.testBit θ.2

def val (dig : Fin m → Fin (s + 2) → Fin D) : Co s D l → Fin m → Prop
  | .inl (t, z), j => dig j t = z
  | .inr (.inl (θ, b)), j => tab dig θ j = b
  | .inr (.inr _), _ => True

instance (dig : Fin m → Fin (s + 2) → Fin D) (x : Co s D l) (j : Fin m) : Decidable (val dig x j) := by
  unfold val; split <;> infer_instance

/-- The state. -/
def sta (dig : Fin m → Fin (s + 2) → Fin D) (x : Fin Q × Co s D l) (g : Fin Q → Option (Fin m)) : ℤ :=
  match g x.1 with
  | none => 0
  | some j => if val dig x.2 j then 1 else 0

lemma sta_cases (dig : Fin m → Fin (s + 2) → Fin D) (x : Fin Q × Co s D l) (g : Fin Q → Option (Fin m)) :
    sta dig x g = 0 ∨ sta dig x g = 1 := by
  unfold sta; split
  · exact Or.inl rfl
  · split_ifs <;> simp

/-- The bits that decide the content `x`, and their values. -/
def supp : Co s D l → Finset (Th s l)
  | .inl (t, _) => univ.filter fun θ => θ.1 = t
  | .inr (.inl (θ, _)) => {θ}
  | .inr (.inr _) => ∅
def want : Co s D l → Th s l → Bool
  | .inl (_, z), θ => z.val.testBit θ.2
  | .inr (.inl (_, b)), _ => b
  | .inr (.inr _), _ => true

lemma val_iff {dig : Fin m → Fin (s + 2) → Fin D} (hD : D ≤ 2 ^ l) (x : Co s D l) (j : Fin m) :
    val dig x j ↔ ∀ θ ∈ supp x, tab dig θ j = want x θ := by
  rcases x with ⟨t, z⟩ | ⟨θ, b⟩ | u
  · simp only [val, supp, want, tab, mem_filter, mem_univ, true_and]
    constructor
    · rintro h ⟨t', o⟩ rfl; simp only; rw [h]
    · intro h
      refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
      by_cases hi : i < l
      · exact h (t, ⟨i, hi⟩) rfl
      · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.mp hi)
        rw [Nat.testBit_lt_two_pow (((dig j t).isLt.trans_le hD).trans_le this),
          Nat.testBit_lt_two_pow ((z.isLt.trans_le hD).trans_le this)]
  · simp [val, supp, want]
  · simp [val, supp]

lemma supp_card (x : Co s D l) : (supp x).card ≤ l + 1 := by
  rcases x with ⟨t, z⟩ | ⟨θ, b⟩ | u
  · have : (supp (.inl (t, z) : Co s D l)).card ≤ (univ : Finset (Fin l)).card := by
      refine card_le_card_of_injOn (fun θ => θ.2) (fun _ _ => mem_univ _) ?_
      rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      simp only [supp, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h' e
      rw [h, h', e]
    simp at this; omega
  · simp [supp]
  · simp [supp]

/-- Different features differ in a table bit. -/
lemma tab_ne {dig : Fin m → Fin (s + 2) → Fin D} (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k) (hD : D ≤ 2 ^ l)
    {j k : Fin m} (h : j ≠ k) : ∃ θ : Th s l, tab dig θ j ≠ tab dig θ k := by
  by_contra hc
  push Not at hc
  have key : ∀ t, dig j t = dig k t := fun t =>
    (val_iff (dig := dig) hD (.inl (t, dig k t) : Co s D l) j).mpr fun θ hθ => by
      rw [hc θ]; exact (val_iff (dig := dig) hD (.inl (t, dig k t) : Co s D l) k).mp rfl θ hθ
  exact h (hinj j k (key 0) (key 1))

/-- Taken slots. -/
def occ (g : Fin Q → Option (Fin m)) : Finset (Fin Q) := univ.filter fun P => (g P).isSome

/-- Table entries: nothing; a bit of the output; a bit of another input. -/
abbrev Ent (s l r : ℕ) := Unit ⊕ ((Th s l × Bool) ⊕ (Fin r × Th s l × Bool))

def cond (dig : Fin m → Fin (s + 2) → Fin D) : Ent s l r → Fin m × (Fin r → Fin m) → Prop
  | .inl _, _ => True
  | .inr (.inl (θ, b)), k => tab dig θ k.1 = b
  | .inr (.inr (i, θ, b)), k => tab dig θ (k.2 i) = b

instance (dig : Fin m → Fin (s + 2) → Fin D) (κ : Ent s l r) (k : Fin m × (Fin r → Fin m)) : Decidable (cond dig κ k) := by
  unfold cond; split <;> infer_instance

section net
variable (dig : Fin m → Fin (s + 2) → Fin D) (sl : Fin Q ≃ (Fin (r + 1) → Fin v) × Fin F) (rk : Finset (Fin Q) → Fin v → Fin Q)
  (G : Fin F → Fin m → Option (Fin m × (Fin r → Fin m)))

/-- The slot from which output slot `σ` reads input `i` when the pattern is `o`. -/
def src (σ : Fin Q) (o : Finset (Fin Q)) (i : Fin (r + 1)) : Fin Q := rk o ((sl σ).1 i)

/-- The output slots. -/
def out (g : Fin Q → Option (Fin m)) (σ : Fin Q) : Option (Fin m) :=
  (g (src sl rk σ (occ g) 0)).bind fun j => (G (sl σ).2 j).bind fun k =>
    if ∀ i : Fin r, g (src sl rk σ (occ g) i.succ) = some (k.2 i) then some k.1 else none

/-- Middle neurons. -/
abbrev Mi (Q s l q r : ℕ) := Fin Q × Finset (Fin Q) × Fin q × Ent s l r

/-- The literal that switches a mark off. -/
def pen (σ : Fin Q) (o : Finset (Fin Q)) (z : Fin Q × Co s D l → ℤ) : Ent s l r → ℤ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (i, θ, b)) => z (src sl rk σ o i.succ, .inr (.inl (θ, b)))

/-- Values of the middle layer. -/
def mi (y : Mi Q s l q r) (g : Fin Q → Option (Fin m)) : ℤ :=
  match g (src sl rk y.1 y.2.1 0) with
  | none => 0
  | some j => match G (sl y.1).2 j with
    | none => 0
    | some k => if occ g = y.2.1 ∧ (dig j 1).val = y.2.2.1.val ∧ cond dig y.2.2.2 k ∧
        pen sl rk y.1 y.2.1 (fun x => sta dig x g) y.2.2.2 = 0 then 1 else 0

open Classical in
noncomputable def tb (y : Mi Q s l q r) (α : Fin D) : ℤ :=
  if ∃ j k, dig j 0 = α ∧ (dig j 1).val = y.2.2.1.val ∧ G (sl y.1).2 j = some k ∧ cond dig y.2.2.2 k then 1 else 0

lemma tb_cases (y : Mi Q s l q r) (α : Fin D) : tb dig sl G y α = 0 ∨ tb dig sl G y α = 1 := by
  unfold tb; split_ifs <;> simp

lemma pattern (o a : Finset (Fin Q)) :
    ∑ P, (if P ∈ o then (1 : ℤ) else -1) * (if P ∈ a then 1 else 0) - o.card ≤ if a = o then 0 else -1 := by
  have e : ∑ P, (if P ∈ o then (1 : ℤ) else -1) * (if P ∈ a then 1 else 0) - o.card
      = - ((univ.filter fun P => ¬ (P ∈ a ↔ P ∈ o)).card : ℤ) := by
    have h1 : (o.card : ℤ) = ∑ P : Fin Q, if P ∈ o then 1 else 0 := by simp
    rw [h1, ← sum_sub_distrib, card_filter]; push_cast; rw [← sum_neg_distrib]
    refine sum_congr rfl fun P _ => ?_
    by_cases h1 : P ∈ o <;> by_cases h2 : P ∈ a <;> simp [h1, h2]
  rw [e]
  split_ifs with h
  · omega
  · have : 0 < (univ.filter fun P => ¬ (P ∈ a ↔ P ∈ o)).card := by
      rw [card_pos]
      by_contra hc
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hc
      exact h (Finset.ext fun P => not_not.mp (hc (mem_univ P)))
    omega

lemma pattern_eq (o : Finset (Fin Q)) :
    ∑ P, (if P ∈ o then (1 : ℤ) else -1) * (if P ∈ o then 1 else 0) - o.card = 0 := by
  have h1 : (o.card : ℤ) = ∑ P : Fin Q, if P ∈ o then 1 else 0 := by simp
  rw [h1, ← sum_sub_distrib]
  exact sum_eq_zero fun P _ => by by_cases h : P ∈ o <;> simp [h]

lemma sta_occ (g : Fin Q → Option (Fin m)) (P : Fin Q) :
    sta dig (P, (.inr (.inr ()) : Co s D l)) g = if P ∈ occ g then 1 else 0 := by
  unfold sta occ
  simp only [mem_filter, mem_univ, true_and]
  cases g P <;> simp [val]

/-- The linear form of a middle neuron. -/
noncomputable def lin (hqD : q ≤ D) (y : Mi Q s l q r) (z : Fin Q × Co s D l → ℤ) : ℤ :=
  (∑ α, tb dig sl G y α * z (src sl rk y.1 y.2.1 0, .inl (0, α))
    + z (src sl rk y.1 y.2.1 0, .inl (1, ⟨y.2.2.1.val, y.2.2.1.isLt.trans_le hqD⟩))
    + ∑ P, (if P ∈ y.2.1 then (1 : ℤ) else -1) * z (P, .inr (.inr ())))
    - pen sl rk y.1 y.2.1 z y.2.2.2

/-- **Layer 1.** -/
lemma mi_eq (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k) (hqD : q ≤ D) (y : Mi Q s l q r)
    (g : Fin Q → Option (Fin m)) :
    mi dig sl rk G y g = relu (lin dig sl rk G hqD y (fun x => sta dig x g) + (-(y.2.1.card : ℤ) - 1)) := by
  obtain ⟨σ, o, β, κ⟩ := y
  have hp : pen sl rk σ o (fun x => sta dig x g) κ = 0 ∨ pen sl rk σ o (fun x => sta dig x g) κ = 1 := by
    rcases κ with u | ⟨θ, b⟩ | ⟨i, θ, b⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact sta_cases dig _ g
  have hpat := pattern o (occ g)
  simp only [lin, sta_occ]
  set R := ∑ P, (if P ∈ o then (1 : ℤ) else -1) * (if P ∈ occ g then 1 else 0) with hR
  set p := pen sl rk σ o (fun x => sta dig x g) κ with hpdef
  simp only [mi]
  rw [← hpdef]
  -- the two address terms
  cases hg : g (src sl rk σ o 0) with
  | none =>
    have e1 : ∀ x : Co s D l, sta dig (src sl rk σ o 0, x) g = 0 := fun x => by simp [sta, hg]
    simp only [e1, mul_zero, sum_const_zero]
    rw [relu, max_eq_right]
    split_ifs at hpat <;> omega
  | some j =>
    have e1 : ∀ x : Co s D l, sta dig (src sl rk σ o 0, x) g = if val dig x j then 1 else 0 := fun x => by simp [sta, hg]
    simp only [e1, val, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    have ht := tb_cases dig sl G (σ, o, β, κ) (dig j 0)
    by_cases hβ : (dig j 1).val = β.val
    · rw [if_pos (Fin.ext hβ : dig j 1 = ⟨β.val, _⟩)]
      have ht1 : tb dig sl G (σ, o, β, κ) (dig j 0) = 1 ↔ ∃ k, G (sl σ).2 j = some k ∧ cond dig κ k := by
        unfold tb
        constructor
        · intro h
          have h' : ∃ j' k, dig j' 0 = dig j 0 ∧ (dig j' 1).val = β.val ∧ G (sl σ).2 j' = some k ∧ cond dig κ k := by
            by_contra hc; rw [if_neg hc] at h; norm_num at h
          obtain ⟨j', k, a, b, c, d⟩ := h'
          rw [hinj j' j a (Fin.ext (b.trans hβ.symm))] at c; exact ⟨k, c, d⟩
        · rintro ⟨k, a, b⟩; exact if_pos ⟨j, k, rfl, hβ, a, b⟩
      cases hG : G (sl σ).2 j with
      | none =>
        have : tb dig sl G (σ, o, β, κ) (dig j 0) = 0 := by
          rcases ht with h | h
          · exact h
          · obtain ⟨k, hk, -⟩ := ht1.mp h; rw [hG] at hk; simp at hk
        rw [this]; simp only; rw [relu, max_eq_right]
        split_ifs at hpat <;> omega
      | some k =>
        simp only
        by_cases hc : cond dig κ k
        · rw [ht1.mpr ⟨k, hG, hc⟩]
          by_cases ho : occ g = o
          · have : R = o.card := by have := pattern_eq o; rw [hR, ho]; linarith
            rw [this]
            rcases hp with h | h
            · rw [h, if_pos ⟨ho, hβ, hc, rfl⟩, relu, max_eq_left] <;> omega
            · rw [h, if_neg (by rintro ⟨-, -, -, h'⟩; norm_num at h'), relu, max_eq_right]; omega
          · rw [if_neg ho] at hpat
            rw [if_neg fun h => ho h.1, relu, max_eq_right]; omega
        · have : tb dig sl G (σ, o, β, κ) (dig j 0) = 0 := by
            rcases ht with h | h
            · exact h
            · obtain ⟨k', hk, hk'⟩ := ht1.mp h
              rw [hG] at hk; rw [← Option.some.inj hk] at hk'; exact absurd hk' hc
          rw [this, if_neg fun h => hc h.2.2.1, relu, max_eq_right]
          split_ifs at hpat <;> omega
    · rw [if_neg fun h => hβ (congrArg Fin.val h)]
      have : (match G (sl σ).2 j with
        | none => (0 : ℤ)
        | some k => if occ g = o ∧ (dig j 1).val = β.val ∧ cond dig κ k ∧ p = 0 then 1 else 0) = 0 := by
        cases G (sl σ).2 j with
        | none => rfl
        | some k => exact if_neg fun h => hβ h.2.1
      rw [this, relu, max_eq_right]
      split_ifs at hpat <;> omega

/-- Weights of layer 2. -/
def cf (x : Co s D l) : Ent s l r → ℤ
  | .inl _ => 1
  | .inr (.inl (θ, b)) => if θ ∈ supp x ∧ want x θ = b then 1 else 0
  | .inr (.inr _) => -1

/-- **Layer 2.** -/
lemma sta_out (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k) (hq : ∀ j, (dig j 1).val < q)
    (hD : D ≤ 2 ^ l) (hl : 0 < l) (x : Fin Q × Co s D l) (g : Fin Q → Option (Fin m)) :
    sta dig x (out sl rk G g) = relu (∑ p : Finset (Fin Q) × Fin q × Ent s l r, cf x.2 p.2.2 * mi dig sl rk G (x.1, p) g
      + (-((supp x.2).card : ℤ))) := by
  obtain ⟨σ, x⟩ := x
  simp only
  have e0 : ∑ p : Finset (Fin Q) × Fin q × Ent s l r, cf x p.2.2 * mi dig sl rk G (σ, p) g
      = ∑ β : Fin q, ∑ κ : Ent s l r, cf x κ * mi dig sl rk G (σ, occ g, β, κ) g := by
    rw [Fintype.sum_prod_type, sum_eq_single (occ g)]
    · rw [Fintype.sum_prod_type]
    · intro o _ ho
      refine sum_eq_zero fun p _ => ?_
      have : mi dig sl rk G (σ, o, p) g = 0 := by
        unfold mi; simp only
        split
        · rfl
        · split
          · rfl
          · exact if_neg fun h => ho h.1.symm
      rw [this, mul_zero]
    · simp
  rw [e0]
  cases hg : g (src sl rk σ (occ g) 0) with
  | none =>
    have h1 : ∀ (β : Fin q) (κ : Ent s l r), mi dig sl rk G (σ, occ g, β, κ) g = 0 := fun β κ => by unfold mi; simp only [hg]
    have h2 : out sl rk G g σ = none := by unfold out; rw [hg]; rfl
    simp only [h1, mul_zero, sum_const_zero, sta, h2, relu]
    rw [max_eq_right]; omega
  | some j =>
  cases hG : G (sl σ).2 j with
  | none =>
    have h1 : ∀ (β : Fin q) (κ : Ent s l r), mi dig sl rk G (σ, occ g, β, κ) g = 0 := fun β κ => by unfold mi; simp only [hg, hG]
    have h2 : out sl rk G g σ = none := by unfold out; rw [hg]; simp [hG]
    simp only [h1, mul_zero, sum_const_zero, sta, h2, relu]
    rw [max_eq_right]; omega
  | some k =>
    have h1 : ∀ (β : Fin q) (κ : Ent s l r), mi dig sl rk G (σ, occ g, β, κ) g = if (dig j 1).val = β.val ∧ cond dig κ k ∧
        pen sl rk σ (occ g) (fun x => sta dig x g) κ = 0 then 1 else 0 := fun β κ => by
      unfold mi; simp only [hg, hG, true_and]
    rw [sum_eq_single (⟨(dig j 1).val, hq j⟩ : Fin q)]
    rotate_left
    · intro β _ hβ
      refine sum_eq_zero fun κ _ => ?_
      rw [h1, if_neg fun h => hβ (Fin.ext h.1.symm), mul_zero]
    · simp
    simp only [h1, true_and]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [cf, cond, pen, true_and, and_true, if_true, univ_unique, sum_singleton, mul_one]
    -- bits of the output
    have b1 : ∑ p : Th s l × Bool, (if p.1 ∈ supp x ∧ want x p.1 = p.2 then (1 : ℤ) else 0) * (if tab dig p.1 k.1 = p.2 then 1 else 0)
        = ∑ θ ∈ supp x, if tab dig θ k.1 = want x θ then 1 else 0 := by
      rw [Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (fun θ => θ ∈ supp x)]
      rw [sum_eq_zero (s := univ.filter fun θ => ¬ θ ∈ supp x), add_zero]
      · rw [show (univ.filter fun θ => θ ∈ supp x) = supp x by ext; simp]
        refine sum_congr rfl fun θ hθ => ?_
        rw [Fintype.sum_bool]
        cases tab dig θ k.1 <;> cases want x θ <;> simp [hθ]
      · intro θ hθ
        have : θ ∉ supp x := (mem_filter.mp hθ).2
        simp [this]
    -- marks
    set Mk : ℤ := ∑ p : Fin r × Th s l × Bool,
      (if tab dig p.2.1 (k.2 p.1) = p.2.2 ∧ sta dig (src sl rk σ (occ g) p.1.succ, .inr (.inl (p.2.1, p.2.2))) g = 0 then (1 : ℤ) else 0)
      with hMk
    have b2 : ∑ p : Fin r × Th s l × Bool, (-1 : ℤ) *
        (if tab dig p.2.1 (k.2 p.1) = p.2.2 ∧ sta dig (src sl rk σ (occ g) p.1.succ, .inr (.inl (p.2.1, p.2.2))) g = 0 then (1 : ℤ) else 0)
        = - Mk := by rw [hMk, ← mul_sum]; ring
    have b3 : (∀ i : Fin r, g (src sl rk σ (occ g) i.succ) = some (k.2 i)) → Mk = 0 := by
      intro h
      refine sum_eq_zero fun p _ => if_neg ?_
      rintro ⟨a, b⟩
      simp only [sta, h p.1, val, a, if_true] at b
      norm_num at b
    have b4 : (¬ ∀ i : Fin r, g (src sl rk σ (occ g) i.succ) = some (k.2 i)) → 1 ≤ Mk := by
      intro h
      push Not at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨θ, hθ⟩ : ∃ θ : Th s l, sta dig (src sl rk σ (occ g) i.succ, .inr (.inl (θ, tab dig θ (k.2 i)))) g = 0 := by
        cases hj : g (src sl rk σ (occ g) i.succ) with
        | none => exact ⟨(0, ⟨0, hl⟩), by simp [sta, hj]⟩
        | some j' =>
          obtain ⟨θ, hθ⟩ := tab_ne (dig := dig) hinj hD (j := j') (k := k.2 i) fun e => hi (by rw [hj, e])
          exact ⟨θ, by simp [sta, hj, val, hθ]⟩
      calc (1 : ℤ) = if tab dig θ (k.2 i) = tab dig θ (k.2 i) ∧
            sta dig (src sl rk σ (occ g) i.succ, .inr (.inl (θ, tab dig θ (k.2 i)))) g = 0 then 1 else 0 := by simp [hθ]
        _ ≤ Mk := single_le_sum (f := fun p : Fin r × Th s l × Bool =>
            if tab dig p.2.1 (k.2 p.1) = p.2.2 ∧ sta dig (src sl rk σ (occ g) p.1.succ, .inr (.inl (p.2.1, p.2.2))) g = 0 then (1 : ℤ) else 0)
            (fun p _ => by positivity) (mem_univ (i, θ, tab dig θ (k.2 i)))
    have b5 : ∑ θ ∈ supp x, (if tab dig θ k.1 = want x θ then (1 : ℤ) else 0) ≤ (supp x).card := by
      calc _ ≤ ∑ _θ ∈ supp x, (1 : ℤ) := sum_le_sum fun θ _ => by split_ifs <;> norm_num
        _ = _ := by simp
    rw [b1]
    suffices goal : sta dig (σ, x) (out sl rk G g) =
        relu (1 + ((∑ θ ∈ supp x, if tab dig θ k.1 = want x θ then (1 : ℤ) else 0) + -Mk) + -((supp x).card : ℤ)) by
      refine goal.trans ?_
      rw [← b2]
      congr 3
    by_cases hall : ∀ i : Fin r, g (src sl rk σ (occ g) i.succ) = some (k.2 i)
    · have h2 : out sl rk G g σ = some k.1 := by unfold out; rw [hg]; simp [hG, hall]
      rw [b3 hall]
      simp only [sta, h2]
      by_cases hv : val dig x k.1
      · have : ∑ θ ∈ supp x, (if tab dig θ k.1 = want x θ then (1 : ℤ) else 0) = (supp x).card := by
          rw [sum_congr rfl fun θ hθ => if_pos ((val_iff hD x k.1).mp hv θ hθ)]; simp
        rw [if_pos hv, this, relu, max_eq_left] <;> omega
      · rw [if_neg hv, relu, max_eq_right]
        obtain ⟨θ, hθ, hne⟩ : ∃ θ ∈ supp x, tab dig θ k.1 ≠ want x θ := by
          by_contra hc; push Not at hc; exact hv ((val_iff hD x k.1).mpr hc)
        have : ∑ θ ∈ supp x, (if tab dig θ k.1 = want x θ then (1 : ℤ) else 0) < ∑ _θ ∈ supp x, (1 : ℤ) :=
          sum_lt_sum (fun θ _ => by split_ifs <;> norm_num) ⟨θ, hθ, by rw [if_neg hne]; norm_num⟩
        simp only [sum_const, nsmul_eq_mul, mul_one] at this
        omega
    · have h2 : out sl rk G g σ = none := by unfold out; rw [hg]; simp [hG, hall]
      have := b4 hall
      simp only [sta, h2]
      rw [relu, max_eq_right]; omega

/-- **One layer of AND gates is a network of depth 2** with weights at most 4. -/
theorem and_step {n : ℕ} (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k) (hq : ∀ j, (dig j 1).val < q)
    (hqD : q ≤ D) (hD : D ≤ 2 ^ l) (hl : 0 < l) (hln : l + 1 ≤ n) (hQ : Q + 1 ≤ n) (e : Fin Q × Co s D l ↪ Fin n)
    (e' : Mi Q s l q r ↪ Fin n) :
    Realized e (fun x (g : Fin Q → Option (Fin m)) => sta dig x g) 2 e (fun x g => sta dig x (out sl rk G g)) := by
  have h1 : Realized e (fun x (g : Fin Q → Option (Fin m)) => sta dig x g) 1 e' (fun y g => mi dig sl rk G y g) := by
    refine (realized_zero e _).step e' _ fun y => ?_
    refine ⟨lin dig sl rk G hqD y, -(y.2.1.card : ℤ) - 1, ?_, ?_, fun g => mi_eq dig sl rk G hinj hqD y g⟩
    · refine Fm.mono (K := 1 + 1 + 1 + 1) (by norm_num) (Fm.sub (Fm.add (Fm.add ?_ (Fm.proj _)) ?_) ?_)
      · exact Fm.sum 1 (fun α : Fin D => ((src sl rk y.1 y.2.1 0, .inl (0, α)) : Fin Q × Co s D l)) (fun a b h => by simpa using h) _
          fun α => by rcases tb_cases dig sl G y α with h | h <;> rw [h] <;> norm_num
      · exact Fm.sum 1 (fun P : Fin Q => ((P, .inr (.inr ())) : Fin Q × Co s D l)) (fun a b h => by simpa using h) _
          fun P => by split_ifs <;> norm_num
      · rcases y.2.2.2 with u | ⟨θ, b⟩ | ⟨i, θ, b⟩
        · exact ⟨0, by simp, by simp [pen]⟩
        · exact ⟨0, by simp, by simp [pen]⟩
        · exact Fm.proj _
    · have a : y.2.1.card ≤ Q := (card_le_univ _).trans (by simp)
      rw [abs_le]; omega
  refine h1.step e _ fun x => ?_
  refine ⟨fun z => ∑ p : Finset (Fin Q) × Fin q × Ent s l r, cf x.2 p.2.2 * z (x.1, p), -((supp x.2).card : ℤ), ?_, ?_,
    fun g => sta_out dig sl rk G hinj hq hD hl x g⟩
  · refine Fm.mono (K := 1) (by norm_num) ?_
    refine Fm.sum 1 (fun p : Finset (Fin Q) × Fin q × Ent s l r => ((x.1, p) : Mi Q s l q r)) (fun a b h => by simpa using h) _ fun p => ?_
    rcases p.2.2 with u | ⟨θ, b⟩ | u
    · simp [cf]
    · simp only [cf]; split_ifs <;> norm_num
    · simp [cf]
  · have := supp_card x.2
    rw [abs_neg, Nat.abs_cast]; exact_mod_cast this.trans hln
end net
end SuperGap.And2
