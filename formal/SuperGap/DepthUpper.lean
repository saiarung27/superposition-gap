import SuperGap.StackLimit
/-!
# Two layers per step are enough

State: `v` slots. A slot is empty or holds a feature `j` as one-hot digits `dig j t`, `t : Fin (s+2)`, each in
`Fin D`. Digits 0 and 1 are the address of `j`; the others are free and carry the compact format of Theorem E.

* Layer 1 looks up the binary digits of every `dig (f j) t` in a table indexed by the address.
* Layer 2 compares them with the binary digits of `k`: one ReLU per unit gives `[dig (f j) t = k]`.

All weights are at most 4 and all biases at most `n`, as in Theorem E.
-/
open Finset
namespace SuperGap.Depth
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {v s D l q m : ℕ}

/-- State neurons: slot, digit, value. -/
abbrev St (v s D : ℕ) := Fin v × Fin (s + 2) × Fin D
/-- Middle neurons: slot, digit, bit number (`none` is a bit that is always 1), second address digit. -/
abbrev Md (v s l q : ℕ) := Fin v × Fin (s + 2) × Option (Fin l) × Fin q

/-- The state for a slot assignment `g`. -/
def st (dig : Fin m → Fin (s + 2) → Fin D) (x : St v s D) (g : Fin v → Option (Fin m)) : ℤ :=
  match g x.1 with
  | none => 0
  | some j => if dig j x.2.1 = x.2.2 then 1 else 0

/-- Bits of a number, with one extra bit that is always 1. -/
def bt (o : Option (Fin l)) (z : ℕ) : Bool := match o with
  | none => true
  | some i => z.testBit i

lemma bt_inj {z k : ℕ} (hz : z < 2 ^ l) (hk : k < 2 ^ l) (h : ∀ o : Option (Fin l), bt o z = bt o k) : z = k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < l
  · exact h (some ⟨i, hi⟩)
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (hz.trans_le this), Nat.testBit_lt_two_pow (hk.trans_le this)]

/-- The values of the middle layer. -/
def mid (dig : Fin m → Fin (s + 2) → Fin D) (f : Fin m → Fin m) (y : Md v s l q) (g : Fin v → Option (Fin m)) : ℤ :=
  match g y.1 with
  | none => 0
  | some j => if (dig j 1).val = y.2.2.2.val ∧ bt y.2.2.1 (dig (f j) y.2.1).val = true then 1 else 0

open Classical in
/-- The table: a bit for every address `(α, β)`. -/
noncomputable def tbl (dig : Fin m → Fin (s + 2) → Fin D) (f : Fin m → Fin m) (t : Fin (s + 2)) (o : Option (Fin l))
    (β : Fin q) (α : Fin D) : ℤ :=
  if ∃ j, dig j 0 = α ∧ (dig j 1).val = β.val ∧ bt o (dig (f j) t).val = true then 1 else 0

lemma tbl_abs (dig : Fin m → Fin (s + 2) → Fin D) (f : Fin m → Fin m) (t : Fin (s + 2)) (o : Option (Fin l))
    (β : Fin q) (α : Fin D) : |tbl dig f t o β α| ≤ (1 : ℕ) := by unfold tbl; split_ifs <;> simp

/-- **Layer 1**: the table lookup. -/
lemma mid_eq {dig : Fin m → Fin (s + 2) → Fin D} (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k)
    (hqD : q ≤ D) (f : Fin m → Fin m) (y : Md v s l q) (g : Fin v → Option (Fin m)) :
    mid dig f y g = relu (∑ α, tbl dig f y.2.1 y.2.2.1 y.2.2.2 α * st dig (y.1, 0, α) g
      + st dig (y.1, 1, ⟨y.2.2.2.val, y.2.2.2.isLt.trans_le hqD⟩) g + (-1)) := by
  obtain ⟨r, t, o, β⟩ := y
  simp only [mid, st]
  cases hg : g r with
  | none => simp [relu]
  | some j =>
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    by_cases hβ : (dig j 1).val = β.val
    · rw [if_pos (Fin.ext hβ : dig j 1 = ⟨β.val, _⟩)]
      by_cases hb : bt o (dig (f j) t).val = true
      · have : tbl dig f t o β (dig j 0) = 1 := if_pos ⟨j, rfl, hβ, hb⟩
        rw [if_pos ⟨hβ, hb⟩, this]; rfl
      · have : tbl dig f t o β (dig j 0) = 0 := by
          refine if_neg ?_
          rintro ⟨k, h1, h2, h3⟩
          rw [hinj k j h1 (Fin.ext (h2.trans hβ.symm))] at h3; exact hb h3
        rw [if_neg fun h => hb h.2, this]; rfl
    · rw [if_neg fun h => hβ h.1, if_neg fun h => hβ (congrArg Fin.val h), relu, max_eq_right]
      unfold tbl; split_ifs <;> norm_num

/-- Sign of a weight of layer 2. -/
def sg (o : Option (Fin l)) (k : ℕ) : ℤ := if bt o k = true then 1 else -1

/-- The comparison of bits: the sum reaches the number of ones of `k` only at `z = k`. -/
lemma compare {z k : ℕ} (hz : z < 2 ^ l) (hk : k < 2 ^ l) :
    relu (∑ o : Option (Fin l), sg o k * (if bt o z = true then 1 else 0)
      + (1 - ∑ o : Option (Fin l), if bt o k = true then 1 else 0)) = if z = k then 1 else 0 := by
  have hle : ∀ o : Option (Fin l), sg o k * (if bt o z = true then 1 else 0) ≤ if bt o k = true then 1 else 0 := by
    intro o; unfold sg; cases bt o z <;> cases bt o k <;> simp
  by_cases h : z = k
  · subst h
    have : ∑ o : Option (Fin l), sg o z * (if bt o z = true then 1 else 0)
        = ∑ o : Option (Fin l), if bt o z = true then (1 : ℤ) else 0 := by
      refine sum_congr rfl fun o _ => ?_
      unfold sg; cases bt o z <;> simp
    rw [this, if_pos rfl]; simp [relu]
  · rw [if_neg h, relu, max_eq_right]
    obtain ⟨o, ho⟩ : ∃ o : Option (Fin l), bt o z ≠ bt o k := by
      by_contra hc; push Not at hc; exact h (bt_inj hz hk hc)
    have hlt : sg o k * (if bt o z = true then 1 else 0) < if bt o k = true then 1 else 0 := by
      unfold sg; revert ho; cases bt o z <;> cases bt o k <;> simp
    have := sum_lt_sum (fun o _ => hle o) ⟨o, mem_univ o, hlt⟩
    linarith

/-- **Layer 2**: one ReLU per unit gives the one-hot digit. -/
lemma st_eq {dig : Fin m → Fin (s + 2) → Fin D} (hq : ∀ j, (dig j 1).val < q) (hD : D ≤ 2 ^ l)
    (f : Fin m → Fin m) (x : St v s D) (g : Fin v → Option (Fin m)) :
    st dig x (fun r => (g r).map f) = relu (∑ p : Option (Fin l) × Fin q, sg p.1 x.2.2.val * mid dig f (x.1, x.2.1, p) g
      + (1 - ∑ o : Option (Fin l), if bt o x.2.2.val = true then 1 else 0)) := by
  obtain ⟨r, t, k⟩ := x
  simp only [mid, st]
  cases hg : g r with
  | none =>
    simp only [Option.map_none, mul_zero, sum_const_zero, zero_add, relu]
    rw [max_eq_right]
    have h1 : (1 : ℤ) ≤ ∑ o : Option (Fin l), if bt o k.val = true then 1 else 0 := by
      calc (1 : ℤ) = if bt (none : Option (Fin l)) k.val = true then 1 else 0 := by simp [bt]
        _ ≤ _ := single_le_sum (f := fun o : Option (Fin l) => if bt o k.val = true then (1 : ℤ) else 0)
            (fun o _ => by positivity) (mem_univ none)
    linarith
  | some j =>
    simp only [Option.map_some]
    rw [Fintype.sum_prod_type]
    have e : ∀ o : Option (Fin l), ∑ β : Fin q, sg o k.val *
        (if (dig j 1).val = β.val ∧ bt o (dig (f j) t).val = true then (1 : ℤ) else 0)
        = sg o k.val * (if bt o (dig (f j) t).val = true then 1 else 0) := by
      intro o
      rw [Finset.sum_eq_single (⟨(dig j 1).val, hq j⟩ : Fin q)]
      · simp
      · intro β _ hβ; rw [if_neg]; · simp
        intro h; exact hβ (Fin.ext h.1.symm)
      · simp
    simp only [e]
    rw [compare ((Fin.is_lt _).trans_le hD) (k.isLt.trans_le hD)]
    simp only [Fin.ext_iff]

/-- **A step for any map `f` of the features is a network of depth 2** with weights at most 4. -/
theorem two_step {n : ℕ} {dig : Fin m → Fin (s + 2) → Fin D}
    (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k) (hq : ∀ j, (dig j 1).val < q) (hqD : q ≤ D)
    (hD : D ≤ 2 ^ l) (hl : l + 1 ≤ n) (e : St v s D ↪ Fin n) (e' : Md v s l q ↪ Fin n) (f : Fin m → Fin m) :
    Realized e (fun x (g : Fin v → Option (Fin m)) => st dig x g) 2 e (fun x g => st dig x (fun r => (g r).map f)) := by
  have h1 : Realized e (fun x (g : Fin v → Option (Fin m)) => st dig x g) 1 e' (fun y g => mid dig f y g) := by
    refine (realized_zero e _).step e' _ fun y => ?_
    refine ⟨fun z => ∑ α, tbl dig f y.2.1 y.2.2.1 y.2.2.2 α * z (y.1, 0, α)
      + z (y.1, 1, ⟨y.2.2.2.val, y.2.2.2.isLt.trans_le hqD⟩), -1, ?_, ?_, fun g => mid_eq hinj hqD f y g⟩
    · refine Fm.mono (K := 1 + 1) (by norm_num) (Fm.add ?_ (Fm.proj _))
      exact Fm.sum 1 (fun α : Fin D => ((y.1, 0, α) : St v s D)) (fun a b h => by simpa using h) _
        fun α => tbl_abs dig f _ _ _ α
    · simp only [abs_neg, abs_one]; exact_mod_cast (by omega : 1 ≤ n)
  refine h1.step e _ fun x => ?_
  refine ⟨fun z => ∑ p : Option (Fin l) × Fin q, sg p.1 x.2.2.val * z (x.1, x.2.1, p),
    1 - ∑ o : Option (Fin l), (if bt o x.2.2.val = true then 1 else 0), ?_, ?_, fun g => st_eq hq hD f x g⟩
  · refine Fm.mono (K := 1) (by norm_num) ?_
    exact Fm.sum 1 (fun p : Option (Fin l) × Fin q => ((x.1, x.2.1, p) : Md v s l q)) (fun a b h => by simpa using h) _
      fun p => by unfold sg; split_ifs <;> simp
  · have h2 : ∑ o : Option (Fin l), (if bt o x.2.2.val = true then (1 : ℤ) else 0) ≤ l + 1 := by
      calc _ ≤ ∑ _o : Option (Fin l), (1 : ℤ) := sum_le_sum fun o _ => by split_ifs <;> norm_num
        _ = _ := by simp
    have h3 : 0 ≤ ∑ o : Option (Fin l), (if bt o x.2.2.val = true then (1 : ℤ) else 0) := by positivity
    have h4 : ((l : ℤ) + 1) ≤ n := by exact_mod_cast hl
    rw [abs_le]; constructor <;> linarith

/-- **Any number of steps**: depth `2` per step. -/
theorem two_steps {n : ℕ} {dig : Fin m → Fin (s + 2) → Fin D}
    (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k) (hq : ∀ j, (dig j 1).val < q) (hqD : q ≤ D)
    (hD : D ≤ 2 ^ l) (hl : l + 1 ≤ n) (e : St v s D ↪ Fin n) (e' : Md v s l q ↪ Fin n) :
    ∀ fs : List (Fin m → Fin m), ∃ N : Net (2 * fs.length) n, N.Small ∧ ∀ g : Fin v → Option (Fin m),
      N.eval (pad e fun x => st dig x g) = pad e fun x => st dig x fun r => (g r).map fun j => fs.foldl (fun x f => f x) j := by
  intro fs
  induction fs with
  | nil => exact ⟨fun z => z.1.elim0, fun l => l.elim0, fun g => by simp [Net.eval]⟩
  | cons f fs ih =>
    obtain ⟨N₂, h2, he⟩ := ih
    obtain ⟨N₁, h1, he1⟩ := two_step hinj hq hqD hD hl e e' f
    obtain ⟨N, hN, hev⟩ := net_append N₁ h1 _ N₂ h2
    have hlen : 2 + 2 * fs.length = 2 * (f :: fs).length := by simp; ring
    rw [← hlen]
    refine ⟨N, hN, fun g => ?_⟩
    rw [hev, he1, he]
    simp [Option.map_map, Function.comp_def]
end SuperGap.Depth
