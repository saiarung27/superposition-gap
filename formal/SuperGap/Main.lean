import SuperGap.Random
import SuperGap.Lower
import SuperGap.Dict
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Binary digits of a position. -/
def digits {q : ℕ} (l : ℕ) (p : Fin q) (j : Fin l) : Bool := Nat.testBit p j

lemma digits_inj {q l : ℕ} (h : q ≤ 2 ^ l) : Function.Injective (digits l : Fin q → Fin l → Bool) := by
  intro a b hab
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < l
  · exact congrFun hab ⟨i, hi⟩
  · have hp : 2 ^ l ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.2 (h.trans hp)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.2 (h.trans hp))]

/-- Residue class of a position modulo `G`. -/
def clsMod {q G : ℕ} (hG : 0 < G) (p : Fin q) : Fin G := ⟨p % G, Nat.mod_lt _ hG⟩

lemma clsMod_card {q G f : ℕ} (hG : 0 < G) (hq : q = G * f) (g : Fin G) :
    (univ.filter fun p : Fin q => clsMod hG p = g).card = f := by
  subst hq
  have hb : ∀ i : Fin f, (g : ℕ) + G * i < G * f := by
    intro i
    calc (g : ℕ) + G * i < G + G * i := by have := g.2; omega
      _ = G * (i + 1) := by ring
      _ ≤ G * f := Nat.mul_le_mul_left _ i.2
  have e : (univ.filter fun p : Fin (G * f) => clsMod hG p = g)
      = (univ : Finset (Fin f)).image fun i : Fin f => (⟨g + G * i, hb i⟩ : Fin (G * f)) := by
    ext p
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, hp⟩
      have hp' : (p : ℕ) % G = g := congrArg Fin.val hp
      refine ⟨⟨p / G, Nat.div_lt_of_lt_mul p.2⟩, mem_univ _, Fin.ext ?_⟩
      simp only; rw [← hp']; exact Nat.mod_add_div _ _
    · rintro ⟨i, -, rfl⟩
      refine ⟨mem_univ _, Fin.ext ?_⟩; simp [clsMod, Nat.mod_eq_of_lt g.2]
  rw [e, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j h
  simp only [Fin.mk.injEq] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hG (by omega))

open Classical in
/-- **Theorem 2(a), correctness, for almost all random block codes.**
`m` features, `w = 6 + r` blocks of size `q = G f` with `2m ≤ q G`. Outside a set of codes of relative
size at most `m³(2/q)^w + 1/m²`, the following holds. For every permutation `π` and every output
block code `P'` there is an instance `C` of the network formulas, on the input code `P`, whose output is
the sum of the output codes of the images of the active features, for all sets of at most two features. -/
theorem random_codes {m q G f r l : ℕ} (hm : 2 ≤ m) (hG : 0 < G) (hf : 0 < f) (hq : q = G * f)
    (hN : 2 * m ≤ q * G) (hl : q ≤ 2 ^ l) :
    ∃ Bad : Finset (Code (Fin m) q r),
      (Bad.card : ℝ) ≤ ((m : ℝ) ^ 3 * (2 / q) ^ (6 + r) + 1 / (m : ℝ) ^ 2) * Fintype.card (Code (Fin m) q r) ∧
      ∀ P ∉ Bad, ∀ (w' q' l' : ℕ) (_ : q' ≤ 2 ^ l') (P' : Fin m → Fin w' → Fin q') (π : Equiv.Perm (Fin m)),
        ∃ C : Setup (Fin m) (Blk r) (Fin l) (Fin w' × Fin l') q G 3, C.P = P ∧
          ∀ S : Finset (Fin m), S.card ≤ 2 → ∀ b p,
            ∑ γ, relu (∑ j, (if digits l' p j then C.lam S γ (b, j) else -C.lam S γ (b, j))
              - ∑ j, bi (digits l' p j) + C.eps S γ) = inp P' (S.map π.toEmbedding) b p := by
  have hq0 : 0 < q := by rw [hq]; exact Nat.mul_pos hG hf
  let cls : Fin q → Fin G := clsMod hG
  refine ⟨(univ.filter fun P => ¬ GoodP1 P) ∪ univ.filter fun P => ¬ GoodP2 cls P, ?_, ?_⟩
  · have h1 := p1_fails (κ := Fin m) (q := q) (r := r) hq0
    have h2 := p2_fails (κ := Fin m) (r := r) cls f hq hq0 (clsMod_card hG hq) (by simpa using hm) (by simpa using hN)
    simp only [Fintype.card_fin] at h1 h2
    have h3 : (((univ.filter fun P : Code (Fin m) q r => ¬ GoodP1 P) ∪ univ.filter fun P => ¬ GoodP2 cls P).card : ℝ)
        ≤ ((univ.filter fun P : Code (Fin m) q r => ¬ GoodP1 P).card : ℝ)
          + ((univ.filter fun P : Code (Fin m) q r => ¬ GoodP2 cls P).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    rw [add_mul]; linarith
  · intro P hP w' q' l' hl' P' π
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hP
    obtain ⟨g1, θ, hθ⟩ := hP
    let C : Setup (Fin m) (Blk r) (Fin l) (Fin w' × Fin l') q G 3 :=
      { P := P, b₁ := fun t => .inl (t, false), b₂ := fun t => .inl (t, true), ne := by simp
        b₀ := .inl (0, false), cls := cls, dig := digits l, dig_inj := digits_inj hl, θ := θ
        Λ := fun k z => digits l' (P' (π k) z.1) z.2, p1 := g1
        p2 := by
          intro k k' h1 h2 h3
          apply hθ
          simp only [cell, Prod.mk.injEq]
          rw [← h1]; exact ⟨rfl, h2, h3⟩ }
    refine ⟨C, rfl, fun S hS b p => ?_⟩
    rw [C.write_out (fun k => P' (π k)) (digits l') (digits_inj hl') (fun _ _ _ => rfl) S hS b p]
    rw [inp, inp, sum_map]; rfl

/-- Consistency check: the hypotheses can be met (`m = 4`, `q = 4`, `G = 2`). -/
example := random_codes (m := 4) (q := 4) (G := 2) (f := 2) (r := 1) (l := 2) (by norm_num) (by norm_num)
  (by norm_num) rfl (by norm_num) (by norm_num)
end SuperGap
