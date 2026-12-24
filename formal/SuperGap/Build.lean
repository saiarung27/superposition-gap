import SuperGap.Circuit
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

lemma relu_nonneg (z : ℤ) : 0 ≤ relu z := le_max_right _ _
lemma relu_of {z : ℤ} (h : 0 ≤ z) : relu z = z := max_eq_left h

lemma carry {I V : Type*} [Fintype V] {n : ℕ} (y : V → I → ℤ) (v : V) (h : ∀ x, 0 ≤ y v x) :
    ∃ (F : (V → ℤ) → ℤ) (b : ℤ), Fm 4 F ∧ |b| ≤ n ∧ ∀ x, y v x = relu (F (fun v => y v x) + b) :=
  ⟨fun z => z v, 0, (Fm.proj v).mono (by norm_num), by simp, fun x => by rw [add_zero, relu_of (h x)]⟩

namespace Setup
variable {κ β δ ζ : Type} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
  [Fintype ζ] {q G τ : ℕ} (C : Setup κ β δ ζ q G τ)

abbrev Inp (κ : Type) := {S : Finset κ // S.card ≤ 2}
abbrev Ix (τ : ℕ) := Fin τ × Bool × Bool
abbrev Ent (β δ ζ : Type) := Option ((β × δ) ⊕ ζ)

/-- `f` for `true`, `s` for `false`. -/
def vec (a : Bool) (S : Finset κ) (b : β) (p : Fin q) : ℤ := if a then ff (inp C.P S b) p else ss (inp C.P S b) p

lemma vec_nonneg (a : Bool) (S : Inp κ) (b p) : 0 ≤ C.vec a S.1 b p := by
  obtain ⟨F, E, O, hF, hE, -⟩ := step_one C.P S.1 S.2
  cases a
  · simp only [vec, Bool.false_eq_true, if_false, hE, oh]; split_ifs <;> simp
  · simp only [vec, if_true]; exact relu_nonneg _

lemma inp_nonneg (S : Finset κ) (b p) : 0 ≤ inp C.P S b p := sum_nonneg fun _ _ => by split_ifs <;> simp

lemma sel_nonneg (a : Bool) (x : Fin q → ℤ) (p) : 0 ≤ sel a x p := by
  cases a <;> exact relu_nonneg _

def term (S : Finset κ) (γ : Ix τ) (e : Ent β δ ζ) (g : Fin G) : ℤ :=
  relu (∑ p, C.T γ.1 e p g * sel γ.2.1 (inp C.P S (C.b₁ γ.1)) p
    + ∑ p ∈ univ.filter (fun p => C.cls p = g), sel γ.2.2 (inp C.P S (C.b₂ γ.1)) p - 1)

lemma rd_eq (S : Finset κ) (γ : Ix τ) (e) : C.rd S γ e = ∑ g, C.term S γ e g := rfl
lemma rd_nonneg (S : Finset κ) (γ : Ix τ) (e) : 0 ≤ C.rd S γ e := by
  rw [rd_eq]; exact sum_nonneg fun _ _ => relu_nonneg _

def dsum (a : Bool) (S : Finset κ) (b : β) (j : δ) : ℤ := ∑ p, bi (C.dig p j) * C.vec a S b p
def vv (a : Bool) (S : Finset κ) : ℤ := ∑ p, C.vec a S C.b₀ p
def mu (a : Bool) (S : Finset κ) (γ : Ix τ) (b : β) : ℤ := if a then C.muF S γ b else C.muS S γ b

lemma mu_eq (a : Bool) (S : Finset κ) (γ : Ix τ) (b : β) :
    C.mu a S γ b = relu (C.vv a S - ∑ j, (relu (C.rd S γ (some (.inl (b, j))) - C.dsum a S b j)
      + relu (C.dsum a S b j - C.rd S γ (some (.inl (b, j)))))) := by
  cases a <;> rfl

lemma mu_nonneg (a S γ b) : 0 ≤ C.mu a S γ b := by rw [mu_eq]; exact relu_nonneg _

def cM (γ : Ix τ) (a : Bool) (b : β) : ℤ :=
  if b = C.b₁ γ.1 then (if a = γ.2.1 then 1 else 0) else if b = C.b₂ γ.1 then (if a = γ.2.2 then 1 else 0) else 1
def cR (γ : Ix τ) (b : β) : ℤ := if b = C.b₁ γ.1 then 0 else if b = C.b₂ γ.1 then 0 else -1

lemma hh_eq (S : Finset κ) (γ : Ix τ) (b : β) :
    C.hh S γ b = C.cM γ true b * C.mu true S γ b + C.cM γ false b * C.mu false S γ b
      + C.cR γ b * relu (C.mu true S γ b + C.mu false S γ b - 1) := by
  obtain ⟨t, a, a'⟩ := γ
  simp only [hh, cM, cR, mu, if_true, Bool.false_eq_true, if_false]
  split_ifs <;> simp_all <;> ring

variable {n : ℕ}
def y0 (z : β × Fin q) (S : Inp κ) : ℤ := inp C.P S.1 z.1 z.2
def y1 : (β × Fin q) ⊕ (β × Fin q) → Inp κ → ℤ
  | .inl z, S => uu (inp C.P S.1 z.1) z.2
  | .inr z, S => inp C.P S.1 z.1 z.2
def y2 : (β × Fin q) ⊕ (β × Fin q) → Inp κ → ℤ
  | .inl z, S => ff (inp C.P S.1 z.1) z.2
  | .inr z, S => inp C.P S.1 z.1 z.2
def y3 : (Bool × β × Fin q) ⊕ (β × Fin q) → Inp κ → ℤ
  | .inl (a, b, p), S => sel a (inp C.P S.1 b) p
  | .inr (b, p), S => ss (inp C.P S.1 b) p
def y4 : (Ix τ × Ent β δ ζ × Fin G) ⊕ (Bool × β × Fin q) → Inp κ → ℤ
  | .inl (γ, e, g), S => C.term S.1 γ e g
  | .inr (a, b, p), S => C.vec a S.1 b p
def y5 : (Ix τ × Ent β δ ζ) ⊕ ((Bool × β × δ) ⊕ Bool) → Inp κ → ℤ
  | .inl (γ, e), S => C.rd S.1 γ e
  | .inr (.inl (a, b, j)), S => C.dsum a S.1 b j
  | .inr (.inr a), S => C.vv a S.1
def y6 : (Bool × Ix τ × β × δ × Bool) ⊕ ((Ix τ × Option ζ) ⊕ Bool) → Inp κ → ℤ
  | .inl (a, γ, b, j, true), S => relu (C.rd S.1 γ (some (.inl (b, j))) - C.dsum a S.1 b j)
  | .inl (a, γ, b, j, false), S => relu (C.dsum a S.1 b j - C.rd S.1 γ (some (.inl (b, j))))
  | .inr (.inl (γ, z)), S => C.rd S.1 γ (z.map .inr)
  | .inr (.inr a), S => C.vv a S.1
def y7 : (Bool × Ix τ × β) ⊕ (Ix τ × Option ζ) → Inp κ → ℤ
  | .inl (a, γ, b), S => C.mu a S.1 γ b
  | .inr (γ, z), S => C.rd S.1 γ (z.map .inr)
def y8 : (Ix τ × β) ⊕ ((Bool × Ix τ × β) ⊕ (Ix τ × Option ζ)) → Inp κ → ℤ
  | .inl (γ, b), S => relu (C.mu true S.1 γ b + C.mu false S.1 γ b - 1)
  | .inr (.inl (a, γ, b)), S => C.mu a S.1 γ b
  | .inr (.inr (γ, z)), S => C.rd S.1 γ (z.map .inr)
def y9 : Ix τ ⊕ (Ix τ × ζ) → Inp κ → ℤ
  | .inl γ, S => C.eps S.1 γ
  | .inr (γ, z), S => C.lam S.1 γ z

lemma vv_nonneg (a) (S : Inp κ) : 0 ≤ C.vv a S.1 := sum_nonneg fun p _ => C.vec_nonneg a S _ p
lemma dsum_nonneg (a) (S : Inp κ) (b j) : 0 ≤ C.dsum a S.1 b j :=
  sum_nonneg fun p _ => mul_nonneg (by cases C.dig p j <;> simp) (C.vec_nonneg a S b p)

/-- Layers 1 to 9, from the input code to the accepted indices and the words read there. -/
theorem realize9 (hn : 1 ≤ n) (hβ : Fintype.card β ≤ n) (e₀ : β × Fin q ↪ Fin n)
    (e1 : (β × Fin q) ⊕ (β × Fin q) ↪ Fin n) (e3 : (Bool × β × Fin q) ⊕ (β × Fin q) ↪ Fin n)
    (e4 : (Ix τ × Ent β δ ζ × Fin G) ⊕ (Bool × β × Fin q) ↪ Fin n)
    (e5 : (Ix τ × Ent β δ ζ) ⊕ ((Bool × β × δ) ⊕ Bool) ↪ Fin n)
    (e6 : (Bool × Ix τ × β × δ × Bool) ⊕ ((Ix τ × Option ζ) ⊕ Bool) ↪ Fin n)
    (e7 : (Bool × Ix τ × β) ⊕ (Ix τ × Option ζ) ↪ Fin n)
    (e8 : (Ix τ × β) ⊕ ((Bool × Ix τ × β) ⊕ (Ix τ × Option ζ)) ↪ Fin n)
    (e9 : Ix τ ⊕ (Ix τ × ζ) ↪ Fin n) :
    Realized e₀ C.y0 9 e9 C.y9 := by
  have b1 : |(-1 : ℤ)| ≤ n := by simpa using hn
  have r1 : Realized e₀ C.y0 1 e1 C.y1 := by
    refine (realized_zero e₀ C.y0).step e1 _ ?_
    rintro (z | z)
    · exact ⟨fun x => x z, -1, (Fm.proj z).mono (by norm_num), b1, fun S => rfl⟩
    · exact carry C.y0 z fun S => C.inp_nonneg _ _ _
  have r2 : Realized e₀ C.y0 2 e1 C.y2 := by
    refine r1.step e1 _ ?_
    rintro (⟨b, p⟩ | z)
    · refine ⟨fun x => x (.inr (b, p)) - x (.inl (b, p)) - ∑ p', (if p' < p then 1 else 0) * x (.inr (b, p')), 0,
        (((Fm.proj _).sub (Fm.proj _)).sub (Fm.sum 1 (fun p' => Sum.inr (b, p')) (fun _ _ h => by simpa using h)
          _ fun p' => by split_ifs <;> simp)).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [y2, y1, ff, add_zero, ite_mul, one_mul, zero_mul, ← sum_filter]
    · exact carry C.y1 (.inr z) fun S => C.inp_nonneg _ _ _
  have r3 : Realized e₀ C.y0 3 e3 C.y3 := by
    refine r2.step e3 _ ?_
    rintro (⟨a, b, p⟩ | ⟨b, p⟩)
    · cases a
      · refine ⟨fun x => x (.inr (b, p)) - x (.inl (b, p)) - x (.inl (b, p)), 0,
          (((Fm.proj _).sub (Fm.proj _)).sub (Fm.proj _)).mono (by norm_num), by simp, fun S => ?_⟩
        simp only [y3, y2, sel, so, ss, add_zero]; rfl
      · exact carry C.y2 (.inl (b, p)) fun S => relu_nonneg _
    · refine ⟨fun x => x (.inr (b, p)) - x (.inl (b, p)), 0, ((Fm.proj _).sub (Fm.proj _)).mono (by norm_num),
        by simp, fun S => ?_⟩
      have := C.vec_nonneg false S b p
      simp only [vec, Bool.false_eq_true, if_false] at this
      simp only [y3, y2, add_zero]; rw [← relu_of this]; rfl
  have r4 : Realized e₀ C.y0 4 e4 C.y4 := by
    refine r3.step e4 _ ?_
    rintro (⟨γ, e, g⟩ | ⟨a, b, p⟩)
    · refine ⟨fun x => ∑ p, C.T γ.1 e p g * x (.inl (γ.2.1, C.b₁ γ.1, p))
          + ∑ p, (if C.cls p = g then 1 else 0) * x (.inl (γ.2.2, C.b₂ γ.1, p)), -1,
        ((Fm.sum 1 (fun p => Sum.inl (γ.2.1, C.b₁ γ.1, p)) (fun _ _ h => by simpa using h) _ fun p => by
          rcases C.T_bit γ.1 e p g with h | h <;> simp [h]).add
          (Fm.sum 1 (fun p => Sum.inl (γ.2.2, C.b₂ γ.1, p)) (fun _ _ h => by simpa using h) _ fun p => by
            split_ifs <;> simp)).mono (by norm_num), b1, fun S => ?_⟩
      simp only [y4, y3, term, ite_mul, one_mul, zero_mul, ← sum_filter]; rfl
    · cases a
      · exact carry C.y3 (.inr (b, p)) fun S => C.vec_nonneg false S b p
      · exact carry C.y3 (.inl (true, b, p)) fun S => relu_nonneg _
  have r5 : Realized e₀ C.y0 5 e5 C.y5 := by
    refine r4.step e5 _ ?_
    rintro (⟨γ, e⟩ | ⟨a, b, j⟩ | a)
    · refine ⟨fun x => ∑ g, 1 * x (.inl (γ, e, g)), 0, (Fm.sum 1 (fun g => Sum.inl (γ, e, g))
        (fun _ _ h => by simpa using h) _ fun p => by simp).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [y5, y4, one_mul, add_zero, ← rd_eq]; rw [relu_of (C.rd_nonneg _ _ _)]
    · refine ⟨fun x => ∑ p, bi (C.dig p j) * x (.inr (a, b, p)), 0, (Fm.sum 1 (fun p => Sum.inr (a, b, p))
        (fun _ _ h => by simpa using h) _ fun p => by cases C.dig p j <;> simp).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [y5, y4, add_zero]; exact (relu_of (C.dsum_nonneg a S b j)).symm
    · refine ⟨fun x => ∑ p, 1 * x (.inr (a, C.b₀, p)), 0, (Fm.sum 1 (fun p => Sum.inr (a, C.b₀, p))
        (fun _ _ h => by simpa using h) _ fun p => by simp).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [y5, y4, add_zero, one_mul]; exact (relu_of (C.vv_nonneg a S)).symm
  have r6 : Realized e₀ C.y0 6 e6 C.y6 := by
    refine r5.step e6 _ ?_
    rintro (⟨a, γ, b, j, s⟩ | ⟨γ, z⟩ | a)
    · cases s
      · exact ⟨fun x => x (.inr (.inl (a, b, j))) - x (.inl (γ, some (.inl (b, j)))), 0,
          ((Fm.proj _).sub (Fm.proj _)).mono (by norm_num), by simp, fun S => by rw [add_zero]; rfl⟩
      · exact ⟨fun x => x (.inl (γ, some (.inl (b, j)))) - x (.inr (.inl (a, b, j))), 0,
          ((Fm.proj _).sub (Fm.proj _)).mono (by norm_num), by simp, fun S => by rw [add_zero]; rfl⟩
    · exact carry C.y5 (.inl (γ, z.map .inr)) fun S => C.rd_nonneg _ _ _
    · exact carry C.y5 (.inr (.inr a)) fun S => C.vv_nonneg a S
  have r7 : Realized e₀ C.y0 7 e7 C.y7 := by
    refine r6.step e7 _ ?_
    rintro (⟨a, γ, b⟩ | ⟨γ, z⟩)
    · refine ⟨fun x => x (.inr (.inr a)) - ∑ i : δ × Bool, 1 * x (.inl (a, γ, b, i.1, i.2)), 0,
        ((Fm.proj _).sub (Fm.sum 1 (fun i : δ × Bool => Sum.inl (a, γ, b, i.1, i.2))
          (fun i i' h => by simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2)
          _ fun p => by simp)).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, one_mul, add_zero]
      exact C.mu_eq a S.1 γ b
    · exact carry C.y6 (.inr (.inl (γ, z))) fun S => C.rd_nonneg _ _ _
  have r8 : Realized e₀ C.y0 8 e8 C.y8 := by
    refine r7.step e8 _ ?_
    rintro (⟨γ, b⟩ | ⟨a, γ, b⟩ | ⟨γ, z⟩)
    · exact ⟨fun x => x (.inl (true, γ, b)) + x (.inl (false, γ, b)), -1,
        ((Fm.proj _).add (Fm.proj _)).mono (by norm_num), b1, fun S => rfl⟩
    · exact carry C.y7 (.inl (a, γ, b)) fun S => C.mu_nonneg _ _ _ _
    · exact carry C.y7 (.inr (γ, z)) fun S => C.rd_nonneg _ _ _
  refine r8.step e9 _ ?_
  rintro (γ | ⟨γ, z⟩)
  · refine ⟨fun x => x (.inr (.inr (γ, none))) + (∑ i : Bool × β, C.cM γ i.1 i.2 * x (.inr (.inl (i.1, γ, i.2)))
        + ∑ b, C.cR γ b * x (.inl (γ, b))), -(Fintype.card β : ℤ),
      ((Fm.proj _).add ((Fm.sum 1 (fun i : Bool × β => Sum.inr (Sum.inl (i.1, γ, i.2)))
          (fun i i' h => by simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2)
          _ fun i => by simp only [cM]; split_ifs <;> simp).add
        (Fm.sum 1 (fun b => Sum.inl (γ, b)) (fun _ _ h => by simpa using h) _ fun b => by
          simp only [cR]; split_ifs <;> simp))).mono (by norm_num),
      by rw [abs_neg, Nat.abs_cast]; exact_mod_cast hβ, fun S => ?_⟩
    simp only [y9, eps, y8, Fintype.sum_prod_type, Fintype.sum_bool, Option.map_none, hh_eq, sum_add_distrib]
    rfl
  · exact carry C.y8 (.inr (.inr (γ, some z))) fun S => C.rd_nonneg _ _ _

variable {β' δ' : Type} [Fintype β'] [DecidableEq β'] [Fintype δ'] [DecidableEq δ'] {q' : ℕ}

/-- The complete network of Theorem 2(a): depth 11, any width `n` that holds every layer, small parameters. -/
theorem realize (C : Setup κ β δ (β' × δ') q G τ) (P' : κ → β' → Fin q') (dig' : Fin q' → δ' → Bool)
    (hd : Function.Injective dig') (hΛ : ∀ k b j, C.Λ k (b, j) = dig' (P' k b) j)
    (hδ : Fintype.card δ' ≤ n)
    (h9 : Realized (n := n) e₀ C.y0 9 e9 C.y9) (e10 : Ix τ × β' × Fin q' ↪ Fin n) (e11 : β' × Fin q' ↪ Fin n) :
    Realized e₀ C.y0 11 e11 fun z S => inp P' S.1 z.1 z.2 := by
  let y10 : Ix τ × β' × Fin q' → Inp κ → ℤ := fun z S =>
    relu (∑ j, (if dig' z.2.2 j then C.lam S.1 z.1 (z.2.1, j) else -C.lam S.1 z.1 (z.2.1, j))
      - ∑ j, bi (dig' z.2.2 j) + C.eps S.1 z.1)
  have r10 : Realized e₀ C.y0 10 e10 y10 := by
    refine h9.step e10 _ ?_
    rintro ⟨γ, b, p⟩
    refine ⟨fun x => ∑ j, (if dig' p j then 1 else -1) * x (.inr (γ, b, j)) + x (.inl γ), -∑ j, bi (dig' p j),
      ((Fm.sum 1 (fun j => Sum.inr (γ, b, j)) (fun _ _ h => by simpa using h) _ fun j => by split_ifs <;> simp).add
        (Fm.proj _)).mono (by norm_num), ?_, fun S => ?_⟩
    · rw [abs_neg, abs_of_nonneg (sum_nonneg fun j _ => by cases dig' p j <;> simp)]
      calc ∑ j, bi (dig' p j) ≤ ∑ _j : δ', (1 : ℤ) := sum_le_sum fun j _ => by cases dig' p j <;> simp
        _ ≤ n := by simpa using hδ
    · simp only [y10, y9, ite_mul, one_mul, neg_mul]; congr 1; ring
  refine r10.step e11 _ ?_
  rintro ⟨b, p⟩
  refine ⟨fun x => ∑ γ, 1 * x (γ, b, p), 0, (Fm.sum 1 (fun γ => (γ, b, p)) (fun _ _ h => by simpa using h) _
    fun p => by simp).mono (by norm_num), by simp, fun S => ?_⟩
  simp only [one_mul, add_zero]
  rw [show ∑ γ, y10 (γ, b, p) S = inp P' S.1 b p from C.write_out P' dig' hd hΛ S.1 S.2 b p]
  exact (relu_of (sum_nonneg fun _ _ => by split_ifs <;> simp)).symm
end Setup
end SuperGap
