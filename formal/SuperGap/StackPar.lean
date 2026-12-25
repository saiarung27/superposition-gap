import SuperGap.SharpNeg
import SuperGap.Final
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Stacking, part 1: networks side by side and one after the other

* `Rz.par`: finitely many small networks with the same input run side by side.
* `net_append`: two small networks of the same width run one after the other.
-/

lemma eval_nonneg' {D n : ℕ} (N : Net (D + 1) n) (z : Fin n → ℤ) (i : Fin n) : 0 ≤ N.eval z i :=
  net_eval_nonneg (Nat.succ_pos D) N z i

section Par
variable {I V₀ : Type} [Fintype V₀] {J : Type} [Fintype J] {n₁ n : ℕ}

/-- All neurons of all the networks, after their last layer. -/
lemma par_all (e₁ : V₀ ↪ Fin n₁) (e₀ : V₀ ↪ Fin n) (y₀ : V₀ → I → ℤ) (h1 : n₁ ≤ n)
    (hw : Fintype.card J * n₁ ≤ n) :
    ∀ (D : ℕ) (N : J → Net (D + 1) n₁), (∀ j, (N j).Small) →
      Rz e₀ y₀ (D + 1) (fun (z : J × Fin n₁) x => (N z.1).eval (pad e₁ fun v => y₀ v x) z.2) := by
  have hc : Fintype.card (J × Fin n₁) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hw
  have hb : ∀ b : ℤ, |b| ≤ (n₁ : ℤ) → |b| ≤ (n : ℤ) := fun b h => h.trans (by exact_mod_cast h1)
  intro D
  induction D with
  | zero =>
    intro N hN
    refine (Rz.zero e₀ y₀).step _ hc fun ⟨j, i⟩ => ?_
    refine ⟨fun z => ∑ v, N j (Fin.last 0, i, some (e₁ v)) * z v, N j (Fin.last 0, i, none),
      ⟨_, fun v => by exact_mod_cast (hN j (Fin.last 0) i).1 (e₁ v), fun z => rfl⟩,
      hb _ (hN j (Fin.last 0) i).2, fun x => ?_⟩
    simp only [eval_snoc, layer]
    congr 2
    have e : Net.eval (fun p : Fin 0 × Fin n₁ × Option (Fin n₁) => N j (p.1.castSucc, p.2))
        (pad e₁ fun v => y₀ v x) = pad e₁ fun v => y₀ v x := by simp [Net.eval]
    rw [e]; symm
    refine Fintype.sum_of_injective e₁ e₁.injective _ _ (fun k hk => ?_) fun v => ?_
    · unfold pad; rw [Function.extend_apply' _ _ _ (by simpa using hk)]; simp
    · rw [pad_apply]
  | succ D ih =>
    intro N hN
    have hN' : ∀ j, Net.Small (fun p : Fin (D + 1) × Fin n₁ × Option (Fin n₁) =>
        N j (p.1.castSucc, p.2)) := fun j l i => hN j l.castSucc i
    refine (ih _ hN').step _ hc fun ⟨j, i⟩ => ?_
    refine ⟨fun z => ∑ k, N j (Fin.last (D + 1), i, some k) * z (j, k),
      N j (Fin.last (D + 1), i, none),
      Fm.sum 4 (fun k => (j, k)) (fun a b h => by simpa using h) _
        fun k => by exact_mod_cast (hN j (Fin.last (D + 1)) i).1 k,
      hb _ (hN j (Fin.last (D + 1)) i).2, fun x => ?_⟩
    simp only [eval_snoc (N j), layer]

/-- Networks with a common input run side by side (one extra layer collects the outputs). -/
theorem Rz.par {V : Type} [Fintype V] {D : ℕ} (e₁ : V₀ ↪ Fin n₁) (e₀ : V₀ ↪ Fin n)
    (y₀ : V₀ → I → ℤ) (Y : J → V → I → ℤ)
    (h : ∀ j, Rz e₁ y₀ (D + 1) (Y j)) (h1 : n₁ ≤ n) (hw : Fintype.card J * n₁ ≤ n)
    (hV : Fintype.card V ≤ n₁) :
    Rz e₀ y₀ (D + 2) (fun (z : J × V) x => Y z.1 z.2 x) := by
  choose e N hN hev using h
  refine (par_all e₁ e₀ y₀ h1 hw D N hN).step _ ?_ fun ⟨j, v⟩ => ?_
  · rw [Fintype.card_prod]; exact (Nat.mul_le_mul_left _ hV).trans hw
  · have : (fun x => Y j v x) = fun x => (N j).eval (pad e₁ fun v => y₀ v x) (e j v) := by
      funext x; rw [hev j x, pad_apply]
    simp only
    rw [this]
    exact Nrn.keep (fun (z : J × Fin n₁) x => (N z.1).eval (pad e₁ fun v => y₀ v x) z.2) (j, e j v)
      fun x => eval_nonneg' _ _ _
end Par

/-- Two networks of the same width, one after the other. -/
theorem net_append {n D₁ : ℕ} (N₁ : Net D₁ n) (h₁ : N₁.Small) :
    ∀ (D₂ : ℕ) (N₂ : Net D₂ n), N₂.Small →
      ∃ N : Net (D₁ + D₂) n, N.Small ∧ ∀ z, N.eval z = N₂.eval (N₁.eval z) := by
  intro D₂
  induction D₂ with
  | zero => intro N₂ _; exact ⟨N₁, h₁, fun z => by simp [Net.eval]⟩
  | succ D ih =>
    intro N₂ h₂
    obtain ⟨N, hN, he⟩ := ih (fun p => N₂ (p.1.castSucc, p.2)) fun l i => h₂ l.castSucc i
    let N' : Net (D₁ + D + 1) n := fun p => Fin.lastCases (motive := fun _ => ℤ)
      (N₂ (Fin.last D, p.2)) (fun l => N (l, p.2)) p.1
    have a1 : ∀ q, N' (Fin.last (D₁ + D), q) = N₂ (Fin.last D, q) := fun q =>
      Fin.lastCases_last (motive := fun _ => ℤ)
    have a2 : ∀ (l : Fin (D₁ + D)) q, N' (l.castSucc, q) = N (l, q) := fun l q =>
      Fin.lastCases_castSucc (motive := fun _ => ℤ) l
    refine ⟨N', fun l i => ?_, fun z => ?_⟩
    · refine Fin.lastCases (motive := fun l => (∀ j, |N' (l, i, some j)| ≤ 4) ∧
        |N' (l, i, none)| ≤ (n : ℤ)) ?_ (fun l => ?_) l
      · simp only [a1]; exact h₂ (Fin.last D) i
      · simp only [a2]; exact hN l i
    · rw [eval_snoc N₂]
      have : N'.eval z = _ := eval_snoc N' z
      rw [this]
      have e1 : (fun p : Fin (D₁ + D) × Fin n × Option (Fin n) => N' (p.1.castSucc, p.2)) = N := by
        funext p; exact a2 p.1 p.2
      rw [e1, he z]
      simp only [a1]

end SuperGap
