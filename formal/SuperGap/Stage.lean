import SuperGap.Build
import SuperGap.Hash
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The values `y` are computed at depth `D` by a network of width `n` with small parameters, for some
placement on the neurons. -/
def Rz {I V₀ V : Type*} {n : ℕ} (e₀ : V₀ ↪ Fin n) (y₀ : V₀ → I → ℤ) (D : ℕ) (y : V → I → ℤ) : Prop :=
  ∃ e : V ↪ Fin n, Realized e₀ y₀ D e y

/-- `y'` is a legal neuron on top of the values `y`. -/
def Nrn {I V : Type*} [Fintype V] (n : ℕ) (y : V → I → ℤ) (y' : I → ℤ) : Prop :=
  ∃ (F : (V → ℤ) → ℤ) (b : ℤ), Fm 4 F ∧ |b| ≤ n ∧ ∀ x, y' x = relu (F (fun v => y v x) + b)

variable {I V₀ : Type} {n : ℕ} {e₀ : V₀ ↪ Fin n} {y₀ : V₀ → I → ℤ} {D : ℕ}

lemma Rz.zero (e₀ : V₀ ↪ Fin n) (y₀ : V₀ → I → ℤ) : Rz e₀ y₀ 0 y₀ := ⟨e₀, realized_zero e₀ y₀⟩

lemma Rz.step {V V' : Type} [Fintype V] [Fintype V'] {y : V → I → ℤ} (h : Rz e₀ y₀ D y) (y' : V' → I → ℤ)
    (hc : Fintype.card V' ≤ n) (hy : ∀ v', Nrn n y (y' v')) : Rz e₀ y₀ (D + 1) y' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e'⟩ : Nonempty (V' ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  exact ⟨e', he.step e' y' hy⟩

lemma Rz.finish {V V' : Type} [Fintype V] {y : V → I → ℤ} (h : Rz e₀ y₀ D y) (y' : V' → I → ℤ)
    (e' : V' ↪ Fin n) (hy : ∀ v', Nrn n y (y' v')) : Realized e₀ y₀ (D + 1) e' y' := by
  obtain ⟨e, he⟩ := h; exact he.step e' y' hy

lemma Nrn.keep {V : Type} [Fintype V] (y : V → I → ℤ) (v : V) (h : ∀ x, 0 ≤ y v x) : Nrn n y (y v) := carry y v h

lemma bi_nonneg (b : Bool) : 0 ≤ bi b := by cases b <;> simp
lemma relu_bi (b : Bool) : relu (bi b) = bi b := relu_of (bi_nonneg b)

/-! ### Table lookup (Lemma 5) as three layers -/

/-- `J` lookups in parallel in one table with address `Fin (A + B)`, while other values are carried. -/
theorem tableStage {V Vc J W : Type} [Fintype V] [Fintype Vc] [Fintype J] [Fintype W] {A B : ℕ}
    {y : V → I → ℤ} (h : Rz e₀ y₀ D y) (T : (Fin (A + B) → Bool) → W → Bool)
    (px : J → Fin (A + B) → V) (hpx : ∀ j, Function.Injective (px j)) (pv : J → V) (pc : Vc → V)
    (x : J → I → Fin (A + B) → Bool) (v : J → I → Bool)
    (hx : ∀ j i S, y (px j i) S = bi (x j S i)) (hv : ∀ j S, y (pv j) S = bi (v j S)) (hc : ∀ c S, 0 ≤ y (pc c) S)
    (hAB : A + B ≤ n) (hn : 1 ≤ n)
    (w1 : Fintype.card J * 2 ^ A + (Fintype.card J * 2 ^ B + Fintype.card Vc) ≤ n)
    (w2 : Fintype.card J * (2 ^ B * Fintype.card W) + Fintype.card Vc ≤ n)
    (w3 : Fintype.card J * Fintype.card W + Fintype.card Vc ≤ n) :
    Rz e₀ y₀ (D + 3) (Sum.elim (fun (z : J × W) S => bi (v z.1 S && T (x z.1 S) z.2)) fun c S => y (pc c) S) := by
  classical
  let xa : J → I → Fin A → Bool := fun j S i => x j S (Fin.castAdd B i)
  let xb : J → I → Fin B → Bool := fun j S i => x j S (Fin.natAdd A i)
  have cU : ∀ k, Fintype.card (Fin k → Bool) = 2 ^ k := fun k => by simp
  have bb : ∀ {k : ℕ} (u : Fin k → Bool), k ≤ n → |-∑ i, bi (u i)| ≤ (n : ℤ) := by
    intro k u hk
    rw [abs_neg, abs_of_nonneg (sum_nonneg fun i _ => bi_nonneg _)]
    calc ∑ i, bi (u i) ≤ ∑ _i : Fin k, (1 : ℤ) := sum_le_sum fun i _ => by cases u i <;> simp
      _ ≤ n := by simpa using hk
  have r1 := h.step (V' := (J × (Fin A → Bool)) ⊕ ((J × (Fin B → Bool)) ⊕ Vc))
    (Sum.elim (fun z S => if v z.1 S = true ∧ xa z.1 S = z.2 then 1 else 0)
      (Sum.elim (fun z S => if v z.1 S = true ∧ xb z.1 S = z.2 then 1 else 0) fun c S => y (pc c) S))
    (by simp only [Fintype.card_sum, Fintype.card_prod, cU]; exact w1) (by
      rintro (⟨j, u⟩ | ⟨j, u⟩ | c)
      · refine ⟨fun z => ∑ i, (if u i then 1 else -1) * z (px j (Fin.castAdd B i)) + z (pv j), -∑ i, bi (u i),
          ((Fm.sum 1 (fun i => px j (Fin.castAdd B i)) ((hpx j).comp (Fin.castAdd_injective A B)) _
            fun i => by split_ifs <;> simp).add (Fm.proj _)).mono (by norm_num), bb u (by omega), fun S => ?_⟩
        simp only [Sum.elim_inl, hx, hv]
        rw [← matching (xa j S) u (v j S)]
        simp only [xa, ite_mul, one_mul, neg_mul]; congr 1; ring
      · refine ⟨fun z => ∑ i, (if u i then 1 else -1) * z (px j (Fin.natAdd A i)) + z (pv j), -∑ i, bi (u i),
          ((Fm.sum 1 (fun i => px j (Fin.natAdd A i)) ((hpx j).comp (Fin.natAdd_injective B A)) _
            fun i => by split_ifs <;> simp).add (Fm.proj _)).mono (by norm_num), bb u (by omega), fun S => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, hx, hv]
        rw [← matching (xb j S) u (v j S)]
        simp only [xb, ite_mul, one_mul, neg_mul]; congr 1; ring
      · exact Nrn.keep y (pc c) (hc c))
  let T' : W → (Fin A → Bool) → (Fin B → Bool) → Bool := fun w u g => T (Fin.append u g) w
  let t : J → (Fin B → Bool) → W → I → ℤ := fun j g w S =>
    relu (∑ u, bi (T' w u g) * (if v j S = true ∧ xa j S = u then 1 else 0)
      + (if v j S = true ∧ xb j S = g then 1 else 0) - 1)
  have ht : ∀ j w S, ∑ g, t j g w S = bi (v j S && T (x j S) w) := by
    intro j w S
    rw [table (T' w) (xa j S) (xb j S) (v j S)]
    have : Fin.append (xa j S) (xb j S) = x j S := by
      funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [xa, xb]
    simp only [T', this]
  have r2 := r1.step (V' := (J × (Fin B → Bool) × W) ⊕ Vc)
    (Sum.elim (fun z S => t z.1 z.2.1 z.2.2 S) fun c S => y (pc c) S)
    (by simp only [Fintype.card_sum, Fintype.card_prod, cU]; exact w2) (by
      rintro (⟨j, g, w⟩ | c)
      · exact ⟨fun z => ∑ u, bi (T' w u g) * z (.inl (j, u)) + z (.inr (.inl (j, g))), -1,
          ((Fm.sum 1 (fun u => Sum.inl (j, u)) (fun _ _ h => by simpa using h) _
            fun u => by cases T' w u g <;> simp).add (Fm.proj _)).mono (by norm_num), by simpa using hn, fun S => rfl⟩
      · exact Nrn.keep _ (Sum.inr (Sum.inr c)) (hc c))
  exact r2.step _ (by simp only [Fintype.card_sum, Fintype.card_prod]; exact w3) (by
    rintro (⟨j, w⟩ | c)
    · refine ⟨fun z => ∑ g, 1 * z (.inl (j, g, w)), 0, (Fm.sum 1 (fun g => Sum.inl (j, g, w))
        (fun _ _ h => by simpa using h) _ fun g => by simp).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Sum.elim_inl, one_mul, add_zero, ht, relu_bi]
    · exact Nrn.keep _ (Sum.inr c) (hc c))

/-! ### Parities as two layers -/

lemma parity_fin {k : ℕ} (f : Fin k → Bool) :
    ∑ j, bi (f j) + ∑ t : Fin k, (if (t : ℕ) = 0 then 0 else 2 * (-1) ^ (t : ℕ)) * relu (∑ j, bi (f j) - (t : ℕ))
      = bi (par f) := by
  set z := (univ.filter fun j => f j = true).card with hz
  have e : ∑ j, bi (f j) = (z : ℤ) := by simp only [bi]; rw [sum_boole]
  have hk : z ≤ k := by simpa using card_filter_le (univ : Finset (Fin k)) fun j => f j = true
  have p := parity k z hk
  rw [e]
  have s : ∑ t : Fin k, (if (t : ℕ) = 0 then (0 : ℤ) else 2 * (-1) ^ (t : ℕ)) * relu ((z : ℤ) - (t : ℕ))
      = 2 * ∑ t ∈ Ico 1 k, (-1) ^ t * relu ((z : ℤ) - t) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => (if t = 0 then (0 : ℤ) else 2 * (-1) ^ t) * relu ((z : ℤ) - t)) k, mul_sum]
    have : Ico 1 k ⊆ range k := fun t ht => mem_range.mpr (mem_Ico.mp ht).2
    rw [← sum_subset this]
    · refine sum_congr rfl fun t ht => ?_
      rw [if_neg (by have := (mem_Ico.mp ht).1; omega)]; ring
    · intro t ht ht'
      have : t = 0 := by simp only [mem_range, mem_Ico, not_and, not_lt] at ht ht'; omega
      simp [this]
  rw [s, p, par, ← hz]
  rcases Nat.mod_two_eq_zero_or_one z with h | h <;> simp [h]

theorem parityStage {V Vc O : Type} [Fintype V] [Fintype Vc] [Fintype O] {k : ℕ} {y : V → I → ℤ}
    (h : Rz e₀ y₀ D y) (pz : O → Fin k → V) (hpz : ∀ o, Function.Injective (pz o)) (incl : O → Fin k → Bool)
    (β : O → Fin k → I → Bool) (hβ : ∀ o j S, y (pz o j) S = bi (β o j S)) (pc : Vc → V) (hc : ∀ c S, 0 ≤ y (pc c) S)
    (hk : k ≤ n) (w1 : Fintype.card O * k + (Fintype.card O + Fintype.card Vc) ≤ n) :
    Rz e₀ y₀ (D + 2) (Sum.elim (fun o S => bi (par fun j => incl o j && β o j S)) fun c S => y (pc c) S) := by
  let z : O → I → ℤ := fun o S => ∑ j, bi (incl o j && β o j S)
  have hz0 : ∀ o S, 0 ≤ z o S := fun o S => sum_nonneg fun _ _ => bi_nonneg _
  have fz : ∀ o, Fm 1 fun u : V → ℤ => ∑ j, bi (incl o j) * u (pz o j) := fun o =>
    Fm.sum 1 (pz o) (hpz o) _ fun j => by cases incl o j <;> simp
  have ez : ∀ o S, ∑ j, bi (incl o j) * y (pz o j) S = z o S := by
    intro o S; refine sum_congr rfl fun j _ => ?_
    rw [hβ]; cases incl o j <;> cases β o j S <;> simp
  have r1 := h.step (V' := (O × Fin k) ⊕ (O ⊕ Vc))
    (Sum.elim (fun a S => relu (z a.1 S - (a.2 : ℕ))) (Sum.elim z fun c S => y (pc c) S))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact w1) (by
      rintro (⟨o, t⟩ | o | c)
      · refine ⟨_, -((t : ℕ) : ℤ), (fz o).mono (by norm_num), ?_, fun S => ?_⟩
        · rw [abs_neg, Nat.abs_cast]; exact_mod_cast (t.2.le.trans hk)
        · simp only [Sum.elim_inl, ez]; rfl
      · refine ⟨_, 0, (fz o).mono (by norm_num), by simp, fun S => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, ez, add_zero, relu_of (hz0 o S)]
      · exact Nrn.keep y (pc c) (hc c))
  exact r1.step _ (by simp only [Fintype.card_sum]; omega) (by
    rintro (o | c)
    · refine ⟨fun u => u (.inr (.inl o)) + ∑ t : Fin k, (if (t : ℕ) = 0 then 0 else 2 * (-1) ^ (t : ℕ)) * u (.inl (o, t)), 0,
        ((Fm.proj _).add (Fm.sum 2 (fun t => Sum.inl (o, t)) (fun _ _ h => by simpa using h) _ fun t => by
          split_ifs
          · simp
          · rw [abs_mul, abs_pow]; simp)).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, add_zero, z]
      rw [parity_fin (fun j => incl o j && β o j S), relu_bi]
    · exact Nrn.keep _ (Sum.inr (Sum.inr c)) (hc c))
end SuperGap
