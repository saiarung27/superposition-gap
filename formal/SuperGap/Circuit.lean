import SuperGap.Decode
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- An integer linear form with coefficients of absolute value at most `K`. -/
def Fm {V : Type*} [Fintype V] (K : ℕ) (F : (V → ℤ) → ℤ) : Prop :=
  ∃ a : V → ℤ, (∀ v, |a v| ≤ K) ∧ ∀ z, F z = ∑ v, a v * z v

namespace Fm
variable {V : Type*} [Fintype V]

lemma sum {ι : Type*} [Fintype ι] (K : ℕ) (g : ι → V) (hg : Function.Injective g) (c : ι → ℤ)
    (hc : ∀ i, |c i| ≤ K) : Fm K fun z : V → ℤ => ∑ i, c i * z (g i) := by
  classical
  refine ⟨Function.extend g c 0, fun v => ?_, fun z => ?_⟩
  · by_cases h : ∃ i, g i = v
    · obtain ⟨i, rfl⟩ := h; rw [hg.extend_apply]; exact hc i
    · rw [Function.extend_apply' _ _ _ h]; simp
  · refine Fintype.sum_of_injective g hg _ _ (fun v hv => ?_) fun i => ?_
    · rw [Function.extend_apply' _ _ _ (by simpa using hv)]; simp
    · rw [hg.extend_apply]

lemma proj (v : V) : Fm 1 fun z : V → ℤ => z v := by
  have := sum (V := V) 1 (fun _ : Unit => v) (fun _ _ _ => rfl) (fun _ => 1) (by simp)
  simpa using this

lemma add {K L : ℕ} {F H : (V → ℤ) → ℤ} (hF : Fm K F) (hH : Fm L H) : Fm (K + L) fun z => F z + H z := by
  obtain ⟨a, ha, ha'⟩ := hF; obtain ⟨b, hb, hb'⟩ := hH
  refine ⟨fun v => a v + b v, fun v => ?_, fun z => ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (ha v) (hb v))
  · show F z + H z = _
    rw [ha', hb', ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring

lemma neg {K : ℕ} {F : (V → ℤ) → ℤ} (hF : Fm K F) : Fm K fun z => -F z := by
  obtain ⟨a, ha, ha'⟩ := hF
  refine ⟨fun v => -a v, fun v => by rw [abs_neg]; exact ha v, fun z => ?_⟩
  show -F z = _
  rw [ha', ← sum_neg_distrib]; exact sum_congr rfl fun v _ => by ring

lemma sub {K L : ℕ} {F H : (V → ℤ) → ℤ} (hF : Fm K F) (hH : Fm L H) : Fm (K + L) fun z => F z - H z := by
  simpa only [sub_eq_add_neg] using hF.add hH.neg

lemma mono {K L : ℕ} (h : K ≤ L) {F : (V → ℤ) → ℤ} (hF : Fm K F) : Fm L F := by
  obtain ⟨a, ha, ha'⟩ := hF
  exact ⟨a, fun v => (ha v).trans (by exact_mod_cast h), ha'⟩
end Fm

/-- Place a vector on `n` neurons along an injection; unused neurons are zero. -/
noncomputable def pad {V : Type*} {n : ℕ} (e : V ↪ Fin n) (y : V → ℤ) : Fin n → ℤ := Function.extend e y 0

lemma pad_apply {V : Type*} {n : ℕ} (e : V ↪ Fin n) (y : V → ℤ) (v : V) : pad e y (e v) = y v :=
  e.injective.extend_apply _ _ _

/-- Weights at most 4 and biases at most `n` in absolute value. -/
def Net.Small {D n : ℕ} (N : Net D n) : Prop :=
  ∀ l i, (∀ j, |N (l, i, some j)| ≤ 4) ∧ |N (l, i, none)| ≤ n

/-- Some network of depth `D` and width `n` with small parameters maps the values `y₀` to the values `y`,
for every input `x`. -/
def Realized {I V₀ V : Type*} {n : ℕ} (e₀ : V₀ ↪ Fin n) (y₀ : V₀ → I → ℤ) (D : ℕ) (e : V ↪ Fin n)
    (y : V → I → ℤ) : Prop :=
  ∃ N : Net D n, N.Small ∧ ∀ x, N.eval (pad e₀ fun v => y₀ v x) = pad e fun v => y v x

lemma realized_zero {I V₀ : Type*} {n : ℕ} (e₀ : V₀ ↪ Fin n) (y₀ : V₀ → I → ℤ) :
    Realized e₀ y₀ 0 e₀ y₀ :=
  ⟨fun z => z.1.elim0, fun l => l.elim0, fun x => by simp [Net.eval]⟩

lemma eval_snoc {D n : ℕ} (N : Net (D + 1) n) (z : Fin n → ℤ) :
    N.eval z = layer (fun i j => N (Fin.last D, i, j))
      (Net.eval (fun p : Fin D × Fin n × Option (Fin n) => N (p.1.castSucc, p.2)) z) := by
  simp only [Net.eval, List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]

/-- One more layer: every new value is a rectified small form of the old ones plus a bias. -/
theorem Realized.step {I V₀ V V' : Type*} [Fintype V] {n D : ℕ} {e₀ : V₀ ↪ Fin n} {y₀ : V₀ → I → ℤ}
    {e : V ↪ Fin n} {y : V → I → ℤ} (h : Realized e₀ y₀ D e y) (e' : V' ↪ Fin n) (y' : V' → I → ℤ)
    (hy : ∀ v', ∃ (F : (V → ℤ) → ℤ) (b : ℤ), Fm 4 F ∧ |b| ≤ n ∧ ∀ x, y' v' x = relu (F (fun v => y v x) + b)) :
    Realized e₀ y₀ (D + 1) e' y' := by
  classical
  obtain ⟨N, hN, hev⟩ := h
  choose F b hF hb hval using hy
  choose a ha ha' using hF
  let M : Fin n → Option (Fin n) → ℤ := fun i j => match j with
    | some j => Function.extend e' (fun v' => Function.extend e (a v') 0 j) 0 i
    | none => Function.extend e' b 0 i
  let N' : Net (D + 1) n := fun p => Fin.lastCases (motive := fun _ => ℤ) (M p.2.1 p.2.2) (fun l => N (l, p.2)) p.1
  refine ⟨N', ?_, fun x => ?_⟩
  · intro l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · intro i
      simp only [N', Fin.lastCases_last]
      by_cases hi : ∃ v', e' v' = i
      · obtain ⟨v', rfl⟩ := hi
        constructor
        · intro j
          simp only [M]; rw [e'.injective.extend_apply]
          by_cases hj : ∃ v, e v = j
          · obtain ⟨v, rfl⟩ := hj; rw [e.injective.extend_apply]; exact_mod_cast ha v' v
          · rw [Function.extend_apply' _ _ _ hj]; simp
        · simp only [M]; rw [e'.injective.extend_apply]; exact hb v'
      · constructor
        · intro j; simp only [M]; rw [Function.extend_apply' _ _ _ hi]; simp
        · simp only [M]; rw [Function.extend_apply' _ _ _ hi]; simp
    · intro i; simp only [N', Fin.lastCases_castSucc]; exact hN l i
  · rw [eval_snoc]
    have e1 : (fun p : Fin D × Fin n × Option (Fin n) => N' (p.1.castSucc, p.2)) = N := by
      funext p; simp only [N', Fin.lastCases_castSucc]
    rw [e1, hev x]
    funext i
    simp only [layer, N', Fin.lastCases_last]
    by_cases hi : ∃ v', e' v' = i
    · obtain ⟨v', rfl⟩ := hi
      rw [pad_apply, hval v' x, ha' v']
      simp only [M]; rw [e'.injective.extend_apply]
      congr 2
      symm
      refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun v => ?_
      · rw [e'.injective.extend_apply, Function.extend_apply' _ _ _ (by simpa using hj)]; simp
      · rw [e'.injective.extend_apply, e.injective.extend_apply, pad_apply]
    · simp only [M, pad]
      simp only [Function.extend_apply' _ _ _ hi]; simp [relu]

lemma cost_le {a : ℤ} {K : ℕ} (_hK : 1 ≤ K) (h : |a| ≤ K) : cost a ≤ 3 + 2 * Nat.log 2 K := by
  have : a.natAbs ≤ K := by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  unfold cost; split_ifs
  · omega
  · have := Nat.log_mono_right (b := 2) this; omega

/-- Small parameters give size `O(n²)`: a constant number of bits per parameter on average. -/
theorem Net.Small.size_le {D n : ℕ} (hn : 1 ≤ n) {N : Net D n} (h : N.Small) : N.size ≤ D * (12 * n ^ 2) := by
  have h4 : Nat.log 2 4 = 2 := by decide
  have row : ∀ l i, ∑ j, cost (N (l, i, j)) ≤ 12 * n := by
    intro l i
    rw [Fintype.sum_option]
    have h1 : cost (N (l, i, none)) ≤ 3 + 2 * Nat.log 2 n := cost_le hn (h l i).2
    have h2 : ∑ j, cost (N (l, i, some j)) ≤ ∑ _j : Fin n, 7 := sum_le_sum fun j _ => by
      have := cost_le (K := 4) (by norm_num) ((h l i).1 j); rw [h4] at this; exact this
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    have h3 : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    omega
  calc N.size = ∑ l, ∑ i, ∑ j, cost (N (l, i, j)) := by
        rw [Net.size, Fintype.sum_prod_type]; exact sum_congr rfl fun l _ => Fintype.sum_prod_type _
    _ ≤ ∑ _l : Fin D, ∑ _i : Fin n, 12 * n := sum_le_sum fun l _ => sum_le_sum fun i _ => row l i
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
end SuperGap
