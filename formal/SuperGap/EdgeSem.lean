import SuperGap.StackLimit
open Finset
namespace SuperGap.Edge
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Stacking at every density, part 1: the format with a variable number of positions

Near density `log m` some patterns have only a few ones. Feature `j` is now represented by a
nonempty set of at most `s` positions, listed by `E j : Fin s → Fin d` with repetitions allowed.
-/

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d s : ℕ}

/-- The representation of an active set: weight `w` on the positions of each active feature. -/
def rep (E : κ → Fin s → Fin d) (w : ℕ) (A : Finset κ) (i : Fin d) : ℤ :=
  w * ∑ j ∈ A, if i ∈ univ.image (E j) then 1 else 0

/-- Nonzero positions. -/
def lit (E : κ → Fin s → Fin d) (A : Finset κ) : Finset (Fin d) := A.biUnion fun j => univ.image (E j)

/-- The two properties of the format that the block needs. -/
structure Good (c : κ → Fin d → Bool) (E : κ → Fin s → Fin d) (v w : ℕ) : Prop where
  read : ∀ A : Finset κ, A.card ≤ v → ∀ j, thr (rep E w A) (c j) ↔ j ∈ A
  key : ∀ A : Finset κ, A.card ≤ v → ∀ j, (∀ σ, E j σ ∈ lit E A) → j ∈ A
  hw : 1 ≤ w

variable {c : κ → Fin d → Bool} {E : κ → Fin s → Fin d} {v w : ℕ}

lemma mem_lit (A : Finset κ) (i : Fin d) : i ∈ lit E A ↔ ∃ j ∈ A, ∃ σ, E j σ = i := by simp [lit]

lemma mem_lit_self {A : Finset κ} {j : κ} (hj : j ∈ A) (σ : Fin s) : E j σ ∈ lit E A :=
  (mem_lit _ _).mpr ⟨j, hj, σ, rfl⟩

lemma card_lit (A : Finset κ) (hA : A.card ≤ v) : (lit E A).card ≤ v * s := by
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _j ∈ A, s := sum_le_sum fun j _ => card_image_le.trans (by simp)
    _ ≤ v * s := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hA

lemma E_inj (h : Good c E v w) (hv : 1 ≤ v) {j k : κ} (e : ∀ σ, E j σ = E k σ) : j = k := by
  have := h.key {k} (by simpa using hv) j fun σ => (mem_lit _ _).mpr ⟨k, by simp, σ, (e σ).symm⟩
  simpa using this

lemma rep_zero (A : Finset κ) (i : Fin d) (hi : i ∉ lit E A) : rep E w A i = 0 := by
  unfold rep
  rw [sum_eq_zero, mul_zero]
  intro j hj; rw [if_neg]
  intro h; exact hi (mem_biUnion.mpr ⟨j, hj, h⟩)

lemma rep_pos (hw : 1 ≤ w) (A : Finset κ) (i : Fin d) (hi : i ∈ lit E A) : 1 ≤ rep E w A i := by
  obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
  have h1 : (1 : ℤ) ≤ ∑ j ∈ A, if i ∈ univ.image (E j) then 1 else 0 := by
    have := single_le_sum (f := fun j => if i ∈ univ.image (E j) then (1 : ℤ) else 0)
      (fun j _ => by split_ifs <;> norm_num) hj
    simp only [hij, if_true] at this; exact this
  have h2 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  unfold rep; nlinarith

lemma rep_nonneg (A : Finset κ) (i : Fin d) : 0 ≤ rep E w A i :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

lemma lit_bit (hw : 1 ≤ w) (A : Finset κ) (i : Fin d) :
    relu (rep E w A i) - relu (rep E w A i - 1) = bi (decide (i ∈ lit E A)) := by
  by_cases h : i ∈ lit E A
  · have := rep_pos (E := E) hw A i h
    simp only [h, decide_true, bi_true, relu]; omega
  · rw [rep_zero A i h]; simp [h, relu]

def rank (E : κ → Fin s → Fin d) (A : Finset κ) (i : Fin d) : ℕ := ((lit E A).filter (· < i)).card

lemma rank_lt (A : Finset κ) {i : Fin d} (hi : i ∈ lit E A) : rank E A i < (lit E A).card := by
  refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
  have := (mem_filter.mp (h hi)).2; exact lt_irrefl _ this

lemma rank_inj (A : Finset κ) {i i' : Fin d} (hi : i ∈ lit E A) (hi' : i' ∈ lit E A)
    (h : rank E A i = rank E A i') : i = i' := by
  have key : ∀ a b : Fin d, a ∈ lit E A → a < b → rank E A a < rank E A b := by
    intro a b ha hab
    refine card_lt_card ⟨fun x hx => ?_, fun H => ?_⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hab⟩
    · exact lt_irrefl _ (mem_filter.mp (H (mem_filter.mpr ⟨ha, hab⟩))).2
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd h (key _ _ hi h1).ne
  · exact h1
  · exact absurd h.symm (key _ _ hi' h1).ne

def tag (E : κ → Fin s → Fin d) (A : Finset κ) (t : ℕ) (i : Fin d) : Bool :=
  decide (i ∈ lit E A ∧ rank E A i = t)

lemma tag_uniq (A : Finset κ) {t : ℕ} {i i' : Fin d} (h : tag E A t i = true)
    (h' : tag E A t i' = true) : i = i' := by
  simp only [tag, decide_eq_true_eq] at h h'
  exact rank_inj A h.1 h'.1 (h.2.trans h'.2.symm)

lemma tag_sum (A : Finset κ) (t : ℕ) (f : Fin d → Bool) :
    ∑ i, bi (f i) * bi (tag E A t i) = bi (decide (∃ i, tag E A t i = true ∧ f i = true)) := by
  by_cases h : ∃ i, tag E A t i = true
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · rw [hi, bi_true, mul_one]; congr 1
      by_cases hf : f i = true
      · rw [hf]; exact (decide_eq_true ⟨i, hi, hf⟩).symm
      · have : ¬ ∃ i, tag E A t i = true ∧ f i = true := by
          rintro ⟨i', h1, h2⟩; rw [tag_uniq A h1 hi] at h2; exact hf h2
        rw [decide_eq_false this]; simpa using hf
    · intro i' _ hne
      have : tag E A t i' = false := by
        by_contra hc; exact hne (tag_uniq A (by simpa using hc) hi)
      rw [this, bi_false, mul_zero]
    · simp
  · push_neg at h
    have h0 : ¬ ∃ i, tag E A t i = true ∧ f i = true := by rintro ⟨i, h1, -⟩; exact h i h1
    rw [decide_eq_false h0, bi_false]
    exact sum_eq_zero fun i _ => by
      have : tag E A t i = false := by simpa using h i
      rw [this, bi_false, mul_zero]

/-- The list places `τ` hold the positions of feature `j`, and `j` is active. -/
def Hit (E : κ → Fin s → Fin d) (A : Finset κ) {T : ℕ} (τ : Fin s → Fin T) (j : κ) : Prop :=
  j ∈ A ∧ ∀ σ, rank E A (E j σ) = τ σ

instance (A : Finset κ) {T : ℕ} (τ : Fin s → Fin T) (j : κ) : Decidable (Hit E A τ j) := by
  unfold Hit; infer_instance

lemma hit_uniq (h : Good c E v w) (hv : 1 ≤ v) (A : Finset κ) {T : ℕ} {τ : Fin s → Fin T}
    {j k : κ} (hj : Hit E A τ j) (hk : Hit E A τ k) : j = k :=
  E_inj h hv fun σ => rank_inj A (mem_lit_self hj.1 σ) (mem_lit_self hk.1 σ)
    ((hj.2 σ).trans (hk.2 σ).symm)

lemma hit_iff (h : Good c E v w) (A : Finset κ) (hA : A.card ≤ v) {T : ℕ}
    (τ : Fin s → Fin T) (j : κ) :
    Hit E A τ j ↔ ∀ σ, tag E A (τ σ) (E j σ) = true := by
  simp only [Hit, tag, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ σ; exact ⟨mem_lit_self h1 σ, h2 σ⟩
  · intro H; exact ⟨h.key A hA j fun σ => (H σ).1, fun σ => (H σ).2⟩

lemma hit_count (A : Finset κ) {T : ℕ} (hT : (lit E A).card ≤ T) {j : κ} (hj : j ∈ A) :
    ∑ τ : Fin s → Fin T, (if Hit E A τ j then (1 : ℤ) else 0) = 1 := by
  let τ₀ : Fin s → Fin T := fun σ => ⟨rank E A (E j σ), (rank_lt A (mem_lit_self hj σ)).trans_le hT⟩
  rw [sum_eq_single τ₀]
  · rw [if_pos ⟨hj, fun σ => rfl⟩]
  · intro τ _ hne; rw [if_neg]
    rintro ⟨-, h2⟩; apply hne; funext σ; apply Fin.ext; exact (h2 σ).symm
  · simp

/-- Output slots: the first occurrence of a position names it, a repetition names the dummy `d`. -/
def out (E : κ → Fin s → Fin d) (j : κ) (σ : Fin s) : Fin (d + 1) :=
  if ∀ σ' < σ, E j σ' ≠ E j σ then (E j σ).castSucc else Fin.last d

lemma out_sum (j : κ) (i : Fin d) :
    ∑ σ, (if out E j σ = i.castSucc then (1 : ℤ) else 0) = if i ∈ univ.image (E j) then 1 else 0 := by
  have hiff : ∀ σ, out E j σ = i.castSucc ↔ (E j σ = i ∧ ∀ σ' < σ, E j σ' ≠ i) := by
    intro σ; unfold out
    split_ifs with h
    · rw [Fin.castSucc_inj]
      exact ⟨fun e => ⟨e, fun σ' hs => e ▸ h σ' hs⟩, fun e => e.1⟩
    · refine ⟨fun e => absurd e (Fin.castSucc_lt_last i).ne', fun e => absurd ?_ h⟩
      intro σ' hs; rw [e.1]; exact e.2 σ' hs
  by_cases hi : i ∈ univ.image (E j)
  · rw [if_pos hi]
    have hne : (univ.filter fun σ => E j σ = i).Nonempty := by
      obtain ⟨σ, -, h⟩ := mem_image.mp hi; exact ⟨σ, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    set σ₀ := (univ.filter fun σ => E j σ = i).min' hne
    have h0 : E j σ₀ = i := (mem_filter.mp (min'_mem _ hne)).2
    have h1 : ∀ σ' < σ₀, E j σ' ≠ i := fun σ' hs e =>
      absurd (min'_le _ σ' (mem_filter.mpr ⟨mem_univ _, e⟩)) (not_le.mpr hs)
    rw [sum_eq_single σ₀]
    · exact if_pos ((hiff _).mpr ⟨h0, h1⟩)
    · intro σ _ hne'
      refine if_neg fun e => ?_
      obtain ⟨e1, e2⟩ := (hiff _).mp e
      rcases lt_trichotomy σ σ₀ with h | h | h
      · exact h1 σ h e1
      · exact hne' h
      · exact e2 σ₀ h h0
    · simp
  · rw [if_neg hi]
    exact sum_eq_zero fun σ _ => if_neg fun e =>
      hi (mem_image.mpr ⟨σ, mem_univ _, ((hiff _).mp e).1⟩)

theorem rep_out (h : Good c E v w) (hv : 1 ≤ v) (π : Equiv.Perm κ) (A : Finset κ) {T : ℕ}
    (hT : (lit E A).card ≤ T) (i : Fin d) :
    ∑ z : (Fin s → Fin T) × Fin s,
        (w : ℤ) * bi (decide (∃ j, Hit E A z.1 j ∧ out E (π j) z.2 = i.castSucc))
      = rep E w (A.image π) i := by
  have h1 : ∀ z : (Fin s → Fin T) × Fin s,
      bi (decide (∃ j, Hit E A z.1 j ∧ out E (π j) z.2 = i.castSucc))
      = ∑ j ∈ A, (if Hit E A z.1 j then (1 : ℤ) else 0) *
          (if out E (π j) z.2 = i.castSucc then 1 else 0) := by
    rintro ⟨τ, σ⟩
    by_cases hj : ∃ j, Hit E A τ j
    · obtain ⟨j, hj⟩ := hj
      rw [sum_eq_single j]
      · rw [if_pos hj, one_mul]
        by_cases he : out E (π j) σ = i.castSucc
        · rw [if_pos he, decide_eq_true ⟨j, hj, he⟩]; rfl
        · rw [if_neg he, decide_eq_false]
          · rfl
          · rintro ⟨k, hk, hk'⟩; rw [hit_uniq h hv A hk hj] at hk'; exact he hk'
      · intro k _ hne; rw [if_neg fun hk => hne (hit_uniq h hv A hk hj), zero_mul]
      · intro hn; exact absurd hj.1 hn
    · rw [decide_eq_false (by rintro ⟨j, hh, -⟩; exact hj ⟨j, hh⟩)]
      push_neg at hj
      exact (sum_eq_zero fun j _ => by rw [if_neg (hj j), zero_mul]).symm
  rw [← mul_sum]; unfold rep; congr 1
  simp_rw [h1]
  rw [sum_comm, sum_image fun a _ b _ hab => π.injective hab]
  refine sum_congr rfl fun j hj => ?_
  rw [Fintype.sum_prod_type, sum_congr rfl fun τ _ => (mul_sum univ
    (fun σ => if out E (π j) σ = i.castSucc then (1 : ℤ) else 0)
      (if Hit E A τ j then (1 : ℤ) else 0)).symm,
    ← sum_mul, hit_count A hT hj, one_mul, out_sum]

end SuperGap.Edge
