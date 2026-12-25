import SuperGap.StackPar
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Stacking, part 2: the compact format

Feature `j` is represented by `s` of the ones of its pattern `c j`, listed by `E j`, each with
weight `w`. An active set `A` is represented by the sum `rep E w A`.

* `rep_read`: under threshold readout for the code `c`, `rep E w A` is read as exactly `A`.
* `rank`, `tag`, `Hit`: how the active features are recovered from the set of nonzero positions.
* `rep_out`: the sum that the block network computes is the representation of `π(A)`.
-/

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d s : ℕ}

/-- The compact representation of an active set. -/
def rep (E : κ → Fin s ↪ Fin d) (w : ℕ) (A : Finset κ) (i : Fin d) : ℤ :=
  w * ∑ j ∈ A, if i ∈ univ.map (E j) then 1 else 0

/-- What is needed of the code and of the chosen positions. -/
structure Compact (c : κ → Fin d → Bool) (E : κ → Fin s ↪ Fin d) (v r u w : ℕ) : Prop where
  sub : ∀ j, univ.map (E j) ⊆ spt (c j)
  share : ∀ j k, j ≠ k → (spt (c j) ∩ univ.map (E k)).card ≤ r
  hu : ∀ j, ones (c j) ≤ u
  hi : u ≤ 2 * s * w
  lo : ∀ j, 2 * (v * r * w) < ones (c j)
  sep : v * r < s
  hw : 1 ≤ w

variable {c : κ → Fin d → Bool} {E : κ → Fin s ↪ Fin d} {v r u w : ℕ}

lemma card_U (E : κ → Fin s ↪ Fin d) (j : κ) : (univ.map (E j)).card = s := by simp

lemma rep_inner (A : Finset κ) (x : Fin d → Bool) :
    ∑ i, (if x i then rep E w A i else 0)
      = w * ∑ k ∈ A, ((spt x ∩ univ.map (E k)).card : ℤ) := by
  have h1 : ∀ i, (if x i then rep E w A i else 0)
      = w * ∑ k ∈ A, (if i ∈ spt x ∩ univ.map (E k) then (1 : ℤ) else 0) := by
    intro i
    have hs : i ∈ spt x ↔ x i = true := by simp [spt]
    by_cases hx : x i = true
    · simp only [hx, if_true, rep, mem_inter, hs, true_and]
    · simp only [hx, if_false, mem_inter, hs, false_and, sum_const_zero, mul_zero]
      simp
  simp_rw [h1]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sum_boole]; congr 1; congr 1; ext i; simp

/-- **The compact representation is read correctly.** -/
theorem rep_read (h : Compact c E v r u w) (A : Finset κ) (hA : A.card ≤ v) (j : κ) :
    thr (rep E w A) (c j) ↔ j ∈ A := by
  have hs0 : 0 < s := by have := h.sep; omega
  have h1 : (1 : ℤ) ≤ w := by exact_mod_cast h.hw
  have hself : (spt (c j) ∩ univ.map (E j)).card = s := by
    rw [inter_eq_right.mpr (h.sub j), card_U]
  unfold thr
  rw [rep_inner]
  constructor
  · rintro ⟨-, h2⟩
    by_contra hj
    have h3 : ∑ k ∈ A, ((spt (c j) ∩ univ.map (E k)).card : ℤ) ≤ v * r := by
      calc _ ≤ ∑ _k ∈ A, (r : ℤ) := sum_le_sum fun k hk => by
            exact_mod_cast h.share j k (fun e => hj (e ▸ hk))
        _ = A.card * r := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have h4 : ((2 * (v * r * w) : ℕ) : ℤ) < ones (c j) := by exact_mod_cast h.lo j
    push_cast at h4
    nlinarith
  · intro hj
    refine ⟨lt_of_le_of_lt (Nat.zero_le _) (h.lo j), ?_⟩
    have h3 : (s : ℤ) ≤ ∑ k ∈ A, ((spt (c j) ∩ univ.map (E k)).card : ℤ) := by
      have := single_le_sum (f := fun k => ((spt (c j) ∩ univ.map (E k)).card : ℤ))
        (fun k _ => Nat.cast_nonneg _) hj
      simpa [hself] using this
    have h4 : (ones (c j) : ℤ) ≤ 2 * s * w := by exact_mod_cast (h.hu j).trans h.hi
    nlinarith

/-- Positions that are nonzero in the representation of `A`. -/
def lit (E : κ → Fin s ↪ Fin d) (A : Finset κ) : Finset (Fin d) := A.biUnion fun j => univ.map (E j)

lemma mem_lit (A : Finset κ) (i : Fin d) : i ∈ lit E A ↔ ∃ j ∈ A, ∃ σ, E j σ = i := by simp [lit]

lemma card_lit (A : Finset κ) (hA : A.card ≤ v) : (lit E A).card ≤ v * s := by
  refine card_biUnion_le.trans ?_
  simp only [card_U, sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hA

/-- A feature whose positions are all nonzero is active. -/
lemma lit_key (h : Compact c E v r u w) (A : Finset κ) (hA : A.card ≤ v) (j : κ)
    (hj : ∀ σ, E j σ ∈ lit E A) : j ∈ A := by
  by_contra hn
  have h1 : univ.map (E j) ⊆ A.biUnion fun k => spt (c j) ∩ univ.map (E k) := by
    intro i hi
    obtain ⟨σ, -, rfl⟩ := mem_map.mp hi
    obtain ⟨k, hk, hik⟩ := mem_biUnion.mp (hj σ)
    exact mem_biUnion.mpr ⟨k, hk, mem_inter.mpr ⟨h.sub j hi, hik⟩⟩
  have h2 := (card_le_card h1).trans card_biUnion_le
  rw [card_U] at h2
  have h3 : ∑ k ∈ A, (spt (c j) ∩ univ.map (E k)).card ≤ A.card * r := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k hk => h.share j k (fun e => hn (e ▸ hk))
  have := h.sep
  have := Nat.mul_le_mul_right r hA
  omega

lemma E_inj (h : Compact c E v r u w) (hv : 1 ≤ v) {j k : κ} (e : ∀ σ, E j σ = E k σ) : j = k := by
  have := lit_key h {k} (by simpa using hv) j fun σ => (mem_lit _ _).mpr ⟨k, by simp, σ, (e σ).symm⟩
  simpa using this

lemma rep_zero (A : Finset κ) (i : Fin d) (hi : i ∉ lit E A) : rep E w A i = 0 := by
  unfold rep
  rw [sum_eq_zero, mul_zero]
  intro j hj; rw [if_neg]
  intro h; exact hi (mem_biUnion.mpr ⟨j, hj, h⟩)

lemma rep_pos (hw : 1 ≤ w) (A : Finset κ) (i : Fin d) (hi : i ∈ lit E A) : 1 ≤ rep E w A i := by
  obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
  have h1 : (1 : ℤ) ≤ ∑ j ∈ A, if i ∈ univ.map (E j) then 1 else 0 := by
    have := single_le_sum (f := fun j => if i ∈ univ.map (E j) then (1 : ℤ) else 0)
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

/-- Number of nonzero positions before `i`. -/
def rank (E : κ → Fin s ↪ Fin d) (A : Finset κ) (i : Fin d) : ℕ := ((lit E A).filter (· < i)).card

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

/-- Position `i` is nonzero and is number `t` in the list. -/
def tag (E : κ → Fin s ↪ Fin d) (A : Finset κ) (t : ℕ) (i : Fin d) : Bool :=
  decide (i ∈ lit E A ∧ rank E A i = t)

lemma tag_uniq (A : Finset κ) {t : ℕ} {i i' : Fin d} (h : tag E A t i = true)
    (h' : tag E A t i' = true) : i = i' := by
  simp only [tag, decide_eq_true_eq] at h h'
  exact rank_inj A h.1 h'.1 (h.2.trans h'.2.symm)

/-- Reading a bit of the position number `t`. -/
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

/-- The list places `τ` hold exactly the positions of feature `j`, and `j` is active. -/
def Hit (E : κ → Fin s ↪ Fin d) (A : Finset κ) {T : ℕ} (τ : Fin s ↪ Fin T) (j : κ) : Prop :=
  j ∈ A ∧ ∀ σ, rank E A (E j σ) = τ σ

instance (A : Finset κ) {T : ℕ} (τ : Fin s ↪ Fin T) (j : κ) : Decidable (Hit E A τ j) := by
  unfold Hit; infer_instance

lemma mem_lit_self {A : Finset κ} {j : κ} (hj : j ∈ A) (σ : Fin s) : E j σ ∈ lit E A :=
  (mem_lit _ _).mpr ⟨j, hj, σ, rfl⟩

lemma hit_uniq (h : Compact c E v r u w) (hv : 1 ≤ v) (A : Finset κ) {T : ℕ} {τ : Fin s ↪ Fin T}
    {j k : κ} (hj : Hit E A τ j) (hk : Hit E A τ k) : j = k :=
  E_inj h hv fun σ => rank_inj A (mem_lit_self hj.1 σ) (mem_lit_self hk.1 σ)
    ((hj.2 σ).trans (hk.2 σ).symm)

/-- A feature is hit exactly when all its positions carry the right tags. -/
lemma hit_iff (h : Compact c E v r u w) (A : Finset κ) (hA : A.card ≤ v) {T : ℕ}
    (τ : Fin s ↪ Fin T) (j : κ) :
    Hit E A τ j ↔ ∀ σ, tag E A (τ σ) (E j σ) = true := by
  simp only [Hit, tag, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ σ; exact ⟨mem_lit_self h1 σ, h2 σ⟩
  · intro H; exact ⟨lit_key h A hA j fun σ => (H σ).1, fun σ => (H σ).2⟩

/-- Every active feature is hit by exactly one list of places. -/
lemma hit_count (A : Finset κ) {T : ℕ} (hT : (lit E A).card ≤ T) {j : κ} (hj : j ∈ A) :
    ∑ τ : Fin s ↪ Fin T, (if Hit E A τ j then (1 : ℤ) else 0) = 1 := by
  let τ₀ : Fin s ↪ Fin T := ⟨fun σ => ⟨rank E A (E j σ), (rank_lt A (mem_lit_self hj σ)).trans_le hT⟩,
    fun a b hab => (E j).injective (rank_inj A (mem_lit_self hj a) (mem_lit_self hj b)
      (by simpa using hab))⟩
  rw [sum_eq_single τ₀]
  · rw [if_pos ⟨hj, fun σ => rfl⟩]
  · intro τ _ hne; rw [if_neg]
    rintro ⟨-, h2⟩; apply hne; ext σ; exact (h2 σ).symm
  · simp

/-- **What the block network adds up is the representation of `π(A)`.** -/
theorem rep_out (h : Compact c E v r u w) (hv : 1 ≤ v) (π : Equiv.Perm κ) (A : Finset κ) {T : ℕ}
    (hT : (lit E A).card ≤ T) (i : Fin d) :
    ∑ z : (Fin s ↪ Fin T) × Fin s,
        (w : ℤ) * bi (decide (∃ j, Hit E A z.1 j ∧ E (π j) z.2 = i))
      = rep E w (A.image π) i := by
  have h1 : ∀ z : (Fin s ↪ Fin T) × Fin s, bi (decide (∃ j, Hit E A z.1 j ∧ E (π j) z.2 = i))
      = ∑ j ∈ A, (if Hit E A z.1 j then (1 : ℤ) else 0) * (if E (π j) z.2 = i then 1 else 0) := by
    rintro ⟨τ, σ⟩
    by_cases hj : ∃ j, Hit E A τ j
    · obtain ⟨j, hj⟩ := hj
      rw [sum_eq_single j]
      · rw [if_pos hj, one_mul]
        by_cases he : E (π j) σ = i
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
    (fun σ => if E (π j) σ = i then (1 : ℤ) else 0) (if Hit E A τ j then (1 : ℤ) else 0)).symm,
    ← sum_mul, hit_count A hT hj, one_mul]
  by_cases hi : i ∈ univ.map (E (π j))
  · obtain ⟨σ, -, rfl⟩ := mem_map.mp hi
    rw [if_pos hi, sum_eq_single σ]
    · exact if_pos rfl
    · intro b _ hb; rw [if_neg fun e => hb ((E (π j)).injective e)]
    · simp
  · rw [if_neg hi]
    exact sum_eq_zero fun σ _ => if_neg fun e => hi (mem_map.mpr ⟨σ, mem_univ _, e⟩)

end SuperGap
