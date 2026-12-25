import SuperGap.EdgeLimit
open Finset
namespace SuperGap.Sgn
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# ±1 codes at the borderline, part 1: exact reading

A ±1 column is a pair `(x, g)` as in `SignedThreshold.lean`. It is short if it has fewer than `τ`
entries `+1`. A short target `j` is written with a large weight `B` on its first `+1` position
`pos j`. A column `l` that has a nonzero entry there and could be switched on by mistake (`Bad`) is
pushed down: weight `4` on all of its `-1` positions. Long targets are written as before, with
weight `w` on `s` of their `+1` positions.
-/

variable {n : ℕ} [NeZero n] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A column: nonzero pattern and signs. -/
abbrev Col (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

def S (x : Col n) : Finset (Fin n) := univ.filter fun i => x.1 i = true
def P (x : Col n) : Finset (Fin n) := univ.filter fun i => x.1 i = true ∧ x.2 i = true
def M (x : Col n) : Finset (Fin n) := univ.filter fun i => x.1 i = true ∧ x.2 i = false

lemma mem_S {x : Col n} {i} : i ∈ S x ↔ x.1 i = true := by simp [S]
lemma mem_P {x : Col n} {i} : i ∈ P x ↔ x.1 i = true ∧ x.2 i = true := by simp [P]
lemma mem_M {x : Col n} {i} : i ∈ M x ↔ x.1 i = true ∧ x.2 i = false := by simp [M]
lemma P_sub (x : Col n) : P x ⊆ S x := fun i h => mem_S.mpr (mem_P.mp h).1
lemma M_sub (x : Col n) : M x ⊆ S x := fun i h => mem_S.mpr (mem_M.mp h).1
lemma PM (x : Col n) {i} (h : i ∈ P x) (h' : i ∈ M x) : False := by
  have := (mem_P.mp h).2; rw [(mem_M.mp h').2] at this; cases this

/-- First `+1` position. -/
def pos (x : Col n) : Fin n := if h : (P x).Nonempty then (P x).min' h else 0

lemma pos_mem {x : Col n} (h : (P x).Nonempty) : pos x ∈ P x := by
  unfold pos; rw [dif_pos h]; exact min'_mem _ h

/-- Column `l` could be switched on by a short target from `J`. -/
def Bad (τ z : ℕ) (J : Finset κ) (C : κ → Col n) (l : κ) : Prop :=
  ∃ j ∈ J, j ≠ l ∧ (P (C j)).card < τ ∧ pos (C j) ∈ S (C l) ∧
    ((S (C l)).card ≤ z ∨ ∃ j₂ ∈ J, j₂ ≠ l ∧ j₂ ≠ j ∧ (P (C j₂)).card < τ ∧
      pos (C j₂) ∈ S (C l) ∧ pos (C j₂) ≠ pos (C j))

open Classical in
/-- Positions pushed by the short target `j`. -/
noncomputable def Rj (τ z : ℕ) (C : κ → Col n) (j : κ) : Finset (Fin n) :=
  univ.filter fun i => ∃ l, Bad τ z univ C l ∧ pos (C j) ∈ P (C l) ∧ i ∈ M (C l)

open Classical in
/-- All positions of bad columns, computed without column `i₀`. -/
noncomputable def Gex (τ z : ℕ) (C : κ → Col n) (i₀ : κ) : Finset (Fin n) :=
  univ.filter fun i => ∃ l, l ≠ i₀ ∧ Bad τ z (univ.erase i₀) C l ∧ i ∈ S (C l)

lemma mem_Rj {τ z : ℕ} {C : κ → Col n} {j : κ} {i} : i ∈ Rj τ z C j ↔
    ∃ l, Bad τ z univ C l ∧ pos (C j) ∈ P (C l) ∧ i ∈ M (C l) := by simp [Rj]
lemma mem_Gex {τ z : ℕ} {C : κ → Col n} {i₀ : κ} {i} : i ∈ Gex τ z C i₀ ↔
    ∃ l, l ≠ i₀ ∧ Bad τ z (univ.erase i₀) C l ∧ i ∈ S (C l) := by simp [Gex]

/-- What a short target writes. -/
noncomputable def Y (τ z B : ℕ) (C : κ → Col n) (j : κ) (i : Fin n) : ℤ :=
  (if i = pos (C j) then (B : ℤ) else 0) + (if i ∈ Rj τ z C j then 4 else 0)

/-- What the network writes for the target set `A`. -/
noncomputable def yF (τ z B w : ℕ) (C : κ → Col n) (U : κ → Finset (Fin n)) (A : Finset κ)
    (i : Fin n) : ℤ :=
  (w : ℤ) * (if i ∈ (A.filter fun j => τ ≤ (P (C j)).card).biUnion U then 1 else 0)
    + ∑ j ∈ A.filter (fun j => (P (C j)).card < τ), Y τ z B C j i

/-- The typical situation. -/
structure Typ (τ z z₁ ℓ u m₁ : ℕ) (C : κ → Col n) (U : κ → Finset (Fin n)) : Prop where
  g0 : ∀ j, (P (C j)).Nonempty
  gu : ∀ j, (S (C j)).card ≤ u
  gl : ∀ j, ℓ ≤ (S (C j)).card
  g3 : ∀ j, (P (C j)).card < τ → (S (C j)).card ≤ z₁
  g5 : ∀ j l, j ≠ l → (P (C j)).card < τ → (P (C l)).card < τ → pos (C j) ∉ S (C l)
  g6 : ∀ j l, j ≠ l → (P (C j)).card < τ → pos (C j) ∈ S (C l) → m₁ ≤ (M (C l)).card
  g8 : ∀ l, (S (C l) ∩ Gex τ z C l).card ≤ 9
  g9 : ∀ j k, j ≠ k → (S (C j) ∩ U k).card ≤ 4
  g10 : ∀ j l, j ≠ l → (P (C j)).card < τ → pos (C j) ∈ S (C l) → (S (C l)).card ≤ z →
    ∀ b ∈ S (C j), b ≠ pos (C j) → b ∉ S (C l)
  g11 : ∀ j j₂ l, j ≠ l → j₂ ≠ l → j₂ ≠ j → (P (C j)).card < τ → (P (C j₂)).card < τ →
    pos (C j) ∈ S (C l) → pos (C j₂) ∈ S (C l) → ∀ b ∈ S (C j), b ≠ pos (C j) → b ∉ S (C l)

variable {τ z z₁ ℓ u m₁ s v w B : ℕ} {C : κ → Col n} {U : κ → Finset (Fin n)}

/-- Inner product with a set. -/
lemma ip_set (x : Col n) (V : Finset (Fin n)) :
    ∑ i, sgnv x.1 x.2 i * (if i ∈ V then (1 : ℤ) else 0) = (P x ∩ V).card - (M x ∩ V).card := by
  have h : ∀ i, sgnv x.1 x.2 i * (if i ∈ V then (1 : ℤ) else 0)
      = (if i ∈ P x ∩ V then 1 else 0) - (if i ∈ M x ∩ V then 1 else 0) := by
    intro i
    simp only [mem_inter, mem_P, mem_M, sgnv]
    by_cases hv : i ∈ V <;> cases h1 : x.1 i <;> cases h2 : x.2 i <;> simp [hv]
  simp_rw [h, sum_sub_distrib, sum_boole]
  congr 2 <;> · congr 1; ext i; simp

lemma ip_Y (l j : κ) : ∑ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i
    = (if pos (C j) ∈ P (C l) then (B : ℤ) else 0) - (if pos (C j) ∈ M (C l) then (B : ℤ) else 0)
      + 4 * ((P (C l) ∩ Rj τ z C j).card - (M (C l) ∩ Rj τ z C j).card) := by
  have h : ∀ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i
      = (B : ℤ) * (sgnv (C l).1 (C l).2 i * (if i ∈ ({pos (C j)} : Finset (Fin n)) then 1 else 0))
        + 4 * (sgnv (C l).1 (C l).2 i * (if i ∈ Rj τ z C j then 1 else 0)) := by
    intro i; unfold Y; simp only [mem_singleton]; split_ifs <;> ring
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ip_set, ip_set, inter_singleton, inter_singleton]
  split_ifs <;> simp

lemma ip_yF (l : κ) (A : Finset κ) : ∑ i, sgnv (C l).1 (C l).2 i * yF τ z B w C U A i
    = w * ((P (C l) ∩ (A.filter fun j => τ ≤ (P (C j)).card).biUnion U).card
        - (M (C l) ∩ (A.filter fun j => τ ≤ (P (C j)).card).biUnion U).card)
      + ∑ j ∈ A.filter (fun j => (P (C j)).card < τ), ∑ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i := by
  unfold yF
  simp_rw [mul_add, sum_add_distrib]
  congr 1
  · rw [← ip_set, mul_sum]; exact sum_congr rfl fun i _ => by ring
  · simp_rw [mul_sum]; exact sum_comm

lemma bad_long (h : Typ τ z z₁ ℓ u m₁ C U) {l : κ} (hb : Bad τ z univ C l) :
    τ ≤ (P (C l)).card := by
  obtain ⟨j, -, hj, hs, hp, -⟩ := hb
  by_contra hc; exact h.g5 j l hj hs (not_le.mp hc) hp

/-- A bad column stays bad without a long column `i₀`. -/
lemma bad_erase {l i₀ : κ} (hi : τ ≤ (P (C i₀)).card) (hb : Bad τ z univ C l) :
    Bad τ z (univ.erase i₀) C l := by
  obtain ⟨j, -, h1, h2, h3, h4⟩ := hb
  refine ⟨j, mem_erase.mpr ⟨fun e => ?_, mem_univ _⟩, h1, h2, h3, ?_⟩
  · rw [e] at h2; omega
  · rcases h4 with h4 | ⟨j₂, -, a1, a2, a3, a4⟩
    · exact Or.inl h4
    · exact Or.inr ⟨j₂, mem_erase.mpr ⟨fun e => by rw [e] at a3; omega, mem_univ _⟩, a1, a2, a3, a4⟩

/-- A long column has at most 9 of its `+1` entries on pushed positions. -/
lemma hit_long (h : Typ τ z z₁ ℓ u m₁ C U) {l : κ} (hl : τ ≤ (P (C l)).card) (j : κ) :
    (P (C l) ∩ Rj τ z C j).card ≤ 9 := by
  refine (card_le_card fun i hi => ?_).trans (h.g8 l)
  obtain ⟨h1, h2⟩ := mem_inter.mp hi
  obtain ⟨l₁, hb, -, hm⟩ := mem_Rj.mp h2
  refine mem_inter.mpr ⟨P_sub _ h1, mem_Gex.mpr ⟨l₁, fun e => ?_,
    bad_erase hl hb, M_sub _ hm⟩⟩
  rw [e] at hm; exact PM _ h1 hm

/-- A short column has at most 9 of its `-1` entries on pushed positions. -/
lemma hit_short (h : Typ τ z z₁ ℓ u m₁ C U) {l : κ} (hl : (P (C l)).card < τ) (j : κ) :
    (M (C l) ∩ Rj τ z C j).card ≤ 9 := by
  refine (card_le_card fun i hi => ?_).trans (h.g8 l)
  obtain ⟨h1, h2⟩ := mem_inter.mp hi
  obtain ⟨l₁, hb, -, hm⟩ := mem_Rj.mp h2
  have hne : l₁ ≠ l := fun e => by
    have := bad_long h hb; rw [e] at this; omega
  have hip : i ≠ pos (C l) := fun e => PM _ (e ▸ pos_mem (h.g0 l)) h1
  refine mem_inter.mpr ⟨M_sub _ h1, mem_Gex.mpr ⟨l₁, hne, ?_, M_sub _ hm⟩⟩
  obtain ⟨j₁, -, a1, a2, a3, a4⟩ := hb
  rcases a4 with a4 | ⟨j₂, -, b1, b2, b3, b4, b5⟩
  · refine ⟨j₁, mem_erase.mpr ⟨fun e => ?_, mem_univ _⟩, a1, a2, a3, Or.inl a4⟩
    rw [e] at a3
    exact h.g10 l l₁ hne.symm hl a3 a4 i (M_sub _ h1) hip (M_sub _ hm)
  · refine ⟨j₁, mem_erase.mpr ⟨fun e => ?_, mem_univ _⟩, a1, a2, a3, Or.inr ⟨j₂,
      mem_erase.mpr ⟨fun e => ?_, mem_univ _⟩, b1, b2, b3, b4, b5⟩⟩
    · rw [e] at a3 b2
      exact h.g11 l j₂ l₁ hne.symm b1 b2 hl b3 a3 b4 i (M_sub _ h1) hip (M_sub _ hm)
    · rw [e] at b4 b2
      exact h.g11 l j₁ l₁ hne.symm a1 b2.symm hl a2 b4 a3 i (M_sub _ h1) hip (M_sub _ hm)

lemma card_long_hits (h : Typ τ z z₁ ℓ u m₁ C U) (l : κ) (A : Finset κ) (hA : A.card ≤ v)
    (hl : l ∉ A) : (S (C l) ∩ A.biUnion U).card ≤ 4 * v := by
  have : S (C l) ∩ A.biUnion U ⊆ A.biUnion fun j => S (C l) ∩ U j := by
    intro i hi; obtain ⟨h1, h2⟩ := mem_inter.mp hi
    obtain ⟨j, hj, h3⟩ := mem_biUnion.mp h2
    exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨h1, h3⟩⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _j ∈ A, 4 := sum_le_sum fun j hj => h.g9 l j fun e => hl (e ▸ hj)
    _ ≤ 4 * v := by rw [sum_const, smul_eq_mul]; omega

/-- **Exact reading of ±1 codes in the typical situation.** -/
theorem read (h : Typ τ z z₁ ℓ u m₁ C U)
    (hU : ∀ k, τ ≤ (P (C k)).card → U k ⊆ P (C k) ∧ (U k).card = s)
    (n1 : u + 2 * (8 * v * w + v * (B + 4 * u)) ≤ 2 * (w * s))
    (n2 : z₁ + 2 * (4 * v * w + 36 * v) ≤ 2 * B)
    (n3 : 2 * (B + 4 * v * w + 36 * v) ≤ z)
    (n4 : 2 * (4 * v * w + 36 * v) < ℓ)
    (n5 : 2 * (4 * v * w + 4 * τ * v) < ℓ) (n6 : B ≤ 4 * m₁)
    (A : Finset κ) (hA : A.card ≤ v) (l : κ) :
    thrS (yF τ z B w C U A) (C l).1 (C l).2 ↔ l ∈ A := by
  set AL := A.filter fun j => τ ≤ (P (C j)).card
  set AS := A.filter fun j => (P (C j)).card < τ
  have hAL : AL.card ≤ v := (card_filter_le _ _).trans hA
  have hAS : AS.card ≤ v := (card_filter_le _ _).trans hA
  have hASs : ∀ j ∈ AS, (P (C j)).card < τ := fun j hj => (mem_filter.mp hj).2
  have hN : (ones (C l).1 : ℤ) = (S (C l)).card := rfl
  have hw0 : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  have hl0 : 0 < (S (C l)).card := by have := h.gl l; omega
  unfold thrS
  rw [ip_yF, hN]
  have key : ∀ b : ℤ, (∀ j ∈ AS, ∑ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i ≤ b) → 0 ≤ b →
      ∑ j ∈ AS, ∑ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i ≤ v * b := fun b hb hb0 => by
    refine (sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAS) hb0
  constructor
  · rintro ⟨-, h2⟩
    by_contra hlA
    have hV := card_long_hits h l AL hAL fun e => hlA (mem_filter.mp e).1
    have hVP : ((P (C l) ∩ AL.biUnion U).card : ℤ) ≤ 4 * v := by
      exact_mod_cast (card_le_card (inter_subset_inter_right (P_sub _))).trans hV
    have hord : (w : ℤ) * ((P (C l) ∩ AL.biUnion U).card - (M (C l) ∩ AL.biUnion U).card)
        ≤ w * (4 * v) := mul_le_mul_of_nonneg_left (by
          have : (0 : ℤ) ≤ (M (C l) ∩ AL.biUnion U).card := Nat.cast_nonneg _
          linarith) hw0
    have hne : ∀ j ∈ AS, j ≠ l := fun j hj e => hlA (e ▸ (mem_filter.mp hj).1)
    have hgl : (ℓ : ℤ) ≤ (S (C l)).card := by exact_mod_cast h.gl l
    by_cases hls : (P (C l)).card < τ
    · have hb := key (4 * τ) (fun j hj => by
        have h5 := h.g5 j l (hne j hj) (hASs j hj) hls
        rw [ip_Y, if_neg fun e => h5 (P_sub _ e), if_neg fun e => h5 (M_sub _ e)]
        have a1 : ((P (C l) ∩ Rj τ z C j).card : ℤ) ≤ τ := by
          exact_mod_cast (card_le_card inter_subset_left).trans hls.le
        have a2 : (0 : ℤ) ≤ (M (C l) ∩ Rj τ z C j).card := Nat.cast_nonneg _
        linarith) (by positivity)
      have n5' : (2 * (4 * v * w + 4 * τ * v) : ℤ) < ℓ := by exact_mod_cast n5
      nlinarith
    · have hll := not_lt.mp hls
      have hgen : ∀ j, ((P (C l) ∩ Rj τ z C j).card : ℤ) ≤ 9 := fun j => by
        exact_mod_cast hit_long h hll j
      have hm0 : ∀ j, (0 : ℤ) ≤ (M (C l) ∩ Rj τ z C j).card := fun j => Nat.cast_nonneg _
      have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
      by_cases hex : ∃ j ∈ AS, pos (C j) ∈ P (C l) ∧ ¬ Bad τ z univ C l
      · obtain ⟨j₀, hj₀, hp₀, hnb⟩ := hex
        have hz : z < (S (C l)).card := by
          by_contra hc
          exact hnb ⟨j₀, mem_univ _, hne j₀ hj₀, hASs j₀ hj₀, P_sub _ hp₀, Or.inl (not_lt.mp hc)⟩
        have hoth : ∀ j ∈ AS, j ≠ j₀ → pos (C j) ∉ S (C l) := fun j hj hjj hin => by
          refine hnb ⟨j₀, mem_univ _, hne j₀ hj₀, hASs j₀ hj₀, P_sub _ hp₀, Or.inr ⟨j, mem_univ _,
            hne j hj, hjj, hASs j hj, hin, fun e => ?_⟩⟩
          exact h.g5 j j₀ hjj (hASs j hj) (hASs j₀ hj₀) (e ▸ P_sub _ (pos_mem (h.g0 j₀)))
        have hsum : ∑ j ∈ AS, ∑ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i ≤ B + v * 36 := by
          calc _ ≤ ∑ j ∈ AS, ((if j = j₀ then (B : ℤ) else 0) + 36) := sum_le_sum fun j hj => by
                rw [ip_Y]
                have a1 := hgen j; have a2 := hm0 j
                by_cases e : j = j₀
                · rw [if_pos e]; split_ifs <;> linarith
                · have := hoth j hj e
                  rw [if_neg e, if_neg fun e => this (P_sub _ e), if_neg fun e => this (M_sub _ e)]
                  linarith
            _ = B + AS.card * 36 := by
                rw [sum_add_distrib, sum_ite_eq' AS j₀, if_pos hj₀, sum_const, nsmul_eq_mul]
            _ ≤ _ := by gcongr
        have n3' : (2 * (B + 4 * v * w + 36 * v) : ℤ) ≤ z := by exact_mod_cast n3
        have hz' : (z : ℤ) < (S (C l)).card := by exact_mod_cast hz
        nlinarith
      · push_neg at hex
        have hb := key 36 (fun j hj => by
          rw [ip_Y]
          have a1 := hgen j; have a2 := hm0 j
          by_cases hp : pos (C j) ∈ P (C l)
          · have hbad := hex j hj hp
            have hsub : M (C l) ⊆ M (C l) ∩ Rj τ z C j := fun i hi =>
              mem_inter.mpr ⟨hi, mem_Rj.mpr ⟨l, hbad, hp, hi⟩⟩
            have a3 : (m₁ : ℤ) ≤ (M (C l) ∩ Rj τ z C j).card := by
              exact_mod_cast (h.g6 j l (hne j hj) (hASs j hj) (P_sub _ hp)).trans (card_le_card hsub)
            have n6' : (B : ℤ) ≤ 4 * m₁ := by exact_mod_cast n6
            rw [if_pos hp]; split_ifs <;> linarith
          · rw [if_neg hp]; split_ifs <;> linarith) (by norm_num)
        have n4' : (2 * (4 * v * w + 36 * v) : ℤ) < ℓ := by exact_mod_cast n4
        nlinarith
  · intro hlA
    refine ⟨hl0, ?_⟩
    have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
    have keyL : ∀ (T : Finset κ) (b : ℤ), T ⊆ AS → 0 ≤ b →
        (∀ j ∈ T, -b ≤ ∑ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i) →
        -(v * b) ≤ ∑ j ∈ T, ∑ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i := fun T b hT hb0 hb => by
      have h1 := card_nsmul_le_sum T _ _ hb
      rw [nsmul_eq_mul] at h1
      have h2 : (T.card : ℤ) * b ≤ v * b :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hT).trans hAS) hb0
      linarith
    by_cases hls : (P (C l)).card < τ
    · -- short target
      have hlAS : l ∈ AS := mem_filter.mpr ⟨hlA, hls⟩
      have hV := card_long_hits h l AL hAL fun e => by have := (mem_filter.mp e).2; omega
      have hVM : ((M (C l) ∩ AL.biUnion U).card : ℤ) ≤ 4 * v := by
        exact_mod_cast (card_le_card (inter_subset_inter_right (M_sub _))).trans hV
      have hord : -((w : ℤ) * (4 * v))
          ≤ w * ((P (C l) ∩ AL.biUnion U).card - (M (C l) ∩ AL.biUnion U).card) := by
        have : (0 : ℤ) ≤ (P (C l) ∩ AL.biUnion U).card := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left (show -(4 * (v : ℤ)) ≤
          (P (C l) ∩ AL.biUnion U).card - (M (C l) ∩ AL.biUnion U).card by linarith) hw0
        linarith
      have hm9 : ∀ j, ((M (C l) ∩ Rj τ z C j).card : ℤ) ≤ 9 := fun j => by
        exact_mod_cast hit_short h hls j
      have hp0 : ∀ j, (0 : ℤ) ≤ (P (C l) ∩ Rj τ z C j).card := fun j => Nat.cast_nonneg _
      have hsum : (B : ℤ) - v * 36 ≤ ∑ j ∈ AS, ∑ i, sgnv (C l).1 (C l).2 i * Y τ z B C j i := by
        calc (B : ℤ) - v * 36 ≤ B - AS.card * 36 := by gcongr
          _ = ∑ j ∈ AS, ((if j = l then (B : ℤ) else 0) - 36) := by
              rw [sum_sub_distrib, sum_ite_eq' AS l, if_pos hlAS, sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum fun j hj => by
              rw [ip_Y]
              have a1 := hm9 j; have a2 := hp0 j
              by_cases e : j = l
              · subst e
                have hp := pos_mem (h.g0 j)
                rw [if_pos rfl, if_pos hp, if_neg fun e => PM _ hp e]; linarith
              · have := h.g5 j l e (hASs j hj) hls
                rw [if_neg e, if_neg fun e => this (P_sub _ e), if_neg fun e => this (M_sub _ e)]
                linarith
      have h3 : ((S (C l)).card : ℤ) ≤ z₁ := by exact_mod_cast h.g3 l hls
      have n2' : (z₁ + 2 * (4 * v * w + 36 * v) : ℤ) ≤ 2 * B := by exact_mod_cast n2
      nlinarith
    · -- long target
      have hll := not_lt.mp hls
      obtain ⟨hUs, hUc⟩ := hU l hll
      have hlAL : l ∈ AL := mem_filter.mpr ⟨hlA, hll⟩
      have hV := card_long_hits h l (AL.erase l) ((card_erase_le).trans hAL) (by simp)
      have hP : (s : ℤ) ≤ (P (C l) ∩ AL.biUnion U).card := by
        rw [← hUc]
        exact_mod_cast card_le_card fun i hi =>
          mem_inter.mpr ⟨hUs hi, mem_biUnion.mpr ⟨l, hlAL, hi⟩⟩
      have hM : ((M (C l) ∩ AL.biUnion U).card : ℤ) ≤ 4 * v := by
        refine le_trans ?_ (show (((S (C l) ∩ (AL.erase l).biUnion U).card : ℕ) : ℤ) ≤ 4 * v by
          exact_mod_cast hV)
        exact_mod_cast card_le_card fun i hi => by
          obtain ⟨h1, h2⟩ := mem_inter.mp hi
          obtain ⟨j, hj, h3⟩ := mem_biUnion.mp h2
          refine mem_inter.mpr ⟨M_sub _ h1, mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨fun e => ?_, hj⟩, h3⟩⟩
          rw [e] at h3; exact PM _ (hUs h3) h1
      have hord := mul_le_mul_of_nonneg_left (show (s : ℤ) - 4 * v ≤
        (P (C l) ∩ AL.biUnion U).card - (M (C l) ∩ AL.biUnion U).card by linarith) hw0
      have hu : ((S (C l)).card : ℤ) ≤ u := by exact_mod_cast h.gu l
      have hsum := keyL AS (B + 4 * u) subset_rfl (by positivity) fun j hj => by
        rw [ip_Y]
        have a1 : ((M (C l) ∩ Rj τ z C j).card : ℤ) ≤ u := by
          exact_mod_cast (card_le_card (inter_subset_left.trans (M_sub _))).trans (h.gu l)
        have a2 : (0 : ℤ) ≤ (P (C l) ∩ Rj τ z C j).card := Nat.cast_nonneg _
        split_ifs <;> linarith
      have n1' : (u + 2 * (8 * v * w + v * (B + 4 * u)) : ℤ) ≤ 2 * (w * s) := by exact_mod_cast n1
      have : (0:ℤ) ≤ v * w := by positivity
      linarith

end SuperGap.Sgn
