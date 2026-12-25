import SuperGap.SharpProb
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem D, part 3: the failure probability of the network, assembled

`thresholdD_main`: the probability that the network of Theorem D reads some active set wrongly is
at most the probability that some pattern is all zeros, plus an explicit sum of small terms.
There is no lower bound on the density in the hypotheses.
-/

section SharpMain
variable {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ]
open Classical

/-- Reserved positions: all ones of all short patterns. -/
def Fres (tS : ℕ) (c : κ → Fin n → Bool) : Finset (Fin n) :=
  (univ.filter fun j => ones (c j) < tS).biUnion fun j => spt (c j)

/-- The same without pattern `j₀`. -/
def Fex (tS : ℕ) (c : κ → Fin n → Bool) (j₀ : κ) : Finset (Fin n) :=
  (univ.filter fun j => ones (c j) < tS ∧ j ≠ j₀).biUnion fun j => spt (c j)

/-- Positions chosen by feature `k`. -/
def UD (tS s : ℕ) (off : κ → Fin n) (π : Equiv.Perm κ) (c : κ → Fin n → Bool) (k : κ) :
    Finset (Fin n) :=
  if ones (c (π k)) < tS then spt (c (π k)) else firstS s (off k) (offm (Fres tS c) (c (π k)))

def CorrectD (tS s θ : ℕ) (w : ℤ) (off : κ → Fin n) (π : Equiv.Perm κ)
    (c h : κ → Fin n → Bool) (A : Finset κ) : Prop :=
  ∀ j, thr (youtD (Fres tS c) (UD tS s off π c) (fun k => supp (h k)) θ w A) (c j)
    ↔ j ∈ A.image π

/-- Positions that long targets of `A` other than `j` would choose, avoiding `Fex j`. -/
def UL (tS s : ℕ) (off : κ → Fin n) (π : Equiv.Perm κ) (Aj : Finset κ × κ)
    (c : κ → Fin n → Bool) : Finset (Fin n) :=
  (Aj.1.filter fun k => π k ≠ Aj.2).biUnion fun k =>
    if ones (c (π k)) < tS then ∅ else firstS s (off k) (offm (Fex tS c Aj.2) (c (π k)))

/-- Ones of the short targets of `A` other than `j`. -/
def US (tS : ℕ) (π : Equiv.Perm κ) (Aj : Finset κ × κ) (c : κ → Fin n → Bool) :
    Finset (Fin n) :=
  (Aj.1.filter fun k => π k ≠ Aj.2).biUnion fun k =>
    if ones (c (π k)) < tS then spt (c (π k)) else ∅

lemma Fex_dep (tS : ℕ) (j : κ) (c c' : κ → Fin n → Bool) (h : ∀ k, k ≠ j → c k = c' k) :
    Fex tS c j = Fex tS c' j := by
  ext i; simp only [Fex, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h3⟩; exact ⟨k, ⟨by rwa [← h k h2], h2⟩, by rwa [← h k h2]⟩
  · rintro ⟨k, ⟨h1, h2⟩, h3⟩; exact ⟨k, ⟨by rwa [h k h2], h2⟩, by rwa [h k h2]⟩

lemma Fex_long (tS : ℕ) (j : κ) (c : κ → Fin n → Bool) (h : tS ≤ ones (c j)) :
    Fex tS c j = Fres tS c := by
  unfold Fex Fres; congr 1; ext k
  simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
  rintro h1 rfl; omega

lemma Fex_card (tS N : ℕ) (j : κ) (c : κ → Fin n → Bool)
    (h : (univ.filter fun j => ones (c j) < tS).card ≤ N) : (Fex tS c j).card ≤ N * tS := by
  unfold Fex
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _k ∈ univ.filter (fun k => ones (c k) < tS ∧ k ≠ j), tS :=
        sum_le_sum fun k hk => (mem_filter.mp hk).2.1.le
    _ ≤ N * tS := by
        rw [sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((card_le_card ?_).trans h)
        exact fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.1⟩

/-- The bad events for the output code, except the zero pattern. -/
def BadC (tS s r r₀ r₁ N u v t : ℕ) (off : κ → Fin n) (π : Equiv.Perm κ)
    (𝒜 : Finset (Finset κ)) (c : κ → Fin n → Bool) : Prop :=
  (∃ j ∈ (univ : Finset κ), u < ones (c j)) ∨
  (N < (univ.filter fun j => ones (c j) < tS).card) ∨
  (∃ ij ∈ (univ : Finset κ).offDiag, ones (c ij.1) < tS ∧ ones (c ij.2) < tS ∧
    ¬ Disjoint (spt (c ij.1)) (spt (c ij.2))) ∨
  (∃ j ∈ (univ : Finset κ), (Fex tS c j).card ≤ N * tS ∧ r + 1 ≤ (spt (c j) ∩ Fex tS c j).card) ∨
  (∃ Aj ∈ 𝒜 ×ˢ (univ : Finset κ), (UL tS s off π Aj c).card ≤ v * s ∧
    r₀ + 1 ≤ (spt (c Aj.2) ∩ UL tS s off π Aj c).card) ∨
  (∃ Aj ∈ 𝒜 ×ˢ (univ : Finset κ), (US tS π Aj c).card ≤ v * tS ∧
    r₁ + 1 ≤ (spt (c Aj.2) ∩ US tS π Aj c).card) ∨
  (∃ i ∈ (univ : Finset (Fin n)), t ≤ load (s + r) off π c i)

def BadH (θ hmax : ℕ) (h : κ → Fin n → Bool) : Prop :=
  ∃ k ∈ (univ : Finset κ), ones (h k) < θ ∨ hmax < ones (h k)

def BadF (tS s θ R : ℕ) (off : κ → Fin n) (π : Equiv.Perm κ) (𝒜 : Finset (Finset κ))
    (c h : κ → Fin n → Bool) : Prop :=
  ∃ Ai ∈ 𝒜 ×ˢ (univ : Finset (Fin n)), Ai.2 ∉ Ai.1.biUnion (UD tS s off π c) ∧
    θ ≤ ∑ k ∈ Ai.1, ((univ.filter fun i => h k i = true) ∩
      row (UD tS s off π c) (fun k => supp (h k)) Ai.2).card ∧
    (row (UD tS s off π c) (fun k => supp (h k)) Ai.2).card ≤ R

/-- On the good events every active set is read correctly. -/
theorem goodD {tS s θ hmax r r₀ r₁ N u v t : ℕ} {w : ℤ} (off : κ → Fin n) (π : Equiv.Perm κ)
    (𝒜 : Finset (Finset κ)) (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ v)
    (hw1 : (u : ℤ) ≤ 2 * s * w) (hw2 : 2 * ((r₀ : ℤ) * w + r₁) < tS) (hw0 : 0 < w)
    (hsr : s + r ≤ tS) (ht : 0 < t) (c h : κ → Fin n → Bool)
    (g0 : ∀ j, 0 < ones (c j)) (gC : ¬ BadC tS s r r₀ r₁ N u v t off π 𝒜 c)
    (gH : ¬ BadH θ hmax h) (gF : ¬ BadF tS s θ (t * hmax) off π 𝒜 c h) :
    ∀ A ∈ 𝒜, CorrectD tS s θ w off π c h A := by
  intro A hA j₀
  simp only [BadC, not_or] at gC
  obtain ⟨gu, gN, g5, g6, gL, gS, g4⟩ := gC
  push_neg at gu gN g4
  have gu' : ∀ j, ones (c j) ≤ u := fun j => gu j (mem_univ j)
  have gh1 : ∀ k, θ ≤ ones (h k) := fun k => by
    by_contra hc; exact gH ⟨k, mem_univ k, Or.inl (not_le.mp hc)⟩
  have gh2 : ∀ k, ones (h k) ≤ hmax := fun k => by
    by_contra hc; exact gH ⟨k, mem_univ k, Or.inr (not_le.mp hc)⟩
  have h5 : ∀ i j, i ≠ j → ones (c i) < tS → ones (c j) < tS →
      Disjoint (spt (c i)) (spt (c j)) := fun i j hij hi hj => by
    by_contra hc; exact g5 ⟨(i, j), by simp [hij], hi, hj, hc⟩
  have h6 : ∀ j, tS ≤ ones (c j) → (spt (c j) ∩ Fres tS c).card ≤ r := fun j hj => by
    by_contra hc
    refine g6 ⟨j, mem_univ j, Fex_card tS N j c gN, ?_⟩
    rw [Fex_long tS j c hj]; omega
  set U := UD tS s off π c
  have hUshort : ∀ k, ones (c (π k)) < tS → U k = spt (c (π k)) := fun k hk => by
    simp only [U, UD, if_pos hk]
  have hUlong : ∀ k, tS ≤ ones (c (π k)) →
      U k = firstS s (off k) (offm (Fres tS c) (c (π k))) := fun k hk => by
    simp only [U, UD, if_neg (not_lt.mpr hk)]
  have hoff : ∀ x : Fin n → Bool, (univ.filter fun i => offm (Fres tS c) x i = true)
      = spt x \ Fres tS c := fun x => by
    ext i; simp [offm, spt]
  have hlong : ∀ k, tS ≤ ones (c (π k)) →
      U k ⊆ spt (c (π k)) ∧ s ≤ (U k).card ∧ Disjoint (U k) (Fres tS c) := by
    intro k hk
    rw [hUlong k hk]
    have hsub := firstS_sub s (off k) (offm (Fres tS c) (c (π k)))
    rw [hoff] at hsub
    refine ⟨hsub.trans sdiff_subset, ?_, ?_⟩
    · refine card_firstS_ge s (off k) _ ?_
      rw [hoff]
      have h1 := card_sdiff_add_card_inter (spt (c (π k))) (Fres tS c)
      have h2 := h6 (π k) hk
      rw [card_spt] at h1; omega
    · exact disjoint_of_subset_left hsub sdiff_disjoint
  have hFr : ∀ j, ones (c j) < tS → spt (c j) ⊆ Fres tS c := fun j hj i hi =>
    mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, hi⟩
  -- loads
  have hloadD : ∀ i, (univ.filter fun k => i ∈ U k).card ≤ t := by
    intro i
    by_cases hi : i ∈ Fres tS c
    · refine le_trans (card_le_one.mpr fun a ha b hb => ?_) ht
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have key : ∀ k, i ∈ U k → ones (c (π k)) < tS := fun k hk => by
        by_contra hc
        exact disjoint_left.mp (hlong k (not_lt.mp hc)).2.2 hk hi
      by_contra hab
      have hd := h5 (π a) (π b) (fun e => hab (π.injective e)) (key a ha) (key b hb)
      rw [hUshort a (key a ha)] at ha; rw [hUshort b (key b hb)] at hb
      exact disjoint_left.mp hd ha hb
    · refine le_trans (card_le_card fun k hk => ?_) (g4 i (mem_univ i)).le
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      have hkl : tS ≤ ones (c (π k)) := by
        by_contra hc
        rw [hUshort k (not_le.mp hc)] at hk
        exact hi (hFr _ (not_le.mp hc) hk)
      rw [hUlong k hkl] at hk
      exact firstS_offm s r (off k) (Fres tS c) (c (π k)) (h6 _ hkl) hk
  have hE2 : ∀ i, i ∉ A.biUnion U → aval U (fun k => supp (h k)) A i < θ := by
    intro i hi
    by_contra hge; push_neg at hge
    apply gF
    refine ⟨(A, i), mem_product.mpr ⟨hA, mem_univ i⟩, hi, ?_, ?_⟩
    · rw [aval_eq] at hge
      have : (θ : ℤ) ≤ ((∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩
          row U (fun k => supp (h k)) i).card : ℕ) : ℤ) := by push_cast; exact hge
      exact_mod_cast this
    · exact (row_card_le U h i hmax gh2).trans (Nat.mul_le_mul_right hmax (hloadD i))
  have hAv := h𝒜 A hA
  refine decodeD c π U (fun k => supp (h k)) (Fres tS c) (K := θ) (s := s) (r₀ := r₀)
    (r₁ := r₁) (tS := tS) (u := u) (w := w) gh1 A hE2 g0 gu' hlong hUshort hFr h5 ?_ ?_
    hw1 hw2 hw0 j₀
  · intro j hj hjl
    by_contra hc
    refine gL ⟨(A, j), mem_product.mpr ⟨hA, mem_univ j⟩, ?_, ?_⟩
    · unfold UL
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _k ∈ A.filter (fun k => π k ≠ j), s := sum_le_sum fun k _ => by
            split_ifs
            · simp
            · exact card_firstS_le s (off k) _
        _ ≤ v * s := by
            rw [sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right s ((card_filter_le _ _).trans hAv)
    · refine le_trans (not_le.mp hc) (card_le_card (inter_subset_inter_left ?_))
      intro i hi
      obtain ⟨k, hk, hik⟩ := mem_biUnion.mp hi
      obtain ⟨hkA, hkl⟩ := mem_filter.mp hk
      refine mem_biUnion.mpr ⟨k, mem_filter.mpr
        ⟨hkA, fun e => hj (mem_image.mpr ⟨k, hkA, e⟩)⟩, ?_⟩
      dsimp only
      rw [if_neg (not_lt.mpr hkl), Fex_long tS j c hjl, ← hUlong k hkl]; exact hik
  · intro j hj hjl
    by_contra hc
    refine gS ⟨(A, j), mem_product.mpr ⟨hA, mem_univ j⟩, ?_, ?_⟩
    · unfold US
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _k ∈ A.filter (fun k => π k ≠ j), tS := sum_le_sum fun k _ => by
            split_ifs with q
            · exact q.le
            · simp
        _ ≤ v * tS := by
            rw [sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right tS ((card_filter_le _ _).trans hAv)
    · refine le_trans (not_le.mp hc) (card_le_card (inter_subset_inter_left ?_))
      intro i hi
      obtain ⟨k, hk, hik⟩ := mem_biUnion.mp hi
      obtain ⟨hkA, hks⟩ := mem_filter.mp hk
      refine mem_biUnion.mpr ⟨k, mem_filter.mpr
        ⟨hkA, fun e => hj (mem_image.mpr ⟨k, hkA, e⟩)⟩, ?_⟩
      rw [if_pos hks, ← hUshort k hks]; exact hik

/-- Sum of the output-code terms. -/
noncomputable def errC (m n A tS s r r₀ r₁ N v t F : ℕ) (p T Tu : ℝ) : ℝ :=
  m * Tu + m * T / N + (m * m : ℕ) * (n * (3 * p * T) ^ 2)
    + m * (((N * tS).choose (r + 1) : ℝ) * p ^ (r + 1))
    + (A * m : ℕ) * (((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1))
    + (A * m : ℕ) * (((v * tS).choose (r₁ + 1) : ℝ) * p ^ (r₁ + 1))
    + n * (Real.exp (F * (s + r : ℕ)) / 2 ^ t)

theorem Pr_BadC {p l b : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) (hb : 1 ≤ b)
    {tS s r r₀ r₁ N u v t F : ℕ} (hN : 0 < N) (off : κ → Fin n)
    (hF : ∀ o, (univ.filter fun k => off k = o).card ≤ F) (π : Equiv.Perm κ)
    (𝒜 : Finset (Finset κ)) :
    Pr p (BadC tS s r r₀ r₁ N u v t off π 𝒜)
      ≤ errC (Fintype.card κ) n 𝒜.card tS s r r₀ r₁ N v t F p
          (Real.exp (p * n * (l - 1)) / l ^ tS) (Real.exp (p * n * (b - 1)) / b ^ (u + 1)) := by
  set T := Real.exp (p * n * (l - 1)) / l ^ tS
  set Tu := Real.exp (p * n * (b - 1)) / b ^ (u + 1)
  have e1 : Pr p (fun c : κ → Fin n → Bool => ∃ j ∈ (univ : Finset κ), u < ones (c j))
      ≤ Fintype.card κ * Tu := by
    rw [← card_univ (α := κ)]
    refine Pr_ex_le h0 h1 univ (fun j c => u < ones (c j)) Tu fun j _ => ?_
    rw [Pr_col p j (fun x => u < ones x)]
    have := tail_hi (δ := Fin n) h0 h1 hb u
    rw [Fintype.card_fin] at this
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) this
    congr 1; split_ifs <;> rfl
  have hT : ∑ x : Fin n → Bool, wt p x * (if ones x < tS then 1 else 0) ≤ T := by
    have := tail_lo (δ := Fin n) h0 h1 hl0 hl1 tS
    rwa [Fintype.card_fin] at this
  have e2 := Pr_many_short (κ := κ) h0 h1 tS N hN hT
  have e3 : Pr p (fun c : κ → Fin n → Bool => ∃ ij ∈ (univ : Finset κ).offDiag,
      ones (c ij.1) < tS ∧ ones (c ij.2) < tS ∧ ¬ Disjoint (spt (c ij.1)) (spt (c ij.2)))
      ≤ (Fintype.card κ * Fintype.card κ : ℕ) * (n * (3 * p * T) ^ 2) := by
    have hpos : ∀ i : Fin n, ∑ x : Fin n → Bool,
        wt p x * (if ones x < tS ∧ x i = true then 1 else 0) ≤ 3 * p * T := fun i => by
      have := tail_pos (δ := Fin n) h0 h1 hl0 hl1 tS i
      rwa [Fintype.card_fin] at this
    refine (Pr_ex_le h0 h1 (univ : Finset κ).offDiag
      (fun ij c => ones (c ij.1) < tS ∧ ones (c ij.2) < tS ∧
        ¬ Disjoint (spt (c ij.1)) (spt (c ij.2))) (n * (3 * p * T) ^ 2) ?_).trans ?_
    · rintro ⟨i, j⟩ hij
      have := Pr_pair h0 h1 tS hpos i j (mem_offDiag.mp hij).2.2
      rwa [Fintype.card_fin] at this
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [offDiag_card, card_univ]; exact_mod_cast Nat.sub_le _ _
  have e4 : Pr p (fun c : κ → Fin n → Bool => ∃ j ∈ (univ : Finset κ),
      (Fex tS c j).card ≤ N * tS ∧ r + 1 ≤ (spt (c j) ∩ Fex tS c j).card)
      ≤ Fintype.card κ * (((N * tS).choose (r + 1) : ℝ) * p ^ (r + 1)) := by
    rw [← card_univ (α := κ)]
    exact Pr_ex_le h0 h1 univ (fun j c => (Fex tS c j).card ≤ N * tS ∧
      r + 1 ≤ (spt (c j) ∩ Fex tS c j).card) _ fun j _ =>
        Pr_share h0 h1 j (fun c => Fex tS c j) (fun c c' h => Fex_dep tS j c c' h) _ _
  have e5 : Pr p (fun c : κ → Fin n → Bool => ∃ Aj ∈ 𝒜 ×ˢ (univ : Finset κ),
      (UL tS s off π Aj c).card ≤ v * s ∧ r₀ + 1 ≤ (spt (c Aj.2) ∩ UL tS s off π Aj c).card)
      ≤ (𝒜.card * Fintype.card κ : ℕ) * (((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1)) := by
    rw [← card_univ (α := κ), ← card_product]
    refine Pr_ex_le h0 h1 _ (fun Aj c => (UL tS s off π Aj c).card ≤ v * s ∧
      r₀ + 1 ≤ (spt (c Aj.2) ∩ UL tS s off π Aj c).card) _ fun Aj _ =>
        Pr_share h0 h1 Aj.2 (fun c => UL tS s off π Aj c) (fun c c' h => ?_) _ _
    unfold UL
    refine biUnion_congr rfl fun k hk => ?_
    rw [h (π k) (mem_filter.mp hk).2, Fex_dep tS Aj.2 c c' h]
  have e6 : Pr p (fun c : κ → Fin n → Bool => ∃ Aj ∈ 𝒜 ×ˢ (univ : Finset κ),
      (US tS π Aj c).card ≤ v * tS ∧ r₁ + 1 ≤ (spt (c Aj.2) ∩ US tS π Aj c).card)
      ≤ (𝒜.card * Fintype.card κ : ℕ) * (((v * tS).choose (r₁ + 1) : ℝ) * p ^ (r₁ + 1)) := by
    rw [← card_univ (α := κ), ← card_product]
    refine Pr_ex_le h0 h1 _ (fun Aj c => (US tS π Aj c).card ≤ v * tS ∧
      r₁ + 1 ≤ (spt (c Aj.2) ∩ US tS π Aj c).card) _ fun Aj _ =>
        Pr_share h0 h1 Aj.2 (fun c => US tS π Aj c) (fun c c' h => ?_) _ _
    unfold US
    refine biUnion_congr rfl fun k hk => ?_
    rw [h (π k) (mem_filter.mp hk).2]
  have e7 := Pr_load (κ := κ) h0 h1 (s + r) off F hF π t
  unfold errC BadC
  refine (Pr_or h0 h1 _ _).trans ?_
  have o1 := Pr_or h0 h1 (fun c : κ → Fin n → Bool => N < (univ.filter fun j => ones (c j) < tS).card)
  refine (add_le_add e1 ((Pr_or h0 h1 _ _).trans (add_le_add e2 ((Pr_or h0 h1 _ _).trans
    (add_le_add e3 ((Pr_or h0 h1 _ _).trans (add_le_add e4 ((Pr_or h0 h1 _ _).trans
      (add_le_add e5 ((Pr_or h0 h1 _ _).trans (add_le_add e6 e7))))))))))).trans ?_
  linarith

theorem Pr_BadH {q l b : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) (hb : 1 ≤ b)
    (θ hmax : ℕ) :
    Pr q (BadH (n := n) (κ := κ) θ hmax) ≤ Fintype.card κ *
      (Real.exp (q * n * (l - 1)) / l ^ θ + Real.exp (q * n * (b - 1)) / b ^ (hmax + 1)) := by
  rw [← card_univ (α := κ)]
  refine Pr_ex_le h0 h1 univ (fun k h => ones (h k) < θ ∨ hmax < ones (h k)) _ fun k _ => ?_
  refine (Pr_or h0 h1 _ _).trans (add_le_add ?_ ?_)
  · rw [Pr_col q k (fun x => ones x < θ)]
    have := tail_lo (δ := Fin n) h0 h1 hl0 hl1 θ
    rw [Fintype.card_fin] at this
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) this
    congr 1; split_ifs <;> rfl
  · rw [Pr_col q k (fun x => hmax < ones x)]
    have := tail_hi (δ := Fin n) h0 h1 hb hmax
    rw [Fintype.card_fin] at this
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) this
    congr 1; split_ifs <;> rfl

/-- Probability for an independent pair (output code, input code). -/
noncomputable def Pr2 (p q : ℝ) (R : (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop) : ℝ :=
  ∑ c : κ → Fin n → Bool, Wt p c * Pr q (R c)

lemma Pr_const {q : ℝ} (P : Prop) :
    Pr q (fun _ : κ → Fin n → Bool => P) = if P then 1 else 0 := by
  unfold Pr; rw [← sum_mul, Wt_sum, one_mul]

/-- **Theorem D, assembled.** -/
theorem thresholdD_main {p q l b l' b' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) (hb : 1 ≤ b) (hl0' : 0 < l') (hl1' : l' ≤ 1)
    (hb' : 1 ≤ b') {tS s θ hmax r r₀ r₁ N u v t F : ℕ} {w : ℤ} (hN : 0 < N) (off : κ → Fin n)
    (hF : ∀ o, (univ.filter fun k => off k = o).card ≤ F) (π : Equiv.Perm κ)
    (𝒜 : Finset (Finset κ)) (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ v)
    (hw1 : (u : ℤ) ≤ 2 * s * w) (hw2 : 2 * ((r₀ : ℤ) * w + r₁) < tS) (hw0 : 0 < w)
    (hsr : s + r ≤ tS) (ht : 0 < t) :
    Pr2 p q (fun c h => ∃ A ∈ 𝒜, ¬ CorrectD tS s θ w off π c h A)
      ≤ Pr p (fun c : κ → Fin n → Bool => ∃ j, ones (c j) = 0)
        + errC (Fintype.card κ) n 𝒜.card tS s r r₀ r₁ N v t F p
            (Real.exp (p * n * (l - 1)) / l ^ tS) (Real.exp (p * n * (b - 1)) / b ^ (u + 1))
        + Fintype.card κ * (Real.exp (q * n * (l' - 1)) / l' ^ θ
            + Real.exp (q * n * (b' - 1)) / b' ^ (hmax + 1))
        + (𝒜.card * n : ℕ) * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ) := by
  have eC := Pr_BadC (κ := κ) hp0 hp1 hl0 hl1 hb (tS := tS) (s := s) (r := r) (r₀ := r₀)
    (r₁ := r₁) (N := N) (u := u) (v := v) (t := t) (F := F) hN off hF π 𝒜
  have eH := Pr_BadH (n := n) (κ := κ) hq0 hq1 hl0' hl1' hb' θ hmax
  set fH := (Fintype.card κ : ℝ) * (Real.exp (q * n * (l' - 1)) / l' ^ θ
            + Real.exp (q * n * (b' - 1)) / b' ^ (hmax + 1))
  set fF := ((𝒜.card * n : ℕ) : ℝ) * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ)
  have hpt : ∀ c : κ → Fin n → Bool,
      Pr q (fun h => ∃ A ∈ 𝒜, ¬ CorrectD tS s θ w off π c h A)
        ≤ (if ∃ j, ones (c j) = 0 then 1 else 0)
          + (if BadC tS s r r₀ r₁ N u v t off π 𝒜 c then 1 else 0) + (fH + fF) := by
    intro c
    have hF' := Pr_false hq0 hq1 (UD tS s off π c) 𝒜 h𝒜 θ (t * hmax)
    refine (Pr_mono hq0 hq1 (Q := fun h => (∃ j, ones (c j) = 0) ∨
      (BadC tS s r r₀ r₁ N u v t off π 𝒜 c ∨
        (BadH θ hmax h ∨ BadF tS s θ (t * hmax) off π 𝒜 c h))) ?_).trans ?_
    · rintro h ⟨A, hA, hnc⟩
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨z0, z1, z2, z3⟩ := hcon
      push_neg at z0
      exact hnc (goodD off π 𝒜 h𝒜 hw1 hw2 hw0 hsr ht c h (fun j => Nat.pos_of_ne_zero (z0 j))
        z1 z2 z3 A hA)
    · refine (Pr_or hq0 hq1 _ _).trans ?_
      rw [Pr_const, add_assoc]
      refine add_le_add (le_of_eq (by split_ifs <;> rfl)) ((Pr_or hq0 hq1 _ _).trans ?_)
      rw [Pr_const]
      exact add_le_add le_rfl ((Pr_or hq0 hq1 _ _).trans (add_le_add eH hF'))
  unfold Pr2
  refine (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt c) (Wt_nn hp0 hp1 c)).trans ?_
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, ← sum_mul, Wt_sum, one_mul, one_mul]
  have a1 : ∑ c : κ → Fin n → Bool, Wt p c * (if ∃ j, ones (c j) = 0 then (1 : ℝ) else 0)
      = Pr p (fun c : κ → Fin n → Bool => ∃ j, ones (c j) = 0) := by
    rw [Pr_eq]
  have a2 : ∑ c : κ → Fin n → Bool, Wt p c *
      (if BadC tS s r r₀ r₁ N u v t off π 𝒜 c then (1 : ℝ) else 0)
      = Pr p (BadC tS s r r₀ r₁ N u v t off π 𝒜) := rfl
  rw [a1, a2]; linarith

end SharpMain
end SuperGap
