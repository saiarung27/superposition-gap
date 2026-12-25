import SuperGap.EdgeBlock
open Finset
namespace SuperGap.Edge
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Stacking at every density, part 3: random codes and the limit theorem

* `good_of_events`: on simple events a 0/1 code without a zero pattern has a good format.
* `stacking_sharp`: at every density up to `(log m)²`, arbitrarily deep stacks at width
  `O(√(m log m))` work with probability at least `(1 - (1-p)^d)^m - o(1)`.
* `stacking_upper`: nothing does better.
-/

section Prob
variable {d : ℕ} [NeZero d] {κ : Type} [Fintype κ] [DecidableEq κ]
open Classical

/-- A nonempty set of at most `s` elements is the image of a map from `Fin s`. -/
lemma exists_enum {s : ℕ} (U : Finset (Fin d)) (hne : U.Nonempty) (hU : U.card ≤ s) :
    ∃ f : Fin s → Fin d, univ.image f = U := by
  obtain ⟨u₀, hu₀⟩ := hne
  refine ⟨fun σ => if h : σ.val < U.card then U.orderEmbOfFin rfl ⟨σ.val, h⟩ else u₀, ?_⟩
  ext i
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    split_ifs with h
    · exact orderEmbOfFin_mem _ _ _
    · exact hu₀
  · intro hi
    have : i ∈ Set.range (U.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
    obtain ⟨⟨x, hx⟩, rfl⟩ := this
    exact ⟨⟨x, hx.trans_le hU⟩, by simp [hx]⟩

/-- Positions of feature `k`, with the reserved set computed without pattern `j`. -/
def Upos (tS s : ℕ) (c : κ → Fin d → Bool) (j k : κ) : Finset (Fin d) :=
  if ones (c k) < tS then firstS s 0 (c k) else firstS s 0 (offm (Fex tS c j) (c k))

/-- The events (all but the absence of zero patterns). -/
def BadE (tS s N u : ℕ) (c : κ → Fin d → Bool) : Prop :=
  (∃ j ∈ (univ : Finset κ), u < ones (c j)) ∨
  (N < (univ.filter fun j => ones (c j) < tS).card) ∨
  (∃ ij ∈ (univ : Finset κ).offDiag, ones (c ij.1) < tS ∧ ones (c ij.2) < tS ∧
    ¬ Disjoint (spt (c ij.1)) (spt (c ij.2))) ∨
  (∃ j ∈ (univ : Finset κ), (Fex tS c j).card ≤ N * tS ∧ 3 + 1 ≤ (spt (c j) ∩ Fex tS c j).card) ∨
  (∃ z ∈ (univ : Finset κ).offDiag, (Upos tS s c z.1 z.2).card ≤ s ∧
    4 + 1 ≤ (spt (c z.1) ∩ Upos tS s c z.1 z.2).card)

theorem good_of_events {tS s N u v w : ℕ} (c : κ → Fin d → Bool)
    (g0 : ∀ j, 0 < ones (c j)) (gB : ¬ BadE tS s N u c)
    (hs : s + 3 ≤ tS) (hi : u ≤ 2 * s * w) (lo : 2 * (v * 4 * w) < tS) (sep : v * 4 < s)
    (hw : 1 ≤ w) :
    ∃ E : κ → Fin s → Fin d, Good c E v w ∧ ∀ j σ, c j (E j σ) = true := by
  simp only [BadE, not_or] at gB
  obtain ⟨gu, gN, g5, g6, g7⟩ := gB
  push_neg at gu gN
  have gu' : ∀ j, ones (c j) ≤ u := fun j => gu j (mem_univ j)
  have h5 : ∀ i j, i ≠ j → ones (c i) < tS → ones (c j) < tS →
      Disjoint (spt (c i)) (spt (c j)) := fun i j hij hi hj => by
    by_contra hc; exact g5 ⟨(i, j), by simp [hij], hi, hj, hc⟩
  have h6 : ∀ j, tS ≤ ones (c j) → (spt (c j) ∩ Fres tS c).card ≤ 3 := fun j hj => by
    by_contra hc
    refine g6 ⟨j, mem_univ j, Fex_card tS N j c gN, ?_⟩
    rw [Fex_long tS j c hj]; omega
  set U : κ → Finset (Fin d) := fun k =>
    if ones (c k) < tS then firstS s 0 (c k) else firstS s 0 (offm (Fres tS c) (c k)) with hU
  have hoff : ∀ x : Fin d → Bool, (univ.filter fun i => offm (Fres tS c) x i = true)
      = spt x \ Fres tS c := fun x => by ext i; simp [offm, spt]
  have hUs : ∀ k, ones (c k) < tS → U k = firstS s 0 (c k) := fun k hk => by simp only [hU, if_pos hk]
  have hUl : ∀ k, tS ≤ ones (c k) → U k = firstS s 0 (offm (Fres tS c) (c k)) := fun k hk => by
    simp only [hU, if_neg (not_lt.mpr hk)]
  have hcard : ∀ k, (U k).card ≤ s := fun k => by
    simp only [hU]; split_ifs <;> exact card_firstS_le s 0 _
  have hlong : ∀ k, tS ≤ ones (c k) →
      U k ⊆ spt (c k) ∧ (U k).card = s ∧ Disjoint (U k) (Fres tS c) := by
    intro k hk
    have hc := hcard k
    rw [hUl k hk] at hc ⊢
    have hsub := firstS_sub s (0 : Fin d) (offm (Fres tS c) (c k))
    rw [hoff] at hsub
    refine ⟨hsub.trans sdiff_subset, le_antisymm hc ?_, disjoint_of_subset_left hsub sdiff_disjoint⟩
    refine card_firstS_ge s 0 _ ?_
    rw [hoff]
    have h1 := card_sdiff_add_card_inter (spt (c k)) (Fres tS c)
    have h2 := h6 k hk
    rw [card_spt] at h1; omega
  have hsub : ∀ k, U k ⊆ spt (c k) := fun k => by
    by_cases hk : ones (c k) < tS
    · rw [hUs k hk]; exact firstS_sub s 0 (c k)
    · exact (hlong k (not_lt.mp hk)).1
  have hread : ∀ k, ones (c k) ≤ 2 * (U k).card * w := by
    intro k
    by_cases hk : ones (c k) < tS
    · by_cases hsk : s ≤ ones (c k)
      · have : s ≤ (U k).card := by rw [hUs k hk]; exact card_firstS_ge s 0 (c k) hsk
        exact (gu' k).trans (hi.trans (by gcongr))
      · have : ones (c k) ≤ (U k).card := by
          rw [hUs k hk]
          have e : firstS s 0 (c k) = spt (c k) := by
            refine subset_antisymm (firstS_sub s 0 (c k)) fun i hi' => ?_
            simp only [firstS, mem_filter, mem_univ, true_and]
            refine ⟨by simpa [spt] using hi', lt_of_le_of_lt (card_le_card ?_) (not_le.mp hsk)⟩
            intro i' h'; simp only [mem_filter, mem_univ, true_and] at h' ⊢; exact h'.1
          rw [e, card_spt]
        nlinarith
    · rw [(hlong k (not_lt.mp hk)).2.1]; exact (gu' k).trans hi
  have hne : ∀ k, (U k).Nonempty := fun k => by
    rw [← card_pos]; by_contra h0
    have := hread k; have := g0 k
    rw [Nat.eq_zero_of_not_pos h0] at *; omega
  have hFr : ∀ j, ones (c j) < tS → spt (c j) ⊆ Fres tS c := fun j hj i hi =>
    mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, hi⟩
  have hsh : ∀ j k, j ≠ k → tS ≤ ones (c j) → (spt (c j) ∩ U k).card ≤ 4 := by
    intro j k hjk hj
    by_contra hc
    refine g7 ⟨(j, k), by simp [hjk], ?_, ?_⟩
    · simp only [Upos]; split_ifs <;> exact card_firstS_le s 0 _
    · have : Upos tS s c j k = U k := by simp only [Upos, hU, Fex_long tS j c hj]
      show 4 + 1 ≤ (spt (c j) ∩ Upos tS s c j k).card
      rw [this]; omega
  have hdis : ∀ j k, j ≠ k → ones (c j) < tS → spt (c j) ∩ U k = ∅ := by
    intro j k hjk hj
    rw [← disjoint_iff_inter_eq_empty]
    by_cases hk : ones (c k) < tS
    · exact disjoint_of_subset_right (hsub k) (h5 j k hjk hj hk)
    · exact disjoint_of_subset_left (hFr j hj) (hlong k (not_lt.mp hk)).2.2.symm
  choose E hE using fun k => exists_enum (U k) (hne k) (hcard k)
  have hself : ∀ j, spt (c j) ∩ U j = U j := fun j => inter_eq_right.mpr (hsub j)
  have hinner : ∀ (A : Finset κ) j, ∑ i, (if c j i then rep E w A i else 0)
      = w * ∑ k ∈ A, ((spt (c j) ∩ U k).card : ℤ) := by
    intro A j
    have h1 : ∀ i, (if c j i then rep E w A i else 0)
        = w * ∑ k ∈ A, (if i ∈ spt (c j) ∩ U k then (1 : ℤ) else 0) := by
      intro i
      have hs : i ∈ spt (c j) ↔ c j i = true := by simp [spt]
      by_cases hx : c j i = true
      · simp only [hx, if_true, rep, mem_inter, hs, true_and, hE]
      · simp only [hx, mem_inter, hs, false_and, if_false, sum_const_zero, mul_zero]; simp
    simp_rw [h1]
    rw [← mul_sum, sum_comm]; congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_boole]; congr 1; congr 1; ext i; simp
  have h1w : (1 : ℤ) ≤ w := by exact_mod_cast hw
  refine ⟨E, ⟨fun A hA j => ?_, fun A hA j hj => ?_, hw⟩, fun j σ => ?_⟩
  · unfold thr; rw [hinner]
    constructor
    · rintro ⟨-, h2⟩
      by_contra hjA
      by_cases hjs : ones (c j) < tS
      · have : ∑ k ∈ A, ((spt (c j) ∩ U k).card : ℤ) = 0 := sum_eq_zero fun k hk => by
          rw [hdis j k (fun e => hjA (e ▸ hk)) hjs]; simp
        rw [this] at h2
        have := g0 j; simp at h2; omega
      · have h3 : ∑ k ∈ A, ((spt (c j) ∩ U k).card : ℤ) ≤ v * 4 := by
          calc _ ≤ ∑ _k ∈ A, (4 : ℤ) := sum_le_sum fun k hk => by
                exact_mod_cast hsh j k (fun e => hjA (e ▸ hk)) (not_lt.mp hjs)
            _ = A.card * 4 := by rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := by gcongr
        have h4 : ((2 * (v * 4 * w) : ℕ) : ℤ) < ones (c j) := by
          exact_mod_cast lo.trans_le (not_lt.mp hjs)
        push_cast at h4; nlinarith
    · intro hjA
      refine ⟨g0 j, ?_⟩
      have h3 : ((U j).card : ℤ) ≤ ∑ k ∈ A, ((spt (c j) ∩ U k).card : ℤ) := by
        have := single_le_sum (f := fun k => ((spt (c j) ∩ U k).card : ℤ))
          (fun k _ => Nat.cast_nonneg _) hjA
        rw [hself j] at this; exact this
      have h4 : (ones (c j) : ℤ) ≤ 2 * (U j).card * w := by exact_mod_cast hread j
      nlinarith
  · by_contra hn
    have hin : U j ⊆ A.biUnion fun k => spt (c j) ∩ U k := by
      intro i hi'
      have hi2 : i ∈ univ.image (E j) := by rw [hE]; exact hi'
      obtain ⟨σ, -, rfl⟩ := mem_image.mp hi2
      obtain ⟨k, hk, hik⟩ := mem_biUnion.mp (hj σ)
      rw [hE] at hik
      exact mem_biUnion.mpr ⟨k, hk, mem_inter.mpr ⟨hsub j hi', hik⟩⟩
    by_cases hjs : ones (c j) < tS
    · obtain ⟨i, hi'⟩ := hne j
      obtain ⟨k, hk, hik⟩ := mem_biUnion.mp (hin hi')
      rw [hdis j k (fun e => hn (e ▸ hk)) hjs] at hik; simp at hik
    · have h2 := (card_le_card hin).trans card_biUnion_le
      rw [(hlong j (not_lt.mp hjs)).2.1] at h2
      have h3 : ∑ k ∈ A, (spt (c j) ∩ U k).card ≤ A.card * 4 := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun k hk =>
          hsh j k (fun e => hn (e ▸ hk)) (not_lt.mp hjs)
      omega
  · have : E j σ ∈ spt (c j) := hsub j (by rw [← hE]; exact mem_image_of_mem _ (mem_univ σ))
    simpa [spt] using this

lemma Pr_BadE {p l b : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) (hb : 1 ≤ b)
    {tS s N u : ℕ} (hN : 0 < N) :
    Pr p (BadE (d := d) (κ := κ) tS s N u)
      ≤ Fintype.card κ * (Real.exp (p * d * (b - 1)) / b ^ (u + 1))
        + Fintype.card κ * (Real.exp (p * d * (l - 1)) / l ^ tS) / N
        + (Fintype.card κ * Fintype.card κ : ℕ)
            * (d * (3 * p * (Real.exp (p * d * (l - 1)) / l ^ tS)) ^ 2)
        + Fintype.card κ * (((N * tS).choose (3 + 1) : ℝ) * p ^ (3 + 1))
        + (Fintype.card κ * Fintype.card κ : ℕ) * ((s.choose (4 + 1) : ℝ) * p ^ (4 + 1)) := by
  set T := Real.exp (p * d * (l - 1)) / l ^ tS
  have e1 : Pr p (fun c : κ → Fin d → Bool => ∃ j ∈ (univ : Finset κ), u < ones (c j))
      ≤ Fintype.card κ * (Real.exp (p * d * (b - 1)) / b ^ (u + 1)) := by
    rw [← card_univ (α := κ)]
    refine Pr_ex_le h0 h1 univ (fun j c => u < ones (c j)) _ fun j _ => ?_
    rw [Pr_col p j (fun x => u < ones x)]
    have := tail_hi (δ := Fin d) h0 h1 hb u
    rw [Fintype.card_fin] at this
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) this
    congr 1; split_ifs <;> rfl
  have hT : ∑ x : Fin d → Bool, wt p x * (if ones x < tS then 1 else 0) ≤ T := by
    have := tail_lo (δ := Fin d) h0 h1 hl0 hl1 tS
    rwa [Fintype.card_fin] at this
  have e2 := Pr_many_short (κ := κ) h0 h1 tS N hN hT
  have e3 : Pr p (fun c : κ → Fin d → Bool => ∃ ij ∈ (univ : Finset κ).offDiag,
      ones (c ij.1) < tS ∧ ones (c ij.2) < tS ∧ ¬ Disjoint (spt (c ij.1)) (spt (c ij.2)))
      ≤ (Fintype.card κ * Fintype.card κ : ℕ) * (d * (3 * p * T) ^ 2) := by
    have hpos : ∀ i : Fin d, ∑ x : Fin d → Bool,
        wt p x * (if ones x < tS ∧ x i = true then 1 else 0) ≤ 3 * p * T := fun i => by
      have := tail_pos (δ := Fin d) h0 h1 hl0 hl1 tS i
      rwa [Fintype.card_fin] at this
    refine (Pr_ex_le h0 h1 (univ : Finset κ).offDiag
      (fun ij c => ones (c ij.1) < tS ∧ ones (c ij.2) < tS ∧
        ¬ Disjoint (spt (c ij.1)) (spt (c ij.2))) (d * (3 * p * T) ^ 2) ?_).trans ?_
    · rintro ⟨i, j⟩ hij
      have := Pr_pair h0 h1 tS hpos i j (mem_offDiag.mp hij).2.2
      rwa [Fintype.card_fin] at this
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [offDiag_card, card_univ]; exact_mod_cast Nat.sub_le _ _
  have e4 : Pr p (fun c : κ → Fin d → Bool => ∃ j ∈ (univ : Finset κ),
      (Fex tS c j).card ≤ N * tS ∧ 3 + 1 ≤ (spt (c j) ∩ Fex tS c j).card)
      ≤ Fintype.card κ * (((N * tS).choose (3 + 1) : ℝ) * p ^ (3 + 1)) := by
    rw [← card_univ (α := κ)]
    exact Pr_ex_le h0 h1 univ (fun j c => (Fex tS c j).card ≤ N * tS ∧
      3 + 1 ≤ (spt (c j) ∩ Fex tS c j).card) _ fun j _ =>
        Pr_share h0 h1 j (fun c => Fex tS c j) (fun c c' h => Fex_dep tS j c c' h) _ _
  have e5 : Pr p (fun c : κ → Fin d → Bool => ∃ z ∈ (univ : Finset κ).offDiag,
      (Upos tS s c z.1 z.2).card ≤ s ∧ 4 + 1 ≤ (spt (c z.1) ∩ Upos tS s c z.1 z.2).card)
      ≤ (Fintype.card κ * Fintype.card κ : ℕ) * ((s.choose (4 + 1) : ℝ) * p ^ (4 + 1)) := by
    refine (Pr_ex_le h0 h1 (univ : Finset κ).offDiag
      (fun z c => (Upos tS s c z.1 z.2).card ≤ s ∧
        4 + 1 ≤ (spt (c z.1) ∩ Upos tS s c z.1 z.2).card)
      ((s.choose (4 + 1) : ℝ) * p ^ (4 + 1)) fun z hz => ?_).trans ?_
    · exact Pr_share h0 h1 z.1 (fun c => Upos tS s c z.1 z.2) (fun c c' h => by
        have h2 := h z.2 (Ne.symm (mem_offDiag.mp hz).2.2)
        simp only [Upos, h2, Fex_dep tS z.1 c c' h]) s (4 + 1)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [offDiag_card, card_univ]; exact_mod_cast Nat.sub_le _ _
  unfold BadE
  refine ((Pr_or h0 h1 _ _).trans (add_le_add e1 ((Pr_or h0 h1 _ _).trans (add_le_add e2
    ((Pr_or h0 h1 _ _).trans (add_le_add e3 ((Pr_or h0 h1 _ _).trans (add_le_add e4 e5)))))))).trans ?_
  linarith
end Prob

/-- The constant in the width of a block. -/
noncomputable def cBlock (v s : ℕ) : ℕ := (Fintype.card (Fin s → Fin (v * s)) + 1) * (400 * (s + 1) * (v * s + 4))

section Widths

set_option maxRecDepth 20000 in
/-- **All width conditions**, for `n = cBlock v s · N`. -/
theorem block_exists {m d s v w : ℕ} {c : Fin m → Fin d → Bool} {E : Fin m → Fin s → Fin d}
    (hC : Good c E v w) (hs1 : 1 ≤ s) (hv : 1 ≤ v) {h l N : ℕ} (hN : N = 2 ^ h) (hl2 : 2 ≤ l) (hl : l ≤ N)
    (hll : l ^ 2 ≤ 4 * N) (h1 : 2 ^ l * l ≤ 4 * N ^ 2) (hm : 2 * m ≤ 2 ^ l) (hhl : h + 3 ≤ 3 * l)
    (hd : d ≤ 4 * N) (hw2 : w ^ 2 ≤ N) (e₀ : Fin d ↪ Fin (cBlock v s * N)) (π : Equiv.Perm (Fin m)) :
    Realized e₀ (fun i (A : Act (Fin m) v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (A.1.image π) i) := by
  obtain ⟨A₁, B₁, hA, a1, a2⟩ := split_bits h l l N hN 4 h1 (by omega)
  obtain ⟨A₂, B₂, hA', b1, b2⟩ := split_bits h (l + 3) l N hN 32 (by rw [pow_add]; nlinarith) (by omega)
  have a3 : 2 ^ B₁ ≤ 4 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans a2
  have b3 : 2 ^ B₂ ≤ 32 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans b2
  have hN1 : 1 ≤ N := by omega
  set a := (h + 3) / 2
  set b := (h + 3) - a
  have hab : a + b = h + 3 := by omega
  have hb2 : 2 * b ≤ h + 4 := by omega
  have hle : a ≤ b := by omega
  have hdN : d + 1 ≤ 2 ^ (a + b) := by rw [hab, pow_add, ← hN]; omega
  have hw3 : w * 2 ^ b ≤ 4 * N := by
    have h2 : (w * 2 ^ b) ^ 2 ≤ (4 * N) ^ 2 := by
      have e1 : (2 ^ b) ^ 2 ≤ 16 * N := by
        rw [← pow_mul, hN, show 16 * 2 ^ h = 2 ^ (h + 4) by rw [pow_add]; ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (w * 2 ^ b) ^ 2 = w ^ 2 * (2 ^ b) ^ 2 := by ring
        _ ≤ N * (16 * N) := Nat.mul_le_mul hw2 e1
        _ ≤ (4 * N) ^ 2 := by nlinarith
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h2
  have hwa : w * (2 ^ a + 2 ^ b) ≤ 8 * N := by
    have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hle
    have := Nat.mul_le_mul_left w this
    rw [mul_add]; omega
  set T := v * s
  set J := Fintype.card (Fin s → Fin T)
  set n₁ := 400 * (s + 1) * (T + 4) * N with hn₁
  have hbig : 400 * (s + 1) * N ≤ n₁ := by
    calc _ = 400 * (s + 1) * 1 * N := by ring
      _ ≤ 400 * (s + 1) * (T + 4) * N := by gcongr; omega
  have hbigT : 400 * (T + 4) * N ≤ n₁ := by
    calc _ = 400 * 1 * (T + 4) * N := by ring
      _ ≤ 400 * (s + 1) * (T + 4) * N := by gcongr; omega
  have hsN : 0 ≤ s * N := Nat.zero_le _
  have g1 : s * (a + b) ≤ 3 * (s * l) := by
    rw [hab]; calc _ ≤ s * (3 * l) := Nat.mul_le_mul_left _ hhl
      _ = _ := by ring
  have g2 : s * l ≤ s * N := Nat.mul_le_mul_left _ hl
  have hbig' : 400 * (s * N) + 400 * N ≤ n₁ := by
    calc _ = 400 * (s + 1) * N := by ring
      _ ≤ _ := hbig
  have hbigT' : 400 * (T * N) + 1600 * N ≤ n₁ := by
    calc _ = 400 * (T + 4) * N := by ring
      _ ≤ _ := hbigT
  have tN : T ≤ T * N := Nat.le_mul_of_pos_right _ hN1
  have sN : s ≤ s * N := Nat.le_mul_of_pos_right _ hN1
  have hn : cBlock v s * N = J * n₁ + n₁ := by simp only [cBlock, hn₁, J, T]; ring
  have hnn : n₁ ≤ cBlock v s * N := by rw [hn]; exact Nat.le_add_left _ _
  have hdn : d ≤ n₁ := by omega
  have hJ : ∀ x, x ≤ n₁ → J * x ≤ cBlock v s * N := fun x hx => by
    rw [hn]; exact (Nat.mul_le_mul_left J hx).trans (Nat.le_add_right _ _)
  have hdT : d * T ≤ 4 * (T * N) := by
    calc d * T ≤ 4 * N * T := Nat.mul_le_mul_right _ hd
      _ = _ := by ring
  refine block (T := T) hC hv (dig := digits (a + b)) (digits_inj hdN) π
    (Fin.castLEEmb hdn) e₀ le_rfl (R := l) (by rw [Fintype.card_fin]; omega) hA hA' ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ (hJ n₁ le_rfl) ?_ ?_ ?_ ?_ ?_
  · calc d * (T + 2) + 2 * d = d * T + 4 * d := by ring
      _ ≤ n₁ := by omega
  · have : T * (a + b) ≤ 3 * (T * N) := by
      rw [hab]; calc _ ≤ T * (3 * N) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  · rw [mul_comm]; omega
  · omega
  · omega
  · omega
  · have : (l + 3) * (s * (a + b)) ≤ 9 * (s * l ^ 2) := by
      calc _ ≤ (3 * l) * (3 * (s * l)) := Nat.mul_le_mul (by omega) g1
        _ = _ := by ring
    have h5 : s * l ^ 2 ≤ 4 * (s * N) := by
      calc _ ≤ s * (4 * N) := Nat.mul_le_mul_left _ hll
        _ = _ := by ring
    omega
  · omega
  · have : 2 ^ B₁ * (s * (a + b) + 3 * (l + 3)) ≤ 12 * (s * N) + 36 * N := by
      calc _ ≤ 2 ^ B₁ * ((3 * s + 9) * l) := Nat.mul_le_mul_left _ (by
            have : (3 * s + 9) * l = 3 * (s * l) + 9 * l := by ring
            omega)
        _ = (3 * s + 9) * (2 ^ B₁ * l) := by ring
        _ ≤ (3 * s + 9) * (4 * N) := Nat.mul_le_mul_left _ a2
        _ = _ := by ring
    omega
  · omega
  · have : 2 ^ B₂ * (s * (a + b) + s * (a + b) + 1) ≤ 192 * (s * N) + 32 * N := by
      calc _ ≤ 2 ^ B₂ * ((6 * s + 1) * l) := Nat.mul_le_mul_left _ (by
            have : (6 * s + 1) * l = 6 * (s * l) + l := by ring
            omega)
        _ = (6 * s + 1) * (2 ^ B₂ * l) := by ring
        _ ≤ (6 * s + 1) * (32 * N) := Nat.mul_le_mul_left _ b2
        _ = _ := by ring
    omega
  · exact hnn
  · calc J * (s * w) * (2 ^ a + 2 ^ b) = J * (s * (w * (2 ^ a + 2 ^ b))) := by ring
      _ ≤ _ := hJ _ (by
        calc s * (w * (2 ^ a + 2 ^ b)) ≤ s * (8 * N) := Nat.mul_le_mul_left _ hwa
          _ = 8 * (s * N) := by ring
          _ ≤ n₁ := by omega)
  · refine hJ _ ?_
    calc s * d ≤ s * (4 * N) := Nat.mul_le_mul_left _ hd
      _ = 4 * (s * N) := by ring
      _ ≤ n₁ := by omega
  · exact le_trans (by omega) hnn
  · exact le_trans (by omega) hnn
  · have : w ≤ N := (Nat.le_self_pow (by norm_num) w).trans hw2
    exact le_trans (by omega) hnn
end Widths

/-- **What stacking means.** Every feature has between 1 and `s` positions inside its own pattern such that
* the sum of the active features' positions, with weight `w`, is read correctly by the threshold
  readout of the code `c`;
* every permutation is computed on this format by a block of depth 24 and at most `288 n²` bits,
  with input and output on the same neurons;
* for every list of permutations one network of depth `24 · length` applies them all, and its
  output is read correctly. -/
def EdgeStacks {m d : ℕ} (v s n : ℕ) (e₀ : Fin d ↪ Fin n) (c : Fin m → Fin d → Bool) : Prop :=
  ∃ (w : ℕ) (E : Fin m → Fin s → Fin d),
    (∀ j σ, c j (E j σ) = true) ∧
    (∀ A : Finset (Fin m), A.card ≤ v → ∀ j, thr (rep E w A) (c j) ↔ j ∈ A) ∧
    (∀ π : Equiv.Perm (Fin m), ∃ B : Net 24 n, B.size ≤ 288 * n ^ 2 ∧
      ∀ A : Finset (Fin m), A.card ≤ v → B.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (A.image π))) ∧
    ∀ πs : List (Equiv.Perm (Fin m)), ∃ M : Net (24 * πs.length) n,
      M.size ≤ πs.length * (288 * n ^ 2) ∧ ∀ A : Finset (Fin m), A.card ≤ v →
        M.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (act πs A)) ∧
        ∀ j, thr (fun i => M.eval (pad e₀ (rep E w A)) (e₀ i)) (c j) ↔ j ∈ act πs A

/-- From blocks to stacks. -/
theorem stacks_of_blocks {m d v s w n : ℕ} (hn : 1 ≤ n) {e₀ : Fin d ↪ Fin n}
    {c : Fin m → Fin d → Bool} {E : Fin m → Fin s → Fin d} (hC : Good c E v w)
    (hsub : ∀ j σ, c j (E j σ) = true)
    (hB : ∀ π : Equiv.Perm (Fin m), Realized e₀ (fun i (A : Act (Fin m) v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (A.1.image π) i)) : EdgeStacks v s n e₀ c := by
  have hchain : ∀ πs : List (Equiv.Perm (Fin m)), ∃ M : Net (24 * πs.length) n, M.Small ∧
      ∀ A : Finset (Fin m), A.card ≤ v →
        M.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (act πs A)) := by
    intro πs
    induction πs with
    | nil => exact ⟨fun z => z.1.elim0, fun l => l.elim0, fun A _ => by simp [Net.eval, act]⟩
    | cons π πs ih =>
      obtain ⟨M, hM, he⟩ := ih
      obtain ⟨B, hBs, hBe⟩ := hB π
      obtain ⟨N, hN, hNe⟩ := net_append B hBs _ M hM
      have e : 24 + 24 * πs.length = 24 * (π :: πs).length := by simp; ring
      rw [← e]
      refine ⟨N, hN, fun A hA => ?_⟩
      have h1 : B.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (A.image π)) := hBe ⟨A, hA⟩
      rw [hNe, h1, he _ (card_image_le.trans hA)]
      rfl
  refine ⟨w, E, fun j σ => ?_, fun A hA j => hC.read A hA j, fun π => ?_, fun πs => ?_⟩
  · exact hsub j σ
  · obtain ⟨B, hBs, hBe⟩ := hB π
    exact ⟨B, (hBs.size_le hn).trans (by ring_nf; exact le_rfl), fun A hA => hBe ⟨A, hA⟩⟩
  · obtain ⟨M, hM, he⟩ := hchain πs
    refine ⟨M, (hM.size_le hn).trans (by ring_nf; exact le_rfl), fun A hA => ⟨he A hA, fun j => ?_⟩⟩
    rw [he A hA]
    simp only [pad_apply]
    exact hC.read _ ((card_act πs A).le.trans hA) j

/-- `p` is small when `p d ≤ 0.9 log m`. -/
lemma small_p {x p D : ℝ} (hp0 : 0 ≤ p) (hD : Real.exp (x / 2) ≤ D) (hL : p * D ≤ 0.9 * x)
    (hX : 0.9 * x ^ 1 * Real.exp (-(0.5 * x)) ≤ 0.04) : p ≤ 0.04 := by
  refine le_trans ?_ hX
  rw [pow_one]
  have h1 : p * Real.exp (x / 2) ≤ 0.9 * x := (mul_le_mul_of_nonneg_left hD hp0).trans hL
  calc p = p * Real.exp (x / 2) * Real.exp (-(0.5 * x)) := by
        rw [mul_assoc, ← Real.exp_add, show x / 2 + -(0.5 * x) = 0 by ring]; simp
    _ ≤ _ := by gcongr

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Theorem E at every density.** For fixed `v ≥ 1` there are constants `C, s` such that for every
`η > 0` and all large `m`, on `n ≤ C √(m log₂ m)` neurons, a random 0/1 code of any density with
`p d ≤ (log m)²` supports arbitrarily deep stacks with probability at least
`(1 - (1-p)^d)^m - η`: the probability that no pattern is all zeros, up to `η`. -/
theorem stacking_sharp (v : ℕ) (hv : 1 ≤ v) : ∃ C s : ℕ, ∀ η > 0, ∃ m₀ : ℕ,
    ∀ m ≥ m₀, ∃ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) ∧
      ∀ d : ℕ, m ≤ d ^ 2 → (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) → d ≤ n ∧
        ∀ (e₀ : Fin d ↪ Fin n) (p : ℝ), 0 ≤ p → p ≤ 1 → p * d ≤ Real.log m ^ 2 →
          (1 - (1 - p) ^ d) ^ m - η
            ≤ Pr p (fun c : Fin m → Fin d → Bool => EdgeStacks v s n e₀ c) := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  set s := 3200 * v with hs
  refine ⟨4 * cBlock v s, s, fun η hη => ?_⟩
  obtain ⟨X1, hX1⟩ := ev_poly_le 1 0 (a := 1) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X2, hX2⟩ := ev_poly_le (Real.exp 5) 0 (a := 0.046) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X3, hX3⟩ := ev_poly_le (9 * Real.exp 10) 4 (a := 0.19) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X4, hX4⟩ := ev_poly_le 256 16 (a := 0.2) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X5, hX5⟩ := ev_poly_le ((s : ℝ) ^ 5) 10 (a := 0.5) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X6, hX6⟩ := ev_poly_le 16 4 (a := 0.5) (η := 1) (by norm_num) one_pos
  obtain ⟨X7, hX7⟩ := ev_poly_le 0.9 1 (a := 0.5) (η := 0.04) (by norm_num) (by norm_num)
  obtain ⟨X8, hX8⟩ := ev_poly_le 1 0 (a := 0.05) (η := η) (by norm_num) hη
  set X := max (max 1 (400000 * (v : ℝ)))
    (max X1 (max X2 (max X3 (max X4 (max X5 (max X6 (max X7 X8)))))))
  refine ⟨max 2 ⌈Real.exp X⌉₊, fun m hmX => ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hmX
  have hm0 : Real.exp X ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hmX)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm0
  set x := Real.log m with hxdef
  have hm : (m : ℝ) = Real.exp x := (Real.exp_log hmpos).symm
  have hxX : X ≤ x := by rw [hxdef, Real.le_log_iff_exp_le hmpos]; exact hm0
  simp only [X, max_le_iff] at hxX
  obtain ⟨⟨hx, g0⟩, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hxX
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨h, l, N, hN, hl', hl2, hl, hll, hk1, hk2, hk3⟩ := pickN hm2
  set Y := (m : ℝ) * Real.logb 2 m
  have hY : 0 ≤ Y := by
    have : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
    positivity
  have hlogl : Real.logb 2 m ≤ l := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hmpos, Real.rpow_natCast]
    exact_mod_cast (by omega : m ≤ 2 ^ l)
  have hml : m * l ≤ 2 * N ^ 2 := by nlinarith [Nat.mul_le_mul_right l hk2]
  have hmN : m ≤ N ^ 2 := by nlinarith
  have hNx : Real.exp (x / 2) ≤ N := by
    refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg _) |>.2
    rw [← Real.exp_nat_mul]
    calc Real.exp (((2 : ℕ) : ℝ) * (x / 2)) = m := by rw [hm]; congr 1; push_cast; ring
      _ ≤ _ := by exact_mod_cast hmN
  have hhl : h + 3 ≤ 3 * l := by
    have h1 : (N : ℝ) ^ 2 ≤ (4 * m : ℝ) ^ 2 := by
      have h2 : Real.logb 2 m ≤ m := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) hmpos, Real.rpow_natCast]
        exact_mod_cast (Nat.lt_two_pow_self).le
      calc (N : ℝ) ^ 2 ≤ 12 * (m * Real.logb 2 m) := hk3
        _ ≤ 12 * (m * m) := by gcongr
        _ ≤ _ := by nlinarith
    have h2 : N ≤ 4 * m := by
      have := abs_le_of_sq_le_sq' h1 (by positivity) |>.2; exact_mod_cast this
    have h3 : 2 ^ h ≤ 2 ^ (l + 1) := by rw [← hN, pow_succ]; omega
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hNs := N_le_sqrt (c := (cBlock v s : ℝ)) hY hk3 (Nat.cast_nonneg _)
  have hN1 : 1 ≤ N := by omega
  have hcB : 1600 ≤ cBlock v s := by
    unfold cBlock
    calc 1600 = 1 * (400 * 1 * 4) := by norm_num
      _ ≤ _ := by gcongr <;> omega
  refine ⟨cBlock v s * N, ?_, fun d hd1 hd2 => ?_⟩
  · push_cast
    refine hNs.trans ?_
    have : 0 ≤ (cBlock v s : ℝ) * √Y := by positivity
    linarith
  have hd4 : d ≤ 4 * N := by
    have h1 : (d : ℝ) ^ 2 ≤ (4 * N : ℝ) ^ 2 := by
      have h2 : (m : ℝ) * l ≤ 2 * N ^ 2 := by exact_mod_cast hml
      calc (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) := hd2
        _ ≤ 8 * (m * l) := by gcongr
        _ ≤ _ := by nlinarith
    have := abs_le_of_sq_le_sq' h1 (by positivity) |>.2; exact_mod_cast this
  refine ⟨hd4.trans (Nat.mul_le_mul_right _ (by omega)), fun e₀ p hp0 hp1 hL2 => ?_⟩
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hd1; simp at hd1; omega
    · exact h0
  haveI : NeZero d := ⟨hd0.ne'⟩
  have hdx : Real.exp (x / 2) ≤ d := by
    refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg _) |>.2
    rw [← Real.exp_nat_mul]
    calc Real.exp (((2 : ℕ) : ℝ) * (x / 2)) = m := by rw [hm]; congr 1; push_cast; ring
      _ ≤ _ := by exact_mod_cast hd1
  set L := p * d with hL
  have hL0 : 0 ≤ L := by positivity
  rcases lt_or_ge L (0.9 * x) with hsp | hL1
  · have h1 := est_sparse m d hm hx0 hp0 (small_p hp0 hdx hsp.le (hX7 x g7)) hsp.le
    have h2 := hX8 x g8
    have h3 := Pr_nonneg hp0 hp1 (fun c : Fin m → Fin d → Bool => EdgeStacks v s (cBlock v s * N) e₀ c)
    linarith
  have hLb : 360000 * (v : ℝ) ≤ L := by linarith
  set w := ⌈L / (1600 * v)⌉₊
  have hw1 : L / (1600 * v) ≤ w := Nat.le_ceil _
  have hw2 : (w : ℝ) ≤ L / (1600 * v) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hwpos : 1 ≤ w := Nat.ceil_pos.mpr (div_pos (by linarith) (by positivity))
  have hℓ : L / 100 ≤ (⌈L / 100⌉₊ : ℕ) := Nat.le_ceil _
  have c1 : s + 3 ≤ ⌈L / 100⌉₊ := by
    have : ((s + 3 : ℕ) : ℝ) ≤ (⌈L / 100⌉₊ : ℕ) := by rw [hs]; push_cast; linarith
    exact_mod_cast this
  have c2 : ⌊4 * L⌋₊ ≤ 2 * s * w := by
    have h1 : ((⌊4 * L⌋₊ : ℕ) : ℝ) ≤ 4 * L := Nat.floor_le (by positivity)
    have h2 : 4 * L ≤ 2 * s * w := by
      calc 4 * L = 2 * (3200 * v) * (L / (1600 * v)) := by field_simp; ring
        _ ≤ 2 * (3200 * v) * w := by gcongr
        _ = _ := by rw [hs]; push_cast; ring
    exact_mod_cast h1.trans h2
  have c3 : 2 * (v * 4 * w) < ⌈L / 100⌉₊ := by
    have h1 : 2 * ((v : ℝ) * 4 * w) < L / 100 := by
      have e : 8 * (v : ℝ) * (L / (1600 * v)) = L / 200 := by field_simp; ring
      have : 8 * (v : ℝ) * w ≤ 8 * v * (L / (1600 * v) + 1) := by gcongr
      rw [mul_add, e] at this
      linarith
    have : ((2 * (v * 4 * w) : ℕ) : ℝ) < (⌈L / 100⌉₊ : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have c4 : v * 4 < s := by omega
  have c5 : w ^ 2 ≤ N := by
    have h1 : (w : ℝ) ≤ 2 * x ^ 2 := by
      have h3 : L / (1600 * v) ≤ L := div_le_self hL0 (by linarith)
      nlinarith
    have h2 : (w : ℝ) ^ 2 ≤ 16 * x ^ 4 := by
      calc (w : ℝ) ^ 2 ≤ (2 * x ^ 2) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (x ^ 2)]
    have h3 : 16 * x ^ 4 ≤ Real.exp (x / 2) := by
      have h4 := hX6 x g6
      calc 16 * x ^ 4 = 16 * x ^ 4 * Real.exp (-(0.5 * x)) * Real.exp (x / 2) := by
            rw [mul_assoc, ← Real.exp_add, show -(0.5 * x) + x / 2 = 0 by ring]; simp
        _ ≤ 1 * Real.exp (x / 2) := by gcongr
        _ = _ := one_mul _
    have : (w : ℝ) ^ 2 ≤ N := h2.trans (h3.trans hNx)
    exact_mod_cast this
  have hN0 : 0 < ⌈Real.exp (x / 5)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hbad := Pr_BadE (κ := Fin m) (d := d) (p := p) (l := 1 / 100) (b := 4) hp0 hp1
    (by norm_num) (by norm_num) (by norm_num) (tS := ⌈L / 100⌉₊) (s := s) (u := ⌊4 * L⌋₊) hN0
  rw [Fintype.card_fin] at hbad
  have hT := est_T hx0 hL1
  have hT0 : 0 ≤ Real.exp (L * (1 / 100 - 1)) / (1 / 100) ^ ⌈L / 100⌉₊ := by positivity
  have t1 := est_hi hx0 hL1
  have t2 := est_many hT
  have t3 := est_pair hx0 hL0 hL2 hdx rfl hT0 hT
  have t4 := est_res hx hL0 hL2 hp0 hdx rfl
  have t5 := est_pairs s hL2 hp0 hdx rfl
  have b1 := hX1 x g1
  have b2 := hX2 x g2
  have b3 := hX3 x g3
  have b4 := hX4 x g4
  have b5 := hX5 x g5
  have hbad' : Pr p (BadE (d := d) (κ := Fin m) ⌈L / 100⌉₊ s ⌈Real.exp (x / 5)⌉₊ ⌊4 * L⌋₊) ≤ η := by
    refine hbad.trans ?_
    push_cast at t2 t4 ⊢
    rw [← hL, hm]
    linarith
  have hz := Pr_no_zero (κ := Fin m) (δ := Fin d) p
  rw [Fintype.card_fin, Fintype.card_fin] at hz
  have hcov := (Pr_mono hp0 hp1 (P := fun c : Fin m → Fin d → Bool => ¬ ∃ j, ones (c j) = 0)
    (Q := fun c => EdgeStacks v s (cBlock v s * N) e₀ c ∨
      BadE ⌈L / 100⌉₊ s ⌈Real.exp (x / 5)⌉₊ ⌊4 * L⌋₊ c) ?_).trans (Pr_or hp0 hp1 _ _)
  · rw [hz] at hcov; linarith
  intro c hc
  push_neg at hc
  by_cases hB : BadE ⌈L / 100⌉₊ s ⌈Real.exp (x / 5)⌉₊ ⌊4 * L⌋₊ c
  · exact Or.inr hB
  · left
    obtain ⟨E, hE, hsub⟩ := good_of_events c (fun j => Nat.pos_of_ne_zero (hc j)) hB c1 c2 c3 c4 hwpos
    exact stacks_of_blocks (Nat.mul_pos (by omega) hN1) hE hsub fun π =>
      block_exists hE (by omega) hv hN hl2 hl hll hk1 hk2 hhl hd4 c5 e₀ π

/-- **Nothing does better**, whatever the width, the format and the depth. -/
theorem stacking_upper {m d v s n : ℕ} (hv : 1 ≤ v) (e₀ : Fin d ↪ Fin n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    Pr p (fun c : Fin m → Fin d → Bool => EdgeStacks v s n e₀ c) ≤ (1 - (1 - p) ^ d) ^ m := by
  have hz := Pr_no_zero (κ := Fin m) (δ := Fin d) p
  rw [Fintype.card_fin, Fintype.card_fin] at hz
  rw [← hz]
  refine Pr_mono hp0 hp1 fun c hc => ?_
  obtain ⟨w, E, -, h, -⟩ := hc
  intro hzero
  obtain ⟨A, hA, hn⟩ := zero_pattern_fails c 1 (fun A => rep E w A) hzero
  apply hn; intro j
  rw [h A (hA.trans hv) j]; simp

end SuperGap.Edge
