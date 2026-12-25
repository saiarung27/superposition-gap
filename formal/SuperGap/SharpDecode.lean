import SuperGap.SignedThresholdMain
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem D, part 1: probability toolkit and exact decoding

A pattern is short if it has fewer than `tS` ones. `Fs` is a set of reserved positions that
contains every short pattern. Features with a long target light `s` of its ones outside `Fs`
with weight `w`; features with a short target light all of its ones with weight `1`.
-/

section Toolkit
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
open Classical

/-- Probability of an event for a random code with independent Bernoulli(`p`) entries. -/
noncomputable def Pr (p : ℝ) (P : (κ → δ → Bool) → Prop) : ℝ :=
  ∑ c : κ → δ → Bool, Wt p c * (if P c then 1 else 0)

lemma Wt_nn {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : κ → δ → Bool) : 0 ≤ Wt p c :=
  prod_nonneg fun _ _ => wt_nonneg h0 h1 _

lemma Pr_eq (p : ℝ) (P : (κ → δ → Bool) → Prop) [inst : DecidablePred P] :
    Pr p P = ∑ c : κ → δ → Bool, Wt p c * (if P c then 1 else 0) := by
  unfold Pr; refine sum_congr rfl fun c _ => ?_
  by_cases h : P c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

lemma Pr_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : (κ → δ → Bool) → Prop) : 0 ≤ Pr p P :=
  sum_nonneg fun c _ => mul_nonneg (Wt_nn h0 h1 c) (by split_ifs <;> norm_num)

lemma Pr_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {P Q : (κ → δ → Bool) → Prop}
    (h : ∀ c, P c → Q c) : Pr p P ≤ Pr p Q := by
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (Wt_nn h0 h1 c)
  by_cases hp : P c
  · rw [if_pos hp, if_pos (h c hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

lemma Pr_or {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P Q : (κ → δ → Bool) → Prop) :
    Pr p (fun c => P c ∨ Q c) ≤ Pr p P + Pr p Q := by
  unfold Pr; rw [← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Wt_nn h0 h1 c)
  by_cases hp : P c <;> by_cases hq : Q c <;> simp [hp, hq]

lemma Pr_ex {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {ι : Type*} (S : Finset ι)
    (P : ι → (κ → δ → Bool) → Prop) :
    Pr p (fun c => ∃ a ∈ S, P a c) ≤ ∑ a ∈ S, Pr p (P a) := by
  unfold Pr; rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Wt_nn h0 h1 c)
  refine le_trans (le_of_eq ?_) (ite_exists_le S (fun a => P a c))
  by_cases h : ∃ a ∈ S, P a c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

lemma Pr_ex_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {ι : Type*} (S : Finset ι)
    (P : ι → (κ → δ → Bool) → Prop) (b : ℝ) (hb : ∀ a ∈ S, Pr p (P a) ≤ b) :
    Pr p (fun c => ∃ a ∈ S, P a c) ≤ S.card * b := by
  refine (Pr_ex h0 h1 S P).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul]

lemma Pr_col (p : ℝ) (j : κ) (Q : (δ → Bool) → Prop) :
    Pr p (fun c : κ → δ → Bool => Q (c j)) = ∑ x : δ → Bool, wt p x * (if Q x then 1 else 0) :=
  Wt_marginal p j (fun x => if Q x then 1 else 0)

/-- Share bound with a guard on the size of the random set. -/
lemma Pr_share {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : κ) (Uf : (κ → δ → Bool) → Finset δ)
    (hU : ∀ c c', (∀ k, k ≠ j → c k = c' k) → Uf c = Uf c') (M r : ℕ) :
    Pr p (fun c => (Uf c).card ≤ M ∧ r ≤ (spt (c j) ∩ Uf c).card)
      ≤ (M.choose r : ℝ) * p ^ r := by
  have hb := share_bound h0 h1 j (fun c => if (Uf c).card ≤ M then Uf c else ∅)
    (fun c c' h => by simp only [hU c c' h]) M r
    (fun c => by split_ifs with h; exacts [h, by simp])
  refine le_trans ?_ hb
  rw [← Pr_eq p (fun c => r ≤ ((univ.filter fun i => c j i = true) ∩
    (if (Uf c).card ≤ M then Uf c else ∅)).card)]
  refine Pr_mono h0 h1 fun c hc => ?_
  rw [if_pos hc.1]; exact hc.2

end Toolkit

section Decode
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- Output weight of a position. -/
def wv (Fs : Finset δ) (w : ℤ) (i : δ) : ℤ := if i ∈ Fs then 1 else w

/-- Output of the network of Theorem D. -/
def youtD (Fs : Finset δ) (U h : κ → Finset δ) (K w : ℤ) (A : Finset κ) (i : δ) : ℤ :=
  wv Fs w i * (relu (aval U h A i - K + 1) - relu (aval U h A i - K))

lemma youtD_eq (Fs : Finset δ) (U h : κ → Finset δ) (K : ℕ) (w : ℤ)
    (hK : ∀ k, K ≤ (h k).card) (A : Finset κ)
    (hE2 : ∀ i, i ∉ A.biUnion U → aval U h A i < K) (i : δ) :
    youtD Fs U h K w A i = if i ∈ A.biUnion U then wv Fs w i else 0 := by
  have h1 := yout_eq U h K 1 hK A hE2 i
  unfold yout at h1; unfold youtD
  rw [one_mul] at h1; rw [h1]; split_ifs <;> ring

/-- **Theorem D, exact decoding.** -/
theorem decodeD (c : κ → δ → Bool) (π : Equiv.Perm κ) (U h : κ → Finset δ) (Fs : Finset δ)
    {K s r₀ r₁ tS u : ℕ} {w : ℤ} (hK : ∀ k, K ≤ (h k).card) (A : Finset κ)
    (hE2 : ∀ i, i ∉ A.biUnion U → aval U h A i < K)
    (hz : ∀ j, 0 < ones (c j)) (hu : ∀ j, ones (c j) ≤ u)
    (hlong : ∀ k, tS ≤ ones (c (π k)) →
      U k ⊆ spt (c (π k)) ∧ s ≤ (U k).card ∧ Disjoint (U k) Fs)
    (hshort : ∀ k, ones (c (π k)) < tS → U k = spt (c (π k)))
    (hF : ∀ j, ones (c j) < tS → spt (c j) ⊆ Fs)
    (h5 : ∀ i j, i ≠ j → ones (c i) < tS → ones (c j) < tS → Disjoint (spt (c i)) (spt (c j)))
    (h3L : ∀ j, j ∉ A.image π → tS ≤ ones (c j) →
      (spt (c j) ∩ (A.filter fun k => tS ≤ ones (c (π k))).biUnion U).card ≤ r₀)
    (h3S : ∀ j, j ∉ A.image π → tS ≤ ones (c j) →
      (spt (c j) ∩ (A.filter fun k => ones (c (π k)) < tS).biUnion U).card ≤ r₁)
    (hw1 : (u : ℤ) ≤ 2 * s * w) (hw2 : 2 * ((r₀ : ℤ) * w + r₁) < tS) (hw0 : 0 < w) (j : κ) :
    thr (youtD Fs U h K w A) (c j) ↔ j ∈ A.image π := by
  have hwv : ∀ i, 0 ≤ wv Fs w i := fun i => by unfold wv; split_ifs <;> omega
  have hsum : (∑ i, if c j i then youtD Fs U h K w A i else 0)
      = ∑ i ∈ spt (c j) ∩ A.biUnion U, wv Fs w i := by
    simp_rw [youtD_eq Fs U h K w hK A hE2]
    rw [← sum_filter, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; simp [spt]
  unfold thr; rw [hsum]
  constructor
  · rintro ⟨-, hcap⟩
    by_contra hj
    by_cases hs : ones (c j) < tS
    · -- short wrong pattern: nothing lit inside it
      have hemp : spt (c j) ∩ A.biUnion U = ∅ := by
        rw [← disjoint_iff_inter_eq_empty, disjoint_biUnion_right]
        intro k hk
        by_cases hks : ones (c (π k)) < tS
        · rw [hshort k hks]
          exact h5 j (π k) (fun e => hj (mem_image.mpr ⟨k, hk, e.symm⟩)) hs hks
        · exact ((hlong k (not_lt.mp hks)).2.2.mono_right (hF j hs)).symm
      rw [hemp, sum_empty] at hcap
      have := hz j; omega
    · have hl := not_lt.mp hs
      set L1 := (A.filter fun k => tS ≤ ones (c (π k))).biUnion U
      set L2 := (A.filter fun k => ones (c (π k)) < tS).biUnion U
      have hbd : ∑ i ∈ spt (c j) ∩ A.biUnion U, wv Fs w i
          ≤ w * ((spt (c j) ∩ L1).card : ℤ) + ((spt (c j) ∩ L2).card : ℤ) := by
        have hpt : ∀ i ∈ spt (c j) ∩ A.biUnion U, wv Fs w i
            ≤ w * (if i ∈ L1 then 1 else 0) + (if i ∈ L2 then 1 else 0) := by
          intro i hi
          obtain ⟨k, hk, hik⟩ := mem_biUnion.mp (mem_inter.mp hi).2
          by_cases hks : ones (c (π k)) < tS
          · have hi2 : i ∈ L2 := mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨hk, hks⟩, hik⟩
            have hiF : i ∈ Fs := hF _ hks (by rw [← hshort k hks]; exact hik)
            rw [if_pos hi2]; unfold wv; rw [if_pos hiF]; split_ifs <;> omega
          · have hi1 : i ∈ L1 := mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨hk, not_lt.mp hks⟩, hik⟩
            have hiF : i ∉ Fs := fun hf =>
              (disjoint_left.mp (hlong k (not_lt.mp hks)).2.2) hik hf
            rw [if_pos hi1]; unfold wv; rw [if_neg hiF]; split_ifs <;> omega
        refine (sum_le_sum hpt).trans ?_
        rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hw0.le) ?_
        all_goals
          exact_mod_cast card_le_card fun i hi =>
            mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
      have a1 : ((spt (c j) ∩ L1).card : ℤ) ≤ r₀ := by exact_mod_cast h3L j hj hl
      have a2 : ((spt (c j) ∩ L2).card : ℤ) ≤ r₁ := by exact_mod_cast h3S j hj hl
      have a3 := mul_le_mul_of_nonneg_left a1 hw0.le
      have a4 : (tS : ℤ) ≤ ones (c j) := by exact_mod_cast hl
      nlinarith
  · intro hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    refine ⟨hz _, ?_⟩
    have hsub : ∀ S : Finset δ, S ⊆ spt (c (π k)) → S ⊆ U k →
        ∑ i ∈ S, wv Fs w i ≤ ∑ i ∈ spt (c (π k)) ∩ A.biUnion U, wv Fs w i := fun S h1 h2 =>
      sum_le_sum_of_subset_of_nonneg
        (subset_inter h1 (h2.trans (subset_biUnion_of_mem U hk))) fun i _ _ => hwv i
    by_cases hks : ones (c (π k)) < tS
    · have h1 := hsub (U k) (by rw [hshort k hks]) subset_rfl
      have h2 : ∑ i ∈ U k, wv Fs w i = ones (c (π k)) := by
        rw [hshort k hks, ← card_spt, card_eq_sum_ones]; push_cast
        refine sum_congr rfl fun i hi => ?_
        unfold wv; rw [if_pos (hF _ hks hi)]
      have := hz (π k); omega
    · obtain ⟨l1, l2, l3⟩ := hlong k (not_lt.mp hks)
      have h1 := hsub (U k) l1 subset_rfl
      have h2 : ∑ i ∈ U k, wv Fs w i = w * (U k).card := by
        rw [sum_congr rfl fun i hi => by
          unfold wv; rw [if_neg (disjoint_left.mp l3 hi)], sum_const, nsmul_eq_mul, mul_comm]
      have h3 : (s : ℤ) ≤ (U k).card := by exact_mod_cast l2
      have h4 := mul_le_mul_of_nonneg_left h3 hw0.le
      have h5 : (ones (c (π k)) : ℤ) ≤ u := by exact_mod_cast hu (π k)
      nlinarith

end Decode
end SuperGap
