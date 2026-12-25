import SuperGap.ThresholdB
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem C, deterministic core: the associative-memory network decodes correctly

Positions `δ`, features `κ`. Output patterns `c j` (supports of the output code), input sets
`h k` with `K` elements each, chosen output positions `U k ⊆ c (π k)` with `s` elements each.
The network: `a = W x` with the 0/1 matrix `W j i = [i ∈ R j]`, `R j = ⋃ {h k' | j ∈ U k'}`;
`z j = relu (a j - K + 1) - relu (a j - K)`; `y = w • z`.

Assuming the three events of the paper proof (E1 sizes, E2 no false positives, E3 small
shares) and the choice of `w`, the threshold readout returns exactly `π '' A`. The probability
that the events hold is estimated on paper (notes/threshold-upper-bound.md).
-/

section C
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- Row `j` of the associative memory: input positions of all features that light `j`. -/
def row (U h : κ → Finset δ) (j : δ) : Finset δ :=
  (univ.filter fun k => j ∈ U k).biUnion h

/-- The memory matrix. -/
def Wm (U h : κ → Finset δ) (j i : δ) : ℤ := if i ∈ row U h j then 1 else 0

/-- The superposed input for the active set `A`. -/
def xin (h : κ → Finset δ) (A : Finset κ) (i : δ) : ℤ := ∑ k ∈ A, if i ∈ h k then 1 else 0

/-- First layer: `a = W x`. -/
def aval (U h : κ → Finset δ) (A : Finset κ) (j : δ) : ℤ := ∑ i, Wm U h j i * xin h A i

/-- Output of the network. -/
def yout (U h : κ → Finset δ) (K w : ℤ) (A : Finset κ) (j : δ) : ℤ :=
  w * (relu (aval U h A j - K + 1) - relu (aval U h A j - K))

lemma aval_eq (U h : κ → Finset δ) (A : Finset κ) (j : δ) :
    aval U h A j = ∑ k ∈ A, ((h k ∩ row U h j).card : ℤ) := by
  unfold aval xin Wm
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have : ∀ i, ((if i ∈ row U h j then (1 : ℤ) else 0) * if i ∈ h k then 1 else 0)
      = if i ∈ h k ∩ row U h j then 1 else 0 := by
    intro i; by_cases a : i ∈ row U h j <;> by_cases b : i ∈ h k <;> simp [a, b]
  simp_rw [this]; rw [sum_boole, filter_mem_eq_inter, univ_inter]

lemma relu_step (a K : ℤ) :
    relu (a - K + 1) - relu (a - K) = if K ≤ a then 1 else 0 := by
  unfold relu
  split_ifs with h
  · rw [max_eq_left (by omega), max_eq_left (by omega)]; ring
  · rw [max_eq_right (by omega), max_eq_right (by omega)]; ring

/-- A lit position: every chosen position of an active feature reaches the threshold. -/
lemma aval_ge (U h : κ → Finset δ) (K : ℕ) (hK : ∀ k, (h k).card = K) (A : Finset κ)
    {k : κ} (hk : k ∈ A) {j : δ} (hj : j ∈ U k) : (K : ℤ) ≤ aval U h A j := by
  rw [aval_eq]
  have hsub : h k ⊆ row U h j := fun i hi => by
    simp only [row, mem_biUnion, mem_filter, mem_univ, true_and]; exact ⟨k, hj, hi⟩
  have : ((h k ∩ row U h j).card : ℤ) = K := by rw [inter_eq_left.mpr hsub, hK k]
  rw [← this]
  exact single_le_sum (f := fun k => ((h k ∩ row U h j).card : ℤ)) (fun _ _ => by positivity) hk

/-- With no false positives (E2), the network lights exactly `⋃_{k ∈ A} U k`, with weight `w`. -/
lemma yout_eq (U h : κ → Finset δ) (K : ℕ) (w : ℤ) (hK : ∀ k, (h k).card = K) (A : Finset κ)
    (hE2 : ∀ j, j ∉ A.biUnion U → aval U h A j < K) (j : δ) :
    yout U h K w A j = if j ∈ A.biUnion U then w else 0 := by
  unfold yout; rw [relu_step]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1 (not_le.mpr (hE2 j h2))
  · exfalso; apply h1
    obtain ⟨k, hk, hj⟩ := mem_biUnion.mp h2
    exact aval_ge U h K hK A hk hj
  · ring

/-- **Theorem C, deterministic core.** Assume
* the chosen positions lie in the right patterns, `U k ⊆ c (π k)`, with `|U k| = s`;
* E1: every pattern has between `2L/3` and `4L/3` elements (stated as `3|c j| ≥ 2L` and
  `3|c j| ≤ 4L`);
* E2: no false positives for `A`;
* E3: every pattern other than `π '' A` meets `⋃_{k∈A} U k` in at most `r₀` positions;
* `3 s w ≥ 2L` and `3 r₀ w < L`.
Then the threshold readout of the output is exactly `π '' A`. -/
theorem decode_correct (c : κ → Finset δ) (π : Equiv.Perm κ) (U h : κ → Finset δ)
    {K s r₀ L : ℕ} {w : ℤ} (hK : ∀ k, (h k).card = K) (hU : ∀ k, U k ⊆ c (π k))
    (hUs : ∀ k, (U k).card = s) (A : Finset κ)
    (hE1lo : ∀ j, 2 * L ≤ 3 * (c j).card) (hE1hi : ∀ j, 3 * (c j).card ≤ 4 * L)
    (hE2 : ∀ j, j ∉ A.biUnion U → aval U h A j < K)
    (hE3 : ∀ j, j ∉ A.image π → (c j ∩ A.biUnion U).card ≤ r₀)
    (hw1 : (2 * L : ℤ) ≤ 3 * s * w) (hw2 : (3 * r₀ : ℤ) * w < L) (hL : 0 < L) (j : κ) :
    thr (yout U h K w A) (ind (c j)) ↔ j ∈ A.image π := by
  have hy : ∀ i, yout U h K w A i = if i ∈ A.biUnion U then w else 0 := yout_eq U h K w hK A hE2
  have hsum : (∑ i, if ind (c j) i then yout U h K w A i else 0)
      = w * ((c j ∩ A.biUnion U).card : ℤ) := by
    have : ∀ i, (if ind (c j) i then yout U h K w A i else 0)
        = if i ∈ c j ∩ A.biUnion U then w else 0 := by
      intro i; rw [hy]; by_cases a : i ∈ c j <;> by_cases b : i ∈ A.biUnion U <;> simp [ind, a, b]
    simp_rw [this]; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  unfold thr
  rw [hsum, ones_ind]
  have hc : 0 < (c j).card := by have := hE1lo j; omega
  have hw0 : 0 < w := by
    by_contra hneg; push_neg at hneg
    have : (3 * s : ℤ) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    have : (0 : ℤ) < 2 * L := by exact_mod_cast (by omega : 0 < 2 * L)
    linarith
  constructor
  · rintro ⟨-, hcap⟩
    by_contra hj
    have h3 := hE3 j hj
    have hlo : (2 * L : ℤ) ≤ 3 * (c j).card := by exact_mod_cast hE1lo j
    have : ((c j ∩ A.biUnion U).card : ℤ) ≤ r₀ := by exact_mod_cast h3
    have : w * ((c j ∩ A.biUnion U).card : ℤ) ≤ w * r₀ := mul_le_mul_of_nonneg_left this hw0.le
    nlinarith
  · intro hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    refine ⟨hc, ?_⟩
    have hsub : U k ⊆ c (π k) ∩ A.biUnion U :=
      subset_inter (hU k) (subset_biUnion_of_mem U hk)
    have hs : (s : ℤ) ≤ ((c (π k) ∩ A.biUnion U).card : ℤ) := by
      rw [← hUs k]; exact_mod_cast card_le_card hsub
    have hhi : (3 * (c (π k)).card : ℤ) ≤ 4 * L := by exact_mod_cast hE1hi (π k)
    have : w * (s : ℤ) ≤ w * ((c (π k) ∩ A.biUnion U).card : ℤ) :=
      mul_le_mul_of_nonneg_left hs hw0.le
    nlinarith

end C
end SuperGap
