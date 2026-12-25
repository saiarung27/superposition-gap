import Mathlib
/-!
# One layer per step is not enough: the width bound

`φ : Fin m → Fin n → ℝ` is any format: `φ j` is the state of the `n` units when feature `j` is active.
A one-layer step for a permutation `π` has units with monotone activations `σ i`, arbitrary real weights and biases,
and maps `φ j` to `φ (π j)` for every `j`. If every permutation has such a step then
`m * log (m / (2 n)) < n ^ 2` as soon as `16 n ≤ m`.
-/
open Finset
namespace SuperGap.Depth
variable {m n : ℕ}

/-- Every set of `u` features can be cut off strictly by a linear form. -/
def Sep (φ : Fin m → Fin n → ℝ) (u : ℕ) : Prop :=
  ∀ X : Finset (Fin m), X.card = u → ∃ w : Fin n → ℝ, ∀ j ∈ X, ∀ k ∉ X, ∑ p, w p * φ k p < ∑ p, w p * φ j p

/-- The linear form of a weight vector. -/
noncomputable def form (w : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ p, w p • LinearMap.proj p

lemma form_apply (w x : Fin n → ℝ) : form w x = ∑ p, w p * x p := by
  simp [form, LinearMap.sum_apply]

lemma hull_false {φ : Fin m → Fin n → ℝ} {u : ℕ} (h : Sep φ u) (P Q : Finset (Fin m)) (hPQ : Disjoint P Q)
    (hP : P.card ≤ u) (hQ : u + Q.card ≤ m)
    (hne : (convexHull ℝ (φ '' P) ∩ convexHull ℝ (φ '' Q)).Nonempty) : False := by
  obtain ⟨z, hzP, hzQ⟩ := hne
  have hsub : P ⊆ Qᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp hPQ hx)
  obtain ⟨X, hPX, hXQ, hX⟩ := exists_subsuperset_card_eq hsub hP (by rw [card_compl, Fintype.card_fin]; omega)
  obtain ⟨w, hw⟩ := h X hX
  obtain ⟨a, ⟨j, hj, rfl⟩, ha⟩ := ((form w).concaveOn (convex_univ)).exists_le_of_mem_convexHull (Set.subset_univ _) hzP
  obtain ⟨b, ⟨k, hk, rfl⟩, hb⟩ := ((form w).convexOn (convex_univ)).exists_ge_of_mem_convexHull (Set.subset_univ _) hzQ
  have := hw j (hPX hj) k (fun hkX => (mem_compl.mp (hXQ hkX)) hk)
  rw [← form_apply, ← form_apply] at this
  linarith

/-- Radon: an affinely dependent family with at most `2u+1` members contradicts `Sep u`. -/
lemma radon_false {φ : Fin m → Fin n → ℝ} {u : ℕ} (h : Sep φ u) (Y : Finset (Fin m))
    (hY : ¬ AffineIndependent ℝ (fun y : Y => φ y)) (h1 : Y.card ≤ 2 * u + 1) (h2 : u + Y.card ≤ m) : False := by
  classical
  obtain ⟨I, hI⟩ := Convex.radon_partition hY
  let P : Finset (Fin m) := Y.filter fun x => ∃ hx : x ∈ Y, (⟨x, hx⟩ : Y) ∈ I
  let Q : Finset (Fin m) := Y.filter fun x => ¬ ∃ hx : x ∈ Y, (⟨x, hx⟩ : Y) ∈ I
  have hc : P.card + Q.card = Y.card := card_filter_add_card_filter_not _
  have hd : Disjoint P Q := disjoint_filter_filter_not _ _ _
  have eP : (fun y : Y => φ y) '' I ⊆ φ '' P := by
    rintro _ ⟨⟨x, hx⟩, hxI, rfl⟩
    exact ⟨x, by simp only [P, coe_filter, Set.mem_ofPred_eq]; exact ⟨hx, hx, hxI⟩, rfl⟩
  have eQ : (fun y : Y => φ y) '' Iᶜ ⊆ φ '' Q := by
    rintro _ ⟨⟨x, hx⟩, hxI, rfl⟩
    refine ⟨x, ?_, rfl⟩
    simp only [Q, coe_filter, Set.mem_ofPred_eq]
    exact ⟨hx, fun ⟨_, h'⟩ => hxI h'⟩
  have hne : (convexHull ℝ (φ '' P) ∩ convexHull ℝ (φ '' Q)).Nonempty :=
    hI.mono (Set.inter_subset_inter (convexHull_mono eP) (convexHull_mono eQ))
  rcases le_or_gt P.card u with hp | hp
  · exact hull_false h P Q hd hp (by omega) hne
  · exact hull_false h Q P hd.symm (by omega) (by omega) (by rwa [Set.inter_comm] at hne)

/-- Too many points that agree with `c` outside `W` are affinely dependent. -/
lemma dependent {φ : Fin m → Fin n → ℝ} (c : Fin n → ℝ) (W : Finset (Fin n)) (Y : Finset (Fin m))
    (hY : ∀ y ∈ Y, ∀ p ∉ W, φ y p = c p) (hc : W.card + 2 ≤ Y.card) :
    ¬ AffineIndependent ℝ (fun y : Y => φ y) := by
  classical
  intro h
  let L : (W → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x p => if hp : p ∈ W then x ⟨p, hp⟩ else 0
      map_add' := fun x y => by funext p; by_cases hp : p ∈ W <;> simp [hp]
      map_smul' := fun r x => by funext p; by_cases hp : p ∈ W <;> simp [hp] }
  let A : (W → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    L.toAffineMap + AffineMap.const ℝ (W → ℝ) (fun p => if p ∈ W then 0 else c p)
  let g : Y → W → ℝ := fun y p => φ y p
  have e : (fun y : Y => φ y) = A ∘ g := by
    funext y p
    by_cases hp : p ∈ W
    · simp [A, L, g, hp]
    · simp [A, L, g, hp, hY y y.2 p hp]
  rw [e] at h
  have h1 := (AffineIndependent.of_comp A h).card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range g))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  simp only [Fintype.card_coe] at h1 h2
  omega

lemma Sep.compl {φ : Fin m → Fin n → ℝ} {u : ℕ} (h : Sep φ u) (hu : u ≤ m) : Sep φ (m - u) := by
  intro X hX
  obtain ⟨w, hw⟩ := h Xᶜ (by rw [card_compl, Fintype.card_fin]; omega)
  refine ⟨fun p => - w p, fun j hj k hk => ?_⟩
  have := hw k (mem_compl.mpr hk) j (by simpa using hj)
  simp only [neg_mul, sum_neg_distrib]; linarith

lemma dichotomy {φ : Fin m → Fin n → ℝ} {u : ℕ} (hm : 2 * n + 4 ≤ m) (hu : u ≤ m) (h : Sep φ u) :
    2 * u < n + 2 ∨ 2 * (m - u) < n + 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Y, -, hY⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := n + 2) (by simp; omega)
  have hdep := dependent (φ := φ) 0 univ Y (fun _ _ p hp => absurd (mem_univ p) hp) (by simp [hY])
  rcases le_or_gt (u + (n + 2)) m with h1 | h1
  · exact radon_false h Y hdep (by omega) (by omega)
  · exact radon_false (h.compl hu) Y hdep (by omega) (by omega)

/-- The hypothesis: every permutation has a one-layer step on the format `φ`. -/
def OneLayer (φ : Fin m → Fin n → ℝ) (σ : Fin n → ℝ → ℝ) : Prop :=
  ∀ π : Equiv.Perm (Fin m), ∃ (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ),
    ∀ j i, φ (π j) i = σ i (∑ p, W i p * φ j p + b i)

lemma exists_perm (X T : Finset (Fin m)) (h : X.card = T.card) : ∃ π : Equiv.Perm (Fin m), ∀ j, π j ∈ T ↔ j ∈ X := by
  classical
  let e : {x // x ∈ X} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, fun j => ⟨fun hj => ?_, fun hj => e.extendSubtype_mem j hj⟩⟩
  by_contra hn
  exact e.extendSubtype_not_mem j hn hj

lemma level_sep {φ : Fin m → Fin n → ℝ} {σ : Fin n → ℝ → ℝ} (hσ : ∀ i, Monotone (σ i)) (H : OneLayer φ σ)
    (i : Fin n) (c : ℝ) : Sep φ (univ.filter fun j => c < φ j i).card := by
  intro X hX
  obtain ⟨π, hπ⟩ := exists_perm X _ hX
  obtain ⟨W, b, hW⟩ := H π
  refine ⟨W i, fun j hj k hk => ?_⟩
  have h1 : c < φ (π j) i := by simpa using (hπ j).mpr hj
  have h2 : φ (π k) i ≤ c := by
    by_contra hc
    exact hk ((hπ k).mp (by simpa using hc))
  rw [hW] at h1 h2
  have := (hσ i).reflect_lt (h2.trans_lt h1)
  linarith

/-- Every unit has a centre: few features lie above it and few below it, and both sizes are separable. -/
lemma center {φ : Fin m → Fin n → ℝ} (hm : 2 * n + 4 ≤ m) (i : Fin n)
    (H : ∀ c : ℝ, Sep φ (univ.filter fun j => c < φ j i).card) :
    ∃ c : ℝ, 2 * (univ.filter fun j => c < φ j i).card < n + 2 ∧ 2 * (univ.filter fun j => φ j i < c).card < n + 2 ∧
      Sep φ (univ.filter fun j => c < φ j i).card ∧ Sep φ (univ.filter fun j => φ j i < c).card := by
  classical
  let V : Finset ℝ := univ.image fun j => φ j i
  let G : Finset ℝ := V.filter fun c => 2 * (univ.filter fun j => c < φ j i).card < n + 2
  have hV : V.Nonempty := ⟨φ ⟨0, by omega⟩ i, mem_image_of_mem _ (mem_univ _)⟩
  have hG : G.Nonempty := by
    refine ⟨V.max' hV, mem_filter.mpr ⟨V.max'_mem hV, ?_⟩⟩
    rw [filter_false_of_mem]
    · simp
    · intro j _
      exact not_lt.mpr (V.le_max' _ (mem_image_of_mem _ (mem_univ j)))
  let c := G.min' hG
  have hc : 2 * (univ.filter fun j => c < φ j i).card < n + 2 := (mem_filter.mp (G.min'_mem hG)).2
  by_cases hb : (V.filter fun x => x < c).Nonempty
  · let c' := (V.filter fun x => x < c).max' hb
    have hc' := mem_filter.mp ((V.filter fun x => x < c).max'_mem hb)
    have hcard : (univ.filter fun j => c' < φ j i).card ≤ m := (card_le_univ _).trans (by simp)
    have hcomp : (univ.filter fun j => φ j i < c) = (univ.filter fun j => c' < φ j i)ᶜ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_compl, not_lt]
      constructor
      · intro h
        exact le_max' _ _ (mem_filter.mpr ⟨mem_image_of_mem (fun j => φ j i) (mem_univ j), h⟩)
      · intro h
        exact h.trans_lt hc'.2
    have hcc : (univ.filter fun j => φ j i < c).card = m - (univ.filter fun j => c' < φ j i).card := by
      rw [hcomp, card_compl, Fintype.card_fin]
    refine ⟨c, hc, ?_, H c, ?_⟩
    · rcases dichotomy hm hcard (H c') with h | h
      · exact absurd (G.min'_le c' (mem_filter.mpr ⟨hc'.1, h⟩)) (not_le.mpr hc'.2)
      · rw [hcc]; exact h
    · rw [hcc]; exact (H c').compl hcard
  · have h0 : (univ.filter fun j => φ j i < c) = ∅ := by
      rw [filter_eq_empty_iff]
      intro j _ hj
      exact hb ⟨_, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), hj⟩⟩
    refine ⟨c, hc, by rw [h0]; simp, H c, ?_⟩
    rw [h0]; intro X hX
    exact ⟨0, fun j hj => by rw [card_eq_zero.mp (hX.trans card_empty)] at hj; exact absurd hj (notMem_empty _)⟩

/-- Number of `w`-sets containing a given set of size at most `a`. -/
lemma supersets {S : Finset (Fin n)} {a w : ℕ} (hS : S.card ≤ a) (haw : a ≤ w) (hwn : w ≤ n) :
    (n - a).choose (w - a) ≤ ((univ.powersetCard w).filter fun W : Finset (Fin n) => S ⊆ W).card := by
  classical
  obtain ⟨T, hST, -, hT⟩ := exists_subsuperset_card_eq (subset_univ S) hS (by simp; omega)
  have h1 : ((univ \ T).powersetCard (w - a)).card = (n - a).choose (w - a) := by
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ T), hT]; simp
  rw [← h1]
  refine card_le_card_of_injOn (fun R => R ∪ T) ?_ ?_
  · intro R hR
    simp only [mem_coe, mem_powersetCard] at hR
    have hd : Disjoint R T := disjoint_of_subset_left hR.1 sdiff_disjoint
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨by rw [card_union_of_disjoint hd, hR.2, hT]; omega, hST.trans subset_union_right⟩
  · intro R hR R' hR' he
    simp only [mem_coe, mem_powersetCard] at hR hR'
    have hd : Disjoint R T := disjoint_of_subset_left hR.1 sdiff_disjoint
    have hd' : Disjoint R' T := disjoint_of_subset_left hR'.1 sdiff_disjoint
    have he' : R ∪ T = R' ∪ T := he
    calc R = (R ∪ T) \ T := by rw [union_sdiff_right, sdiff_eq_self_of_disjoint hd]
      _ = (R' ∪ T) \ T := by rw [he']
      _ = R' := by rw [union_sdiff_right, sdiff_eq_self_of_disjoint hd']

/-- If every `w`-set of units carries at most `w+1` whole supports, few supports are small. -/
lemma few_small (supp : Fin m → Finset (Fin n)) {a w : ℕ} (haw : a ≤ w) (hwn : w ≤ n)
    (h : ∀ W : Finset (Fin n), W.card = w → (univ.filter fun j => supp j ⊆ W).card ≤ w + 1) :
    (univ.filter fun j => (supp j).card ≤ a).card * w.choose a ≤ (w + 1) * n.choose a := by
  classical
  set J := univ.filter fun j => (supp j).card ≤ a
  have h1 : J.card * (n - a).choose (w - a) ≤ (w + 1) * n.choose w := by
    calc J.card * (n - a).choose (w - a) = ∑ _j ∈ J, (n - a).choose (w - a) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ J, ((univ.powersetCard w).filter fun W : Finset (Fin n) => supp j ⊆ W).card :=
          sum_le_sum fun j hj => supersets (mem_filter.mp hj).2 haw hwn
      _ = ∑ W ∈ univ.powersetCard w, (J.filter fun j => supp j ⊆ W).card := by
          simp only [card_filter]; exact sum_comm
      _ ≤ ∑ _W ∈ (univ : Finset (Fin n)).powersetCard w, (w + 1) := by
          refine sum_le_sum fun W hW => (card_le_card ?_).trans (h W (mem_powersetCard.mp hW).2)
          exact fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have h2 : n.choose w * w.choose a = n.choose a * (n - a).choose (w - a) := Nat.choose_mul haw
  have h3 : 0 < (n - a).choose (w - a) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ h3
  calc J.card * w.choose a * (n - a).choose (w - a) = (J.card * (n - a).choose (w - a)) * w.choose a := by ring
    _ ≤ (w + 1) * n.choose w * w.choose a := Nat.mul_le_mul_right _ h1
    _ = (w + 1) * (n.choose w * w.choose a) := by ring
    _ = _ := by rw [h2]; ring

lemma few_small_pow (supp : Fin m → Finset (Fin n)) {a w : ℕ} (haw : a ≤ w) (hwn : w ≤ n)
    (h : ∀ W : Finset (Fin n), W.card = w → (univ.filter fun j => supp j ⊆ W).card ≤ w + 1) :
    (univ.filter fun j => (supp j).card ≤ a).card * (w + 1 - a) ^ a ≤ (w + 1) * n ^ a := by
  have h1 := few_small supp haw hwn h
  have h2 : (w + 1 - a) ^ a ≤ a.factorial * w.choose a := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.pow_sub_le_descFactorial w a
  have h3 : a.factorial * n.choose a ≤ n ^ a := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n a
  calc _ ≤ (univ.filter fun j => (supp j).card ≤ a).card * (a.factorial * w.choose a) := Nat.mul_le_mul_left _ h2
    _ = a.factorial * ((univ.filter fun j => (supp j).card ≤ a).card * w.choose a) := by ring
    _ ≤ a.factorial * ((w + 1) * n.choose a) := Nat.mul_le_mul_left _ h1
    _ = (w + 1) * (a.factorial * n.choose a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3

/-- What the geometry gives: centres `c`, a separable size `u`, and support sizes. -/
structure Data (φ : Fin m → Fin n → ℝ) where
  c : Fin n → ℝ
  up : Fin n → ℕ
  lo : Fin n → ℕ
  hup : ∀ i, up i = (univ.filter fun j => c i < φ j i).card
  hlo : ∀ i, lo i = (univ.filter fun j => φ j i < c i).card
  bup : ∀ i, 2 * up i < n + 2
  blo : ∀ i, 2 * lo i < n + 2
  sup : ∀ i, Sep φ (up i)
  slo : ∀ i, Sep φ (lo i)

lemma exists_data {φ : Fin m → Fin n → ℝ} (hm : 2 * n + 4 ≤ m)
    (H : ∀ i, ∀ c : ℝ, Sep φ (univ.filter fun j => c < φ j i).card) : Nonempty (Data φ) := by
  choose c h1 h2 h3 h4 using fun i => center hm i (H i)
  exact ⟨⟨c, _, _, fun _ => rfl, fun _ => rfl, h1, h2, h3, h4⟩⟩

namespace Data
variable {φ : Fin m → Fin n → ℝ} (D : Data φ)
open Classical in
/-- The units on which feature `j` differs from the centre. -/
noncomputable def supp (j : Fin m) : Finset (Fin n) := univ.filter fun i => φ j i ≠ D.c i
/-- Total support. -/
def S : ℕ := ∑ i, (D.up i + D.lo i)

lemma S_eq : ∑ j, (D.supp j).card = D.S := by
  classical
  have h : ∀ i, D.up i + D.lo i = (univ.filter fun j => φ j i ≠ D.c i).card := by
    intro i
    rw [D.hup, D.hlo, ← card_union_of_disjoint]
    · congr 1; ext j; simp only [mem_union, mem_filter, mem_univ, true_and]
      rw [or_comm]; exact ne_iff_lt_or_gt.symm
    · rw [disjoint_filter]; intro j _ h; exact not_lt.mpr h.le
  simp only [S, h, supp, card_filter]
  exact sum_comm

lemma le_S (hφ : Function.Injective φ) : m ≤ D.S + 1 := by
  classical
  have h1 : (univ.filter fun j => (D.supp j).card = 0).card ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk => hφ ?_
    simp only [mem_filter, mem_univ, true_and, card_eq_zero, supp, filter_eq_empty_iff, not_not] at hj hk
    funext i; rw [@hj i trivial, @hk i trivial]
  have h2 : (univ.filter fun j => ¬ (D.supp j).card = 0).card ≤ D.S := by
    rw [← D.S_eq, card_filter]
    refine sum_le_sum fun j _ => ?_
    split_ifs <;> omega
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => (D.supp j).card = 0)
  simp only [card_univ, Fintype.card_fin] at h3
  omega

/-- A separable size with `S ≤ 2 n u`. -/
lemma exists_u (hn : 0 < n) : ∃ u, Sep φ u ∧ 2 * u < n + 2 ∧ D.S ≤ n * (2 * u) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin n)) (fun i => max (D.up i) (D.lo i)) univ_nonempty
  refine ⟨max (D.up i) (D.lo i), ?_, ?_, ?_⟩
  · rcases max_choice (D.up i) (D.lo i) with h | h <;> rw [h]
    exacts [D.sup i, D.slo i]
  · have := D.bup i; have := D.blo i; omega
  · calc D.S ≤ ∑ _i : Fin n, 2 * max (D.up i) (D.lo i) := sum_le_sum fun k _ => by
          have := hi k (mem_univ _); omega
      _ = _ := by simp

/-- Few supports fit into a set of `2u-2` units. -/
lemma few_in {u : ℕ} (hu : Sep φ u) (hu1 : 1 ≤ u) (hm : 3 * u ≤ m) (W : Finset (Fin n)) (hW : W.card = 2 * u - 2) :
    (univ.filter fun j => D.supp j ⊆ W).card ≤ (2 * u - 2) + 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq (s := univ.filter fun j => D.supp j ⊆ W) (n := 2 * u) (by omega)
  refine radon_false hu Y (dependent D.c W Y (fun y hy p hp => ?_) (by omega)) (by omega) (by omega)
  by_contra hne
  exact hp ((mem_filter.mp (hY hy)).2 (by simp only [supp, mem_filter, mem_univ, true_and]; exact hne))

/-- **Counting core.** With `a = 2S/m`: `m (2u-1-a)^a < 2 (2u-1) n^a`. -/
lemma core (hn : 0 < n) (hm : 16 * n ≤ m) (hφ : Function.Injective φ) :
    ∃ u a : ℕ, a = 2 * D.S / m ∧ 1 ≤ a ∧ 2 * u ≤ n + 1 ∧ a * m ≤ 2 * (n * (2 * u)) ∧ 4 * a ≤ 2 * u ∧
      m * (2 * u - 1 - a) ^ a < 2 * ((2 * u - 1) * n ^ a) := by
  classical
  obtain ⟨u, hu, hu1, hu2⟩ := D.exists_u hn
  have hS := D.le_S hφ
  set a := 2 * D.S / m
  have hm0 : 0 < m := by omega
  have ha1 : 1 ≤ a := (Nat.le_div_iff_mul_le hm0).mpr (by omega)
  have ha2 : a * m ≤ 2 * D.S := Nat.div_mul_le_self _ _
  have ha3 : 2 * D.S < (a + 1) * m := by
    have := Nat.lt_div_mul_add (a := 2 * D.S) hm0; rw [add_mul, one_mul]; exact this
  have ha4 : a * m ≤ 2 * (n * (2 * u)) := by omega
  have ha5 : 4 * a ≤ 2 * u := by
    have h1 : n * (8 * a) ≤ n * (2 * u) := by nlinarith
    have := Nat.le_of_mul_le_mul_left h1 hn; omega
  refine ⟨u, a, rfl, ha1, by omega, ha4, ha5, ?_⟩
  set J := univ.filter fun j => (D.supp j).card ≤ a
  have hJ : m < 2 * J.card := by
    have h1 : (univ.filter fun j => ¬ (D.supp j).card ≤ a).card * (a + 1) ≤ D.S := by
      rw [← D.S_eq, card_eq_sum_ones, sum_mul]
      calc _ ≤ ∑ j ∈ univ.filter (fun j => ¬ (D.supp j).card ≤ a), (D.supp j).card :=
            sum_le_sum fun j hj => by have := (mem_filter.mp hj).2; omega
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => (D.supp j).card ≤ a)
    simp only [card_univ, Fintype.card_fin] at h3
    have h4 : (a + 1) * (2 * (univ.filter fun j => ¬ (D.supp j).card ≤ a).card) < (a + 1) * m := by
      calc _ = 2 * ((univ.filter fun j => ¬ (D.supp j).card ≤ a).card * (a + 1)) := by ring
        _ ≤ 2 * D.S := by omega
        _ < _ := ha3
    have h5 := Nat.lt_of_mul_lt_mul_left h4
    show m < 2 * (univ.filter fun j => (D.supp j).card ≤ a).card
    omega
  have h := few_small_pow D.supp (a := a) (w := 2 * u - 2) (by omega) (by omega)
    (fun W hW => D.few_in hu (by omega) (by omega) W hW)
  have e1 : 2 * u - 2 + 1 = 2 * u - 1 := by omega
  rw [e1] at h
  have h0 : 0 < (2 * u - 1 - a) ^ a := pow_pos (by omega) _
  calc m * (2 * u - 1 - a) ^ a < 2 * J.card * (2 * u - 1 - a) ^ a := Nat.mul_lt_mul_of_pos_right hJ h0
    _ = 2 * (J.card * (2 * u - 1 - a) ^ a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- The core in real numbers: `m/(2n) < ((8 n²/m)/(3a))^a`. -/
lemma core_real (hn : 0 < n) (hm : 16 * n ≤ m) (hφ : Function.Injective φ) :
    ∃ a : ℕ, a = 2 * D.S / m ∧ 1 ≤ a ∧
      (m : ℝ) / (2 * n) < (8 / 3 * ((n : ℝ) ^ 2 / m) / a) ^ a := by
  obtain ⟨u, a, ha, ha1, hu, hau, h4, h⟩ := D.core hn hm hφ
  refine ⟨a, ha, ha1, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hmn : (16 : ℝ) * n ≤ m := by exact_mod_cast hm
  set z : ℝ := ((2 * u - 1 - a : ℕ) : ℝ)
  have hz : z = 2 * u - 1 - a := by
    simp only [z]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hauR : (a : ℝ) * m ≤ 2 * (n * (2 * u)) := by exact_mod_cast hau
  have hz1 : 3 / 8 * (a * m / n) ≤ z := by
    have h1 : (a : ℝ) * m / n / 2 ≤ 2 * u := by
      rw [div_div, div_le_iff₀ (by positivity)]; linarith
    have h2 : 16 * (a : ℝ) ≤ a * m / n := by
      rw [le_div_iff₀ hn']; nlinarith
    rw [hz]; linarith
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz1
  have hR : (m : ℝ) * z ^ a < 2 * ((2 * u - 1 : ℕ) * (n : ℝ) ^ a) := by
    have h' := (Nat.cast_lt (α := ℝ)).mpr h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h'
  have hun : ((2 * u - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * u - 1 ≤ n)
  have h3 : (m : ℝ) * z ^ a < 2 * n * (n : ℝ) ^ a := by
    refine hR.trans_le ?_
    rw [← mul_assoc]; gcongr
  calc (m : ℝ) / (2 * n) < (n : ℝ) ^ a / z ^ a := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    _ = (n / z) ^ a := by rw [div_pow]
    _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ a
        rw [div_le_iff₀ hz0]
        calc (n : ℝ) = 8 / 3 * ((n : ℝ) ^ 2 / m) / a * (3 / 8 * (a * m / n)) := by field_simp
          _ ≤ _ := by gcongr
end Data

lemma pow_div_le_exp {y : ℝ} (hy : 0 ≤ y) {a : ℕ} (ha : 1 ≤ a) : (8 / 3 * y / a) ^ a ≤ Real.exp y := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have he : (8 : ℝ) / 3 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h1 : 8 / 3 * y / a ≤ Real.exp (y / a) := by
    calc 8 / 3 * y / a = 8 / 3 * (y / a) := by ring
      _ ≤ Real.exp 1 * (y / a) := by gcongr
      _ ≤ Real.exp 1 * Real.exp (y / a - 1) := by
          gcongr; have := Real.add_one_le_exp (y / a - 1); linarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ (Real.exp (y / a)) ^ a := pow_le_pow_left₀ (by positivity) h1 a
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; field_simp

/-- **Width bound for one layer per step**, for any format, any monotone activations and arbitrary real weights:
if every permutation of `m ≥ 16 n` features has a one-layer step, then `m log(m/(2n)) < n²`. -/
theorem one_layer_width {φ : Fin m → Fin n → ℝ} {σ : Fin n → ℝ → ℝ} (hσ : ∀ i, Monotone (σ i))
    (hφ : Function.Injective φ) (hn : 0 < n) (hm : 16 * n ≤ m) (H : OneLayer φ σ) :
    (m : ℝ) * Real.log (m / (2 * n)) < (n : ℝ) ^ 2 := by
  obtain ⟨D⟩ := exists_data (by omega) (fun i c => level_sep hσ H i c)
  obtain ⟨a, -, ha, h⟩ := D.core_real hn hm hφ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 := h.trans_le (pow_div_le_exp (y := (n : ℝ) ^ 2 / m) (by positivity) ha)
  rw [← Real.log_lt_iff_lt_exp (by positivity)] at h1
  rw [lt_div_iff₀ hm'] at h1; linarith
end SuperGap.Depth
