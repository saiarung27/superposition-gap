import SuperGap.TypicalCount
/-!
# One layer fails for most permutations: the counting step

`Ord φ ψ π`: some weights order the features at every output unit as the target state does. This is the only thing that the
proof uses about a one-layer step from the format `φ` to the format `ψ`. Exact steps with monotone activations have it, and noisy
steps too (`TypicalMain.lean`).
-/
open Finset
namespace SuperGap.Typ
variable {m n : ℕ}

def Ord (φ ψ : Fin m → Fin n → ℤ) (π : Equiv.Perm (Fin m)) : Prop :=
  ∃ W : Fin n → Fin n → ℝ, ∀ i j k, ψ (π j) i < ψ (π k) i → ∑ p, W i p * φ j p < ∑ p, W i p * φ k p

/-- The features sent into `T`. -/
def pre (T : Finset (Fin m)) (π : Equiv.Perm (Fin m)) : Finset (Fin m) := univ.filter fun j => π j ∈ T

lemma mem_pre {T : Finset (Fin m)} {π : Equiv.Perm (Fin m)} {j : Fin m} : j ∈ pre T π ↔ π j ∈ T := by simp [pre]

lemma card_pre (T : Finset (Fin m)) (π : Equiv.Perm (Fin m)) : (pre T π).card = T.card :=
  card_bij (fun j _ => π j) (fun _ hj => mem_pre.mp hj) (fun _ _ _ _ e => π.injective e)
    (fun k hk => ⟨π.symm k, mem_pre.mpr (by simpa using hk), by simp⟩)

/-- Number of units on which `j` differs from the centre `c`. -/
def dev (φ : Fin m → Fin n → ℤ) (c : Fin n → ℤ) (j : Fin m) : ℕ := (univ.filter fun i => φ j i ≠ c i).card

def mass (φ : Fin m → Fin n → ℤ) (c : Fin n → ℤ) : ℕ := ∑ j, dev φ c j

/-- Averages over permutations. -/
lemma sum_pre (T : Finset (Fin m)) (a : Fin m → ℕ) :
    m * ∑ π, ∑ j ∈ pre T π, a j = T.card * m.factorial * ∑ j, a j := by
  classical
  set N : Fin m → ℕ := fun j => (univ.filter fun π : Equiv.Perm (Fin m) => π j ∈ T).card with hN
  have h1 : ∀ j k, N j = N k := by
    intro j k
    refine card_bij (fun π _ => π * Equiv.swap j k) ?_ ?_ ?_
    · intro π hπ; simpa using hπ
    · intro π _ ρ _ h; exact mul_right_cancel h
    · intro π hπ
      exact ⟨π * Equiv.swap j k, by simpa using hπ, by simp [mul_assoc]⟩
  have h2 : ∑ j, N j = m.factorial * T.card := by
    simp only [hN, card_filter]
    rw [sum_comm]
    have : ∀ π : Equiv.Perm (Fin m), ∑ j, (if π j ∈ T then 1 else 0) = T.card := by
      intro π; rw [← card_filter]; exact card_pre T π
    simp only [this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have h3 : ∀ j, m * N j = m.factorial * T.card := by
    intro j; rw [← h2, sum_congr rfl fun k _ => h1 k j]; simp
  have h4 : ∑ π, ∑ j ∈ pre T π, a j = ∑ j, N j * a j := by
    simp only [pre, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
  rw [h4, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, h3]; ring

/-- Many permutations have many preimages of `T`. -/
lemma card_image_pre (P : Finset (Equiv.Perm (Fin m))) (T : Finset (Fin m)) [DecidableEq (Finset (Fin m))] :
    P.card * m.choose T.card ≤ m.factorial * (P.image (pre T)).card := by
  have hT : T.card ≤ m := (card_le_univ _).trans (by simp)
  have h2 : P.card ≤ (T.card.factorial * (m - T.card).factorial) * (P.image (pre T)).card := by
    refine card_le_mul_card_image P _ fun X hX => ?_
    refine (card_le_card ?_).trans (Depth.card_fiber X T)
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and]
    intro j; rw [← (mem_filter.mp hρ).2]; exact mem_pre
  calc _ ≤ (T.card.factorial * (m - T.card).factorial) * (P.image (pre T)).card * m.choose T.card := Nat.mul_le_mul_right _ h2
    _ = (m.choose T.card * T.card.factorial * (m - T.card).factorial) * (P.image (pre T)).card := by ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hT]

section unit
variable {φ : Fin m → Fin n → ℤ} {c : Fin n → ℤ} {K : ℕ}

/-- The count of deviating features of `X` at unit `i`, and the centred sum. -/
def cnt (φ : Fin m → Fin n → ℤ) (c : Fin n → ℤ) (X : Finset (Fin m)) (i : Fin n) : ℕ := (X.filter fun j => φ j i ≠ c i).card
def csum (φ : Fin m → Fin n → ℤ) (c : Fin n → ℤ) (X : Finset (Fin m)) (i : Fin n) : ℤ := ∑ j ∈ X, (φ j i - c i)

lemma csum_le (hK : ∀ j i, |φ j i - c i| ≤ K) (X : Finset (Fin m)) (i : Fin n) : |csum φ c X i| ≤ K * cnt φ c X i := by
  classical
  have : csum φ c X i = ∑ j ∈ X.filter (fun j => φ j i ≠ c i), (φ j i - c i) := by
    rw [csum, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h]; simp
  rw [this]
  calc _ ≤ ∑ j ∈ X.filter (fun j => φ j i ≠ c i), |φ j i - c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ X.filter (fun j => φ j i ≠ c i), (K : ℤ) := sum_le_sum fun j _ => hK j i
    _ = _ := by rw [sum_const, nsmul_eq_mul, cnt]; ring

lemma sum_cnt (X : Finset (Fin m)) : ∑ i, cnt φ c X i = ∑ j ∈ X, dev φ c j := by
  simp only [cnt, dev, card_filter]; rw [sum_comm]

lemma csum_inj {X Y : Finset (Fin m)} (hX : Cut φ X) (hc : X.card = Y.card) (h : csum φ c X = csum φ c Y) : X = Y := by
  refine cut_inj hX hc fun p => ?_
  have := congrFun h p
  simp only [csum, sum_sub_distrib, sum_const, hc] at this
  linarith

/-- **The price of one threshold set**, with the typical number of deviating entries. -/
lemma unit_bound (hn : 0 < n) (hm : 0 < m) (hK : ∀ j i, |φ j i - c i| ≤ K) (T : Finset (Fin m)) (hT : 0 < T.card)
    (P : Finset (Equiv.Perm (Fin m))) (hP : ∀ π ∈ P, Cut φ (pre T π)) {δ : ℝ} (hδ : 0 < δ)
    (hPδ : δ * m.factorial ≤ P.card) (hS : 0 < mass φ c) :
    Real.log (δ / 2) + Real.log (m.choose T.card) ≤
      (Real.log (2 * K + 1) + 3) * √(n * (2 * T.card * mass φ c / (δ * m))) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS' : (0 : ℝ) < mass φ c := by exact_mod_cast hS
  have hT' : (0 : ℝ) < T.card := by exact_mod_cast hT
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  set M : ℝ := 2 * T.card * mass φ c / (δ * m) with hM
  have hM0 : 0 < M := by positivity
  -- Markov
  set Q := P.filter fun π => ((∑ j ∈ pre T π, dev φ c j : ℕ) : ℝ) ≤ M with hQ
  have h1 : ((P.filter fun π => ¬ ((∑ j ∈ pre T π, dev φ c j : ℕ) : ℝ) ≤ M).card : ℝ) ≤ δ / 2 * m.factorial := by
    have a1 : ((P.filter fun π => ¬ ((∑ j ∈ pre T π, dev φ c j : ℕ) : ℝ) ≤ M).card : ℝ) * M ≤
        ∑ π, ((∑ j ∈ pre T π, dev φ c j : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun π hπ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _)
      exact (not_le.mp (mem_filter.mp hπ).2).le
    have a2 : (m : ℝ) * ∑ π, ((∑ j ∈ pre T π, dev φ c j : ℕ) : ℝ) = T.card * m.factorial * mass φ c := by
      exact_mod_cast sum_pre T (dev φ c)
    have a3 : δ / 2 * m.factorial * M = (T.card * m.factorial * mass φ c) / m := by rw [hM]; field_simp
    have a4 : ∑ π, ((∑ j ∈ pre T π, dev φ c j : ℕ) : ℝ) = δ / 2 * m.factorial * M := by
      rw [a3, ← a2]; field_simp
    rw [a4] at a1
    exact le_of_mul_le_mul_right a1 hM0
  have h2 : δ / 2 * m.factorial ≤ Q.card := by
    have := card_filter_add_card_filter_not (s := P) (fun π => ((∑ j ∈ pre T π, dev φ c j : ℕ) : ℝ) ≤ M)
    have h' : (Q.card : ℝ) + (P.filter fun π => ¬ ((∑ j ∈ pre T π, dev φ c j : ℕ) : ℝ) ≤ M).card = P.card := by
      exact_mod_cast this
    linarith
  have h3 : δ / 2 * m.choose T.card ≤ (Q.image (pre T)).card := by
    have a1 : (Q.card : ℝ) * m.choose T.card ≤ m.factorial * (Q.image (pre T)).card := by
      exact_mod_cast card_image_pre Q T
    have a2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (m.choose T.card))
    exact le_of_mul_le_mul_left (by linarith) hf
  have h4 := count_le hn (Q.image (pre T)) (cnt φ c) (csum φ c) K (by
      intro X hX Y hY h
      obtain ⟨π, hπ, rfl⟩ := mem_image.mp hX
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hY
      exact csum_inj (hP π (mem_filter.mp hπ).1) (by rw [card_pre, card_pre]) h)
    (fun X _ i => csum_le hK X i) hM0 (by
      intro X hX
      obtain ⟨π, hπ, rfl⟩ := mem_image.mp hX
      rw [sum_cnt]; exact (mem_filter.mp hπ).2)
  have hC : (0 : ℝ) < m.choose T.card := by
    exact_mod_cast Nat.choose_pos ((card_le_univ _).trans (by simp))
  rw [← Real.log_mul (by positivity) (by positivity), Real.log_le_iff_le_exp (by positivity)]
  exact h3.trans h4

/-- A crude bound that keeps threshold sets small. -/
lemma unit_crude (hK : ∀ j i, |φ j i - c i| ≤ K) (T : Finset (Fin m))
    (P : Finset (Equiv.Perm (Fin m))) (hP : ∀ π ∈ P, Cut φ (pre T π)) {δ : ℝ} (hPδ : δ * m.factorial ≤ P.card) :
    δ * m.choose T.card ≤ (2 * (K * m) + 1) ^ n := by
  classical
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 : δ * m.choose T.card ≤ (P.image (pre T)).card := by
    have a1 : (P.card : ℝ) * m.choose T.card ≤ m.factorial * (P.image (pre T)).card := by
      exact_mod_cast card_image_pre P T
    have a2 := mul_le_mul_of_nonneg_right hPδ (Nat.cast_nonneg (α := ℝ) (m.choose T.card))
    exact le_of_mul_le_mul_left (by linarith) hf
  have h2 : (P.image (pre T)).card ≤ (Fintype.piFinset fun _ : Fin n => Icc (-((K * m : ℕ) : ℤ)) (K * m : ℕ)).card := by
    refine card_le_card_of_injOn (csum φ c) ?_ ?_
    · intro X _
      simp only [mem_coe, Fintype.mem_piFinset, mem_Icc]
      intro i
      have a := csum_le hK X i
      have b : cnt φ c X i ≤ m := (card_le_univ _).trans (by simp)
      have b' : (K : ℤ) * cnt φ c X i ≤ (K * m : ℕ) := by push_cast; gcongr
      exact abs_le.mp (a.trans b')
    · intro X hX Y hY h
      obtain ⟨π, hπ, rfl⟩ := mem_image.mp (mem_coe.mp hX)
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp (mem_coe.mp hY)
      exact csum_inj (hP π hπ) (by rw [card_pre, card_pre]) h
  rw [Fintype.card_piFinset] at h2
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin] at h2
  have e : (((K * m : ℕ) : ℤ) + 1 - -((K * m : ℕ) : ℤ)).toNat = 2 * (K * m) + 1 := by omega
  rw [e] at h2
  exact h1.trans (by exact_mod_cast h2)
end unit

/-- A median. -/
lemma exists_median (hm : 0 < m) (f : Fin m → ℤ) : ∃ c ∈ univ.image f,
    2 * (univ.filter fun j => c < f j).card ≤ m ∧ 2 * (univ.filter fun j => f j < c).card ≤ m := by
  classical
  set V := univ.image f with hV
  set G := V.filter fun c => 2 * (univ.filter fun j => c < f j).card ≤ m with hG
  have hVn : V.Nonempty := ⟨f ⟨0, hm⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hGn : G.Nonempty := by
    refine ⟨V.max' hVn, mem_filter.mpr ⟨V.max'_mem hVn, ?_⟩⟩
    rw [filter_false_of_mem]
    · simp
    · intro j _; exact not_lt.mpr (V.le_max' _ (mem_image_of_mem _ (mem_univ _)))
  have hc := G.min'_mem hGn
  set c := G.min' hGn
  refine ⟨c, (mem_filter.mp hc).1, (mem_filter.mp hc).2, ?_⟩
  by_contra hcon
  push Not at hcon
  set L := V.filter fun x => x < c with hL
  have hLn : L.Nonempty := by
    have : (univ.filter fun j => f j < c).Nonempty := by rw [← card_pos]; omega
    obtain ⟨j, hj⟩ := this
    exact ⟨f j, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hj).2⟩⟩
  have hb := L.max'_mem hLn
  set b := L.max' hLn
  have hbc : b < c := (mem_filter.mp hb).2
  have h1 : (univ.filter fun j => b < f j) ⊆ univ.filter fun j => ¬ f j < c := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    intro h
    exact absurd (L.le_max' (f j) (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), h⟩)) (not_le.mpr hj)
  have h2 := card_le_card h1
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => f j < c)
  rw [card_univ, Fintype.card_fin] at h3
  have : b ∈ G := mem_filter.mpr ⟨(mem_filter.mp hb).1, by omega⟩
  exact absurd (G.min'_le b this) (not_le.mpr hbc)

/-- The threshold sets of the target are cut on the source. -/
lemma Ord.cut_up {φ ψ : Fin m → Fin n → ℤ} {π : Equiv.Perm (Fin m)} (h : Ord φ ψ π) (i : Fin n) (c : ℤ) :
    Cut φ (pre (univ.filter fun j => c < ψ j i) π) := by
  obtain ⟨W, hW⟩ := h
  refine ⟨W i, fun j hj k hk => hW i k j ?_⟩
  simp only [mem_pre, mem_filter, mem_univ, true_and] at hj hk
  omega

lemma Ord.cut_lo {φ ψ : Fin m → Fin n → ℤ} {π : Equiv.Perm (Fin m)} (h : Ord φ ψ π) (i : Fin n) (c : ℤ) :
    Cut φ (pre (univ.filter fun j => ψ j i < c) π) := by
  obtain ⟨W, hW⟩ := h
  refine ⟨fun p => - W i p, fun j hj k hk => ?_⟩
  simp only [mem_pre, mem_filter, mem_univ, true_and] at hj hk
  have := hW i j k (by omega)
  simp only [neg_mul, sum_neg_distrib]; linarith

lemma mass_eq (ψ : Fin m → Fin n → ℤ) (c : Fin n → ℤ) :
    mass ψ c = ∑ i, ((univ.filter fun j => c i < ψ j i).card + (univ.filter fun j => ψ j i < c i).card) := by
  classical
  simp only [mass, dev, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (ψ j i) (c i) with h | h | h
  · simp [h, h.ne, h.le]
  · simp [h]
  · simp [h, h.ne', h.le]

/-- **One layer divides the mass.** If a fraction `δ` of the permutations has a one-layer step from `φ` to `ψ`, then
`δ m Λ² · mass ψ ≤ 16 L² n² · mass φ`, where every threshold set of size `d` of `ψ` has `d Λ ≤ log (m choose d)`. -/
theorem mass_step {φ ψ : Fin m → Fin n → ℤ} {c c' : Fin n → ℤ} {K : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hK : ∀ j i, |φ j i - c i| ≤ K) (P : Finset (Equiv.Perm (Fin m))) (hP : ∀ π ∈ P, Ord φ ψ π) {δ Λ : ℝ} (hδ : 0 < δ)
    (hPδ : δ * m.factorial ≤ P.card) (hS : 0 < mass φ c) (hΛ : 0 ≤ Λ) (hΛδ : Real.log (2 / δ) ≤ Λ / 2)
    (h1 : ∀ i, (univ.filter fun j => c' i < ψ j i).card * Λ ≤ Real.log (m.choose (univ.filter fun j => c' i < ψ j i).card))
    (h2 : ∀ i, (univ.filter fun j => ψ j i < c' i).card * Λ ≤ Real.log (m.choose (univ.filter fun j => ψ j i < c' i).card)) :
    δ * m * Λ ^ 2 * mass ψ c' ≤ 16 * (Real.log (2 * K + 1) + 3) ^ 2 * n ^ 2 * mass φ c := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS' : (0 : ℝ) < mass φ c := by exact_mod_cast hS
  set L := Real.log (2 * K + 1) + 3 with hL
  have hL0 : 0 < L := by
    have : 0 ≤ Real.log (2 * (K : ℝ) + 1) := Real.log_nonneg (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg _; linarith)
    linarith
  have key : ∀ T : Finset (Fin m), (∀ π ∈ P, Cut φ (pre T π)) → T.card * Λ ≤ Real.log (m.choose T.card) →
      δ * m * Λ ^ 2 * T.card ≤ 8 * L ^ 2 * n * mass φ c := by
    intro T hT hTΛ
    rcases Nat.eq_zero_or_pos T.card with h0 | h0
    · rw [h0]; simp; positivity
    have h0' : (1 : ℝ) ≤ T.card := by exact_mod_cast h0
    have a1 := unit_bound hn hm hK T h0 P hT hδ hPδ hS
    have a2 : Real.log (δ / 2) = - Real.log (2 / δ) := by rw [← Real.log_inv]; congr 1; rw [inv_div]
    have a3 : T.card * Λ / 2 ≤ L * √(n * (2 * T.card * mass φ c / (δ * m))) := by
      rw [a2] at a1; nlinarith
    have a4 := pow_le_pow_left₀ (by positivity) a3 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at a4
    have a5 : δ * m * (T.card * Λ / 2) ^ 2 ≤ L ^ 2 * (n * (2 * T.card * mass φ c)) := by
      calc _ ≤ δ * m * (L ^ 2 * (n * (2 * T.card * mass φ c / (δ * m)))) := by gcongr
        _ = _ := by field_simp
    have a6 : (T.card : ℝ) * (δ * m * Λ ^ 2 * T.card) ≤ T.card * (8 * L ^ 2 * n * mass φ c) := by nlinarith
    exact le_of_mul_le_mul_left a6 (by linarith)
  rw [mass_eq ψ c']
  push_cast
  rw [mul_sum]
  calc _ ≤ ∑ _i : Fin n, 2 * (8 * L ^ 2 * n * mass φ c) := by
        refine sum_le_sum fun i _ => ?_
        have b1 := key _ (fun π hπ => (hP π hπ).cut_up i (c' i)) (h1 i)
        have b2 := key _ (fun π hπ => (hP π hπ).cut_lo i (c' i)) (h2 i)
        rw [mul_add]; linarith
    _ = _ := by simp; ring

end SuperGap.Typ
