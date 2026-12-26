import Mathlib
/-!
# Certificates from expansion

Every feature `j` has one key `K c j` in each of `C` blocks. If small sets of features have almost disjoint keys, then for *every* set `X` of
features that is not too large there is a weight vector with entries at most `2 / C` that gives exactly `1` on the members of `X` and almost `0`
on every other feature.
-/
open Finset
namespace SuperGap.One
variable {m C P : ℕ}

/-- The keys of the features in `Z`. -/
def nb (K : Fin C → Fin m → Fin P) (Z : Finset (Fin m)) : Finset (Fin C × Fin P) := Z.biUnion fun j => univ.image fun c => (c, K c j)

lemma mem_nb {K : Fin C → Fin m → Fin P} {Z : Finset (Fin m)} {p : Fin C × Fin P} : p ∈ nb K Z ↔ ∃ j ∈ Z, K p.1 j = p.2 := by
  simp only [nb, mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, c, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, p.1, by rw [h]⟩

/-- Sets of at most `s` features lose at most a fraction `1 / D` of their keys to coincidences. -/
def Expands (K : Fin C → Fin m → Fin P) (s D : ℕ) : Prop := ∀ Z : Finset (Fin m), Z.card ≤ s → D * (C * Z.card) ≤ D * (nb K Z).card + C * Z.card

/-- What the weight vector `w` gives on feature `j`. -/
def val (K : Fin C → Fin m → Fin P) (w : Fin C × Fin P → ℝ) (j : Fin m) : ℝ := ∑ c, w (c, K c j)

/-- Number of features of `Z` with key `p`. -/
def deg (K : Fin C → Fin m → Fin P) (Z : Finset (Fin m)) (p : Fin C × Fin P) : ℕ := (Z.filter fun j => K p.1 j = p.2).card

lemma sum_deg (K : Fin C → Fin m → Fin P) (Z : Finset (Fin m)) : ∑ p, deg K Z p = C * Z.card := by
  simp only [deg, card_filter]
  rw [sum_comm]
  have : ∀ j ∈ Z, ∑ p : Fin C × Fin P, (if K p.1 j = p.2 then 1 else 0) = C := by
    intro j _
    rw [Fintype.sum_prod_type]
    simp
  rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

lemma deg_pos {K : Fin C → Fin m → Fin P} {Z : Finset (Fin m)} {p : Fin C × Fin P} : 0 < deg K Z p ↔ p ∈ nb K Z := by
  rw [deg, card_pos, mem_nb]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, mem_filter.mpr ⟨hj, h⟩⟩

lemma card_nb_eq (K : Fin C → Fin m → Fin P) (Z : Finset (Fin m)) : (nb K Z).card = ∑ p, if 0 < deg K Z p then 1 else 0 := by
  rw [← card_filter]; congr 1; ext p; simp [deg_pos]

/-- Few keys are shared. -/
lemma card_shared {K : Fin C → Fin m → Fin P} {s D : ℕ} (h : Expands K s D) {Z : Finset (Fin m)} (hZ : Z.card ≤ s) :
    D * (univ.filter fun p => 2 ≤ deg K Z p).card ≤ C * Z.card := by
  have h1 : (nb K Z).card + (univ.filter fun p => 2 ≤ deg K Z p).card ≤ C * Z.card := by
    rw [card_nb_eq, card_filter, ← sum_add_distrib, ← sum_deg K Z]
    refine sum_le_sum fun p _ => ?_
    split_ifs <;> omega
  have h2 := h Z hZ
  have h3 := Nat.mul_le_mul_left D h1
  rw [mul_add] at h3
  omega

/-- The keys of `z` that no other member of `Z` has. -/
def priv (K : Fin C → Fin m → Fin P) (Z : Finset (Fin m)) (z : Fin m) : Finset (Fin C) := univ.filter fun c => (c, K c z) ∉ nb K (Z.erase z)

lemma exists_priv {K : Fin C → Fin m → Fin P} {s D : ℕ} (h : Expands K s D) {Z : Finset (Fin m)} (hZ : Z.card ≤ s) (hne : Z.Nonempty) :
    ∃ z ∈ Z, D * C ≤ D * (priv K Z z).card + 2 * C := by
  by_contra hc
  push Not at hc
  have hs : ∑ z ∈ Z, (priv K Z z).card = ∑ p, if deg K Z p = 1 then 1 else 0 := by
    have e : ∀ z ∈ Z, (priv K Z z).card = ∑ p : Fin C × Fin P, if K p.1 z = p.2 ∧ deg K Z p = 1 then 1 else 0 := by
      intro z hz
      rw [priv, card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_eq_single (K c z)]
      · refine if_congr ?_ rfl rfl
        simp only [true_and]
        rw [mem_nb, deg, card_eq_one]
        constructor
        · intro hn
          refine ⟨z, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hz, rfl⟩, fun y hy => ?_⟩⟩
          by_contra hyz
          exact hn ⟨y, mem_erase.mpr ⟨hyz, (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩
        · rintro ⟨y, hy⟩ ⟨u, hu, hu'⟩
          have h1 : z ∈ ({y} : Finset (Fin m)) := hy ▸ mem_filter.mpr ⟨hz, rfl⟩
          have h2 : u ∈ ({y} : Finset (Fin m)) := hy ▸ mem_filter.mpr ⟨(mem_erase.mp hu).2, hu'⟩
          exact (mem_erase.mp hu).1 ((mem_singleton.mp h2).trans (mem_singleton.mp h1).symm)
      · intro a _ ha; rw [if_neg]; rintro ⟨h', -⟩; exact ha h'.symm
      · intro h'; exact absurd (mem_univ _) h'
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : deg K Z p = 1
    · simp only [hp, and_true, if_true]; rw [← card_filter]; exact hp
    · simp [hp]
  have h1 : 2 * (nb K Z).card ≤ ∑ z ∈ Z, (priv K Z z).card + C * Z.card := by
    rw [hs, card_nb_eq, ← sum_deg K Z, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    split_ifs <;> omega
  have h2 : ∑ z ∈ Z, (D * (priv K Z z).card + 2 * C) < ∑ _z ∈ Z, D * C := sum_lt_sum_of_nonempty hne fun z hz => hc z hz
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h2
  have h3 := h Z hZ
  have h4 := Nat.mul_le_mul_left D h1
  nlinarith

/-- Any targets of size at most one can be hit exactly with weights of size at most `2 / C`. -/
lemma exists_solution {K : Fin C → Fin m → Fin P} {s D : ℕ} (h : Expands K s D) (hD : 8 ≤ D) (hC : 0 < C) (τ : Fin m → ℝ) (hτ : ∀ j, |τ j| ≤ 1) :
    ∀ n (Z : Finset (Fin m)), Z.card = n → n ≤ s → ∃ w : Fin C × Fin P → ℝ, (∀ p, |w p| ≤ 2 / C) ∧ (∀ p, p ∉ nb K Z → w p = 0) ∧ ∀ z ∈ Z, val K w z = τ z := by
  intro n
  induction n with
  | zero => intro Z hZ _; rw [card_eq_zero] at hZ; subst hZ; exact ⟨fun _ => 0, fun p => by simp; positivity, fun _ _ => rfl, by simp⟩
  | succ n ih =>
    intro Z hZ hn
    have hne : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨z, hz, hp⟩ := exists_priv h (hZ ▸ hn) hne
    obtain ⟨w, h1, h2, h3⟩ := ih (Z.erase z) (by rw [card_erase_of_mem hz]; omega) (by omega)
    have hCr : (0 : ℝ) < C := by exact_mod_cast hC
    have hDr : (8 : ℝ) ≤ D := by exact_mod_cast hD
    set u : ℝ := ((priv K Z z).card : ℝ) with hu
    have hpr : (D : ℝ) * C ≤ D * u + 2 * C := by rw [hu]; exact_mod_cast hp
    have hu34 : 3 / 4 * (C : ℝ) ≤ u := by nlinarith
    have hu0 : 0 < u := by linarith
    have huC : u ≤ C := by rw [hu]; exact_mod_cast (card_le_univ _).trans (by simp)
    set r : ℝ := (τ z - val K w z) / u with hr
    have hv : |val K w z| ≤ 1 / 2 := by
      have e : val K w z = ∑ c ∈ (priv K Z z)ᶜ, w (c, K c z) := by
        rw [val, ← sum_add_sum_compl (priv K Z z), add_eq_right]
        exact sum_eq_zero fun c hc => h2 _ (mem_filter.mp hc).2
      rw [e]
      calc _ ≤ ∑ c ∈ (priv K Z z)ᶜ, |w (c, K c z)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ (priv K Z z)ᶜ, 2 / (C : ℝ) := sum_le_sum fun c _ => h1 _
        _ = (C - u) * (2 / C) := by
            rw [sum_const, card_compl, nsmul_eq_mul, Fintype.card_fin, Nat.cast_sub ((card_le_univ _).trans (by simp))]
        _ ≤ (1 / 4 * C) * (2 / C) := by gcongr; linarith
        _ = 1 / 2 := by field_simp; norm_num
    have hrb : |r| ≤ 2 / C := by
      rw [hr, abs_div, abs_of_pos hu0, div_le_div_iff₀ hu0 hCr]
      have : |τ z - val K w z| ≤ 3 / 2 := (abs_sub _ _).trans (by linarith [hτ z])
      nlinarith
    refine ⟨fun p => if p ∈ nb K (Z.erase z) then w p else if K p.1 z = p.2 then r else 0, fun p => ?_, fun p hp => ?_, fun y hy => ?_⟩
    · dsimp only; split_ifs
      · exact h1 p
      · exact hrb
      · simp; positivity
    · dsimp only
      rw [if_neg, if_neg]
      · exact fun h' => hp (mem_nb.mpr ⟨z, hz, h'⟩)
      · intro h'; obtain ⟨j, hj, hj'⟩ := mem_nb.mp h'; exact hp (mem_nb.mpr ⟨j, (mem_erase.mp hj).2, hj'⟩)
    · by_cases hyz : y = z
      · subst hyz
        have e1 : val K (fun p => if p ∈ nb K (Z.erase y) then w p else if K p.1 y = p.2 then r else 0) y =
            ∑ c, (w (c, K c y) + if c ∈ priv K Z y then r else 0) := by
          refine sum_congr rfl fun c _ => ?_
          dsimp only
          by_cases hc : (c, K c y) ∈ nb K (Z.erase y)
          · have hn : c ∉ priv K Z y := fun h' => (mem_filter.mp h').2 hc
            rw [if_pos hc, if_neg hn, add_zero]
          · have hn : c ∈ priv K Z y := mem_filter.mpr ⟨mem_univ _, hc⟩
            rw [if_neg hc, if_pos rfl, if_pos hn, h2 _ hc, zero_add]
        rw [e1, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hu, hr]
        change val K w y + _ = _
        field_simp; ring
      · have hy' : y ∈ Z.erase z := mem_erase.mpr ⟨hyz, hy⟩
        rw [← h3 y hy']
        exact sum_congr rfl fun c _ => if_pos (mem_nb.mpr ⟨y, hy', rfl⟩)

/-- A set `X` can be enlarged a little so that no outside feature shares many keys with it. -/
lemma exists_closure {K : Fin C → Fin m → Fin P} {s D q : ℕ} (h : Expands K s D) (hq : 0 < q) (hD : 2 * q ≤ D) (hC : 0 < C) (X : Finset (Fin m))
    (hX : 2 * X.card + 1 ≤ s) :
    ∃ Z, X ⊆ Z ∧ Z.card ≤ 2 * X.card ∧ ∀ k ∉ Z, q * (univ.filter fun c => (c, K c k) ∈ nb K Z).card ≤ C := by
  classical
  let fam := univ.filter fun Z : Finset (Fin m) => X ⊆ Z ∧ Z.card ≤ 2 * X.card ∧ q * (nb K Z).card + C * Z.card ≤ q * (C * Z.card) + C * X.card
  have hcX : (nb K X).card ≤ C * X.card := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ C fun j _ => card_image_le.trans (by simp)).trans ?_)
    rw [smul_eq_mul, mul_comm]
  have hf : fam.Nonempty := ⟨X, mem_filter.mpr ⟨mem_univ _, Subset.refl _, by omega, by have := Nat.mul_le_mul_left q hcX; omega⟩⟩
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image fam card hf
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hZ
  refine ⟨Z, h1, h2, fun k hk => ?_⟩
  by_contra hc
  push Not at hc
  set a := (univ.filter fun c => (c, K c k) ∈ nb K Z).card with ha
  have h4 : (nb K (insert k Z)).card + a ≤ (nb K Z).card + C := by
    have hsub : nb K (insert k Z) ⊆ nb K Z ∪ (univ.filter fun c => (c, K c k) ∉ nb K Z).image fun c => (c, K c k) := by
      intro p hp
      obtain ⟨j, hj, hj'⟩ := mem_nb.mp hp
      by_cases hpz : p ∈ nb K Z
      · exact mem_union_left _ hpz
      · rcases mem_insert.mp hj with rfl | hj
        · have e : (p.1, K p.1 j) = p := by rw [hj']
          exact mem_union_right _ (mem_image.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, by rw [e]; exact hpz⟩, e⟩)
        · exact absurd (mem_nb.mpr ⟨j, hj, hj'⟩) hpz
    have h5 := (card_le_card hsub).trans (card_union_le _ _)
    have h6 : ((univ.filter fun c => (c, K c k) ∉ nb K Z).image fun c => (c, K c k)).card ≤ (univ.filter fun c => (c, K c k) ∉ nb K Z).card := card_image_le
    have h7 := card_filter_add_card_filter_not (s := (univ : Finset (Fin C))) (fun c => (c, K c k) ∈ nb K Z)
    rw [card_univ, Fintype.card_fin] at h7
    omega
  have h8 : (insert k Z).card = Z.card + 1 := card_insert_of_notMem hk
  have h9 : q * (nb K (insert k Z)).card + C * (insert k Z).card ≤ q * (C * (insert k Z).card) + C * X.card := by
    rw [h8]
    have := Nat.mul_le_mul_left q h4
    rw [mul_add, mul_add] at this
    have e : q * (C * (Z.card + 1)) = q * (C * Z.card) + q * C := by ring
    rw [e, mul_add, mul_one]
    omega
  by_cases hs : (insert k Z).card ≤ 2 * X.card
  · have := hmax _ (mem_filter.mpr ⟨mem_univ _, h1.trans (subset_insert _ _), hs, h9⟩)
    omega
  · have hz : Z.card = 2 * X.card := by omega
    have h10 := h (insert k Z) (by omega)
    rw [h8, hz] at h9 h10
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hD
    set N := (nb K (insert k Z)).card
    set x := X.card
    have h11 : (2 * q + t) * (q * N + C * (2 * x + 1)) ≤ (2 * q + t) * (q * (C * (2 * x + 1)) + C * x) := Nat.mul_le_mul_left _ h9
    have h12 := Nat.mul_le_mul_left q h10
    have h13 : 0 < q * C := Nat.mul_pos hq hC
    nlinarith [Nat.zero_le (t * C * (x + 1)), Nat.zero_le (q * C * x)]

/-- **The certificate.** -/
theorem exists_cert {K : Fin C → Fin m → Fin P} {s D q : ℕ} (h : Expands K s D) (hq : 0 < q) (hD : 2 * q ≤ D) (hD8 : 8 ≤ D) (hC : 0 < C)
    (X : Finset (Fin m)) (hX : 2 * X.card + 1 ≤ s) :
    ∃ w : Fin C × Fin P → ℝ, (∀ p, |w p| ≤ 2 / C) ∧ (∑ p, |w p| ≤ 4 * X.card) ∧ (∀ j ∈ X, val K w j = 1) ∧ ∀ j ∉ X, |val K w j| ≤ 2 / q := by
  classical
  obtain ⟨Z, h1, h2, h3⟩ := exists_closure h hq hD hC X hX
  obtain ⟨w, w1, w2, w3⟩ := exists_solution h hD8 hC (fun j => if j ∈ X then 1 else 0) (fun j => by split_ifs <;> simp) Z.card Z rfl (by omega)
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨w, w1, ?_, fun j hj => by rw [w3 j (h1 hj), if_pos hj], fun j hj => ?_⟩
  · have hcZ : (nb K Z).card ≤ C * Z.card := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ C fun j _ => card_image_le.trans (by simp)).trans ?_)
      rw [smul_eq_mul, mul_comm]
    calc ∑ p, |w p| = ∑ p ∈ nb K Z, |w p| := (sum_subset (subset_univ _) fun p _ hp => by rw [w2 p hp, abs_zero]).symm
      _ ≤ ∑ _p ∈ nb K Z, 2 / (C : ℝ) := sum_le_sum fun p _ => w1 p
      _ = (nb K Z).card * (2 / C) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (C * Z.card : ℕ) * (2 / C) := by gcongr
      _ = 2 * Z.card := by push_cast; field_simp
      _ ≤ 2 * ((2 * X.card : ℕ) : ℝ) := by gcongr
      _ = _ := by push_cast; ring
  · by_cases hjZ : j ∈ Z
    · rw [w3 j hjZ, if_neg hj, abs_zero]; positivity
    · have h4 := h3 j hjZ
      have h4r : (q : ℝ) * (univ.filter fun c => (c, K c j) ∈ nb K Z).card ≤ C := by exact_mod_cast h4
      calc |val K w j| = |∑ c ∈ univ.filter fun c => (c, K c j) ∈ nb K Z, w (c, K c j)| := by
            congr 1; symm; rw [val]
            exact sum_subset (subset_univ _) fun c _ hc => w2 _ fun h' => hc (mem_filter.mpr ⟨mem_univ _, h'⟩)
        _ ≤ ∑ c ∈ univ.filter fun c => (c, K c j) ∈ nb K Z, |w (c, K c j)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ univ.filter fun c => (c, K c j) ∈ nb K Z, 2 / (C : ℝ) := sum_le_sum fun c _ => w1 _
        _ = (univ.filter fun c => (c, K c j) ∈ nb K Z).card * (2 / C) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 / q := by rw [mul_div_assoc', div_le_div_iff₀ hCr hqr]; linarith

end SuperGap.One
