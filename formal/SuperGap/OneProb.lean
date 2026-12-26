import SuperGap.OneCert
/-!
# Good keys exist

Random keys expand, and no key is used by many features.
-/
open Finset
namespace SuperGap.One
variable {m C P : ℕ}

/-- `C(N, b) (b / N)^b ≤ e^b`, in the form that is needed. -/
lemma choose_le (N b : ℕ) (hb : 0 < b) : (N.choose b : ℝ) * (b : ℝ) ^ b ≤ (3 * N : ℝ) ^ b := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.choose_eq_zero_of_lt hb]; simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases hbN : b ≤ N
  · have h1 : ((b : ℝ) / N) ^ b * N.choose b ≤ (1 + b / N) ^ N := by
      rw [add_comm, add_pow]
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => ((b : ℝ) / N) ^ k * 1 ^ (N - k) * N.choose k) (fun k _ => by positivity)
        (mem_range.mpr (Nat.lt_succ_of_le hbN)))
      simp
    have h2 : (1 + (b : ℝ) / N) ^ N ≤ 3 ^ b := by
      calc (1 + (b : ℝ) / N) ^ N ≤ Real.exp (b / N) ^ N := by gcongr; linarith [Real.add_one_le_exp ((b : ℝ) / N)]
        _ = Real.exp 1 ^ b := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; field_simp
        _ ≤ 3 ^ b := by gcongr; linarith [Real.exp_one_lt_d9]
    have h3 := h1.trans h2
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
    rw [mul_pow]; linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- All ways to give out the keys. -/
abbrev Keys (C m P : ℕ) := Fin C → Fin m → Fin P

/-- Positions in `E` repeat, inside their block, the key of a position of `Z` outside `E`. -/
def Rep (Z : Finset (Fin m)) (E : Finset (Fin C × Fin m)) (K : Keys C m P) : Prop :=
  ∀ q ∈ E, ∃ j ∈ Z, (q.1, j) ∉ E ∧ K q.1 j = K q.1 q.2

open Classical in
lemma card_rep (Z : Finset (Fin m)) (E : Finset (Fin C × Fin m)) :
    ((univ.filter fun K : Keys C m P => Rep Z E K).card : ℕ) * P ^ E.card ≤ P ^ (C * m) * Z.card ^ E.card := by
  have h1 : (univ.filter fun K : Keys C m P => Rep Z E K).card ≤ Fintype.card (({q // q ∉ E} → Fin P) × ({q // q ∈ E} → Z)) := by
    have hch : ∀ K : {K : Keys C m P // Rep Z E K}, ∀ q : {q // q ∈ E}, ∃ j : Z, (q.1.1, j.1) ∉ E ∧ K.1 q.1.1 j.1 = K.1 q.1.1 q.1.2 := by
      intro K q; obtain ⟨j, hj, h⟩ := K.2 q.1 q.2; exact ⟨⟨j, hj⟩, h⟩
    choose f hf using hch
    rw [← Fintype.card_subtype]
    refine Fintype.card_le_of_injective (fun K => (fun q => K.1 q.1.1 q.1.2, f K)) fun K K' h => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hout : ∀ q : Fin C × Fin m, q ∉ E → K.1 q.1 q.2 = K'.1 q.1 q.2 := fun q hq => congrFun h1 ⟨q, hq⟩
    apply Subtype.ext; funext c j
    by_cases hq : (c, j) ∈ E
    · obtain ⟨a1, a2⟩ := hf K ⟨_, hq⟩
      obtain ⟨b1, b2⟩ := hf K' ⟨_, hq⟩
      rw [← h2] at b1 b2
      rw [← a2, ← b2]; exact hout _ a1
    · exact hout _ hq
  have h2 : Fintype.card (({q // q ∉ E} → Fin P) × ({q // q ∈ E} → Z)) = P ^ (C * m - E.card) * Z.card ^ E.card := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
    congr 2
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h3 : E.card ≤ C * m := (card_le_univ _).trans (by simp)
  calc _ ≤ P ^ (C * m - E.card) * Z.card ^ E.card * P ^ E.card := Nat.mul_le_mul_right _ (h1.trans h2.le)
    _ = P ^ (C * m - E.card + E.card) * Z.card ^ E.card := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel h3]

/-- If the keys of `Z` have at least `e` coincidences then `e` positions repeat other ones. -/
lemma exists_rep (K : Keys C m P) (Z : Finset (Fin m)) (e : ℕ) (h : (nb K Z).card + e ≤ C * Z.card) :
    ∃ E ∈ ((univ : Finset (Fin C)) ×ˢ Z).powersetCard e, Rep Z E K := by
  classical
  have hch : ∀ p : {p // p ∈ nb K Z}, ∃ j ∈ Z, K p.1.1 j = p.1.2 := fun p => mem_nb.mp p.2
  choose f hf1 hf2 using hch
  let A := (univ : Finset {p // p ∈ nb K Z}).image fun p => (p.1.1, f p)
  have hA : A ⊆ univ ×ˢ Z := by
    intro q hq; obtain ⟨p, -, rfl⟩ := mem_image.mp hq; exact mem_product.mpr ⟨mem_univ _, hf1 p⟩
  have hAc : A.card ≤ (nb K Z).card := card_image_le.trans (by simp)
  have h1 : e ≤ ((univ ×ˢ Z) \ A).card := by
    rw [card_sdiff_of_subset hA, card_product, card_univ, Fintype.card_fin]; omega
  obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq h1
  refine ⟨E, mem_powersetCard.mpr ⟨hE.trans sdiff_subset, hEc⟩, fun q hq => ?_⟩
  have hqZ : q.2 ∈ Z := (mem_product.mp (mem_sdiff.mp (hE hq)).1).2
  have hp : (q.1, K q.1 q.2) ∈ nb K Z := mem_nb.mpr ⟨q.2, hqZ, rfl⟩
  exact ⟨f ⟨_, hp⟩, hf1 _, fun h' => (mem_sdiff.mp (hE h')).2 (mem_image.mpr ⟨⟨_, hp⟩, mem_univ _, rfl⟩), hf2 ⟨_, hp⟩⟩

open Classical in
/-- One set `Z` rarely has many coincidences. -/
lemma bad_set (l D s : ℕ) (hl : 0 < l) (hD : 0 < D) (hP : 6 * D * s ≤ P) (hP0 : 0 < P) (Z : Finset (Fin m)) (hZ : Z.card ≤ s) (hZ0 : 0 < Z.card) :
    ((univ.filter fun K : Keys (D * l) m P => (nb K Z).card + l * Z.card ≤ D * l * Z.card).card : ℝ) * 2 ^ (l * Z.card) ≤ (P : ℝ) ^ (D * l * m) := by
  set z := Z.card with hz
  set b := l * z with hb
  have hb0 : 0 < b := Nat.mul_pos hl hZ0
  set EE := ((univ : Finset (Fin (D * l))) ×ˢ Z).powersetCard b with hEE
  have hc : EE.card = (D * l * z).choose b := by rw [hEE, card_powersetCard, card_product, card_univ, Fintype.card_fin]
  have h1 : (univ.filter fun K : Keys (D * l) m P => (nb K Z).card + l * Z.card ≤ D * l * Z.card) ⊆
      EE.biUnion fun E => univ.filter fun K => Rep Z E K := by
    intro K hK
    obtain ⟨E, hE, hr⟩ := exists_rep K Z b (mem_filter.mp hK).2
    exact mem_biUnion.mpr ⟨E, hE, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have h2 : ∀ E ∈ EE, ((univ.filter fun K : Keys (D * l) m P => Rep Z E K).card : ℝ) ≤ (P : ℝ) ^ (D * l * m) * (z : ℝ) ^ b / (P : ℝ) ^ b := by
    intro E hE
    rw [le_div_iff₀ (by positivity)]
    have := card_rep (P := P) Z E
    rw [(mem_powersetCard.mp hE).2] at this
    exact_mod_cast this
  have h3 : ((univ.filter fun K : Keys (D * l) m P => (nb K Z).card + l * Z.card ≤ D * l * Z.card).card : ℝ) ≤
      ((D * l * z).choose b : ℝ) * ((P : ℝ) ^ (D * l * m) * (z : ℝ) ^ b / (P : ℝ) ^ b) := by
    calc _ ≤ ((EE.biUnion fun E => univ.filter fun K : Keys (D * l) m P => Rep Z E K).card : ℝ) := by exact_mod_cast card_le_card h1
      _ ≤ ∑ E ∈ EE, ((univ.filter fun K : Keys (D * l) m P => Rep Z E K).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _E ∈ EE, (P : ℝ) ^ (D * l * m) * (z : ℝ) ^ b / (P : ℝ) ^ b := sum_le_sum h2
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc]
  have h4 := choose_le (D * l * z) b hb0
  have h5 : (3 * ((D * l * z : ℕ) : ℝ)) ^ b = (3 * D : ℝ) ^ b * (b : ℝ) ^ b := by rw [← mul_pow]; congr 1; rw [hb]; push_cast; ring
  rw [h5] at h4
  have hbr : (0 : ℝ) < (b : ℝ) ^ b := by positivity
  have h6 : ((D * l * z).choose b : ℝ) ≤ (3 * D : ℝ) ^ b := le_of_mul_le_mul_right h4 hbr
  have h7 : (3 * D : ℝ) ^ b * (z : ℝ) ^ b * 2 ^ b ≤ (P : ℝ) ^ b := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : 3 * D * z * 2 ≤ P := by calc 3 * D * z * 2 = 6 * D * z := by ring
        _ ≤ 6 * D * s := Nat.mul_le_mul_left _ hZ
        _ ≤ P := hP
    exact_mod_cast this
  calc _ ≤ ((D * l * z).choose b : ℝ) * ((P : ℝ) ^ (D * l * m) * (z : ℝ) ^ b / (P : ℝ) ^ b) * 2 ^ b := by gcongr
    _ ≤ (3 * D : ℝ) ^ b * ((P : ℝ) ^ (D * l * m) * (z : ℝ) ^ b / (P : ℝ) ^ b) * 2 ^ b := by gcongr
    _ = (P : ℝ) ^ (D * l * m) * (((3 * D : ℝ) ^ b * (z : ℝ) ^ b * 2 ^ b) / (P : ℝ) ^ b) := by ring
    _ ≤ (P : ℝ) ^ (D * l * m) * 1 := by gcongr; exact (div_le_one (by positivity)).mpr h7
    _ = _ := mul_one _

open Classical in
/-- One key is rarely used by many features. -/
lemma bad_deg (t : ℕ) (ht : 0 < t) (hP0 : 0 < P) (hP : 6 * m ≤ t * P) (p : Fin C × Fin P) :
    ((univ.filter fun K : Keys C m P => t ≤ deg K univ p).card : ℝ) * 2 ^ t ≤ (P : ℝ) ^ (C * m) := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have h1 : (univ.filter fun K : Keys C m P => t ≤ deg K univ p) ⊆ ((univ : Finset (Fin m)).powersetCard t).biUnion fun S =>
      Fintype.piFinset fun c => Fintype.piFinset fun j => if c = p.1 ∧ j ∈ S then {p.2} else univ := by
    intro K hK
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (mem_filter.mp hK).2
    refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, Fintype.mem_piFinset.mpr fun c => Fintype.mem_piFinset.mpr fun j => ?_⟩
    split_ifs with h
    · rw [mem_singleton, h.1]; exact (mem_filter.mp (hS h.2)).2
    · exact mem_univ _
  have h2 : ∀ S ∈ (univ : Finset (Fin m)).powersetCard t,
      ((Fintype.piFinset fun c : Fin C => Fintype.piFinset fun j : Fin m => if c = p.1 ∧ j ∈ S then {p.2} else (univ : Finset (Fin P))).card : ℝ) =
        (P : ℝ) ^ (C * m) / (P : ℝ) ^ t := by
    intro S hS
    have hSc := (mem_powersetCard.mp hS).2
    rw [eq_div_iff (by positivity)]
    have e1 : ∀ c, (Fintype.piFinset fun j : Fin m => if c = p.1 ∧ j ∈ S then {p.2} else (univ : Finset (Fin P))).card = if c = p.1 then P ^ (m - t) else P ^ m := by
      intro c
      rw [Fintype.card_piFinset]
      by_cases hc : c = p.1
      · simp only [hc, true_and, if_true]
        rw [← prod_mul_prod_compl S, prod_congr rfl fun j hj => by rw [if_pos hj, card_singleton], prod_const_one, one_mul,
          prod_congr rfl fun j hj => by rw [if_neg (mem_compl.mp hj), card_univ, Fintype.card_fin], prod_const, card_compl, hSc, Fintype.card_fin]
      · simp [hc]
    have hC : 0 < C := lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
    have htm : t ≤ m := by rw [← hSc]; exact (card_le_univ _).trans (by simp)
    rw [Fintype.card_piFinset, prod_congr rfl fun c _ => e1 c, ← mul_prod_erase _ _ (mem_univ p.1), if_pos rfl,
      prod_congr rfl fun c hc => by rw [if_neg (ne_of_mem_erase hc)], prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    obtain ⟨C', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hC.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [add_mul, one_mul, mul_comm m C']; omega
  have h3 : ((univ.filter fun K : Keys C m P => t ≤ deg K univ p).card : ℝ) ≤ (m.choose t : ℝ) * ((P : ℝ) ^ (C * m) / (P : ℝ) ^ t) := by
    refine ((Nat.cast_le (α := ℝ)).mpr ((card_le_card h1).trans card_biUnion_le)).trans (le_of_eq ?_)
    rw [Nat.cast_sum, sum_congr rfl h2, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  have h4 := choose_le m t ht
  have htr : (0 : ℝ) < (t : ℝ) ^ t := by positivity
  have h5 : (3 * m : ℝ) ^ t * 2 ^ t ≤ (t : ℝ) ^ t * (P : ℝ) ^ t := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : 3 * m * 2 ≤ t * P := by omega
    exact_mod_cast this
  have h6 : (m.choose t : ℝ) * 2 ^ t ≤ (P : ℝ) ^ t := by
    refine le_of_mul_le_mul_left ?_ htr
    calc (t : ℝ) ^ t * ((m.choose t : ℝ) * 2 ^ t) = (m.choose t : ℝ) * (t : ℝ) ^ t * 2 ^ t := by ring
      _ ≤ (3 * m : ℝ) ^ t * 2 ^ t := by gcongr
      _ ≤ _ := h5
  calc _ ≤ (m.choose t : ℝ) * ((P : ℝ) ^ (C * m) / (P : ℝ) ^ t) * 2 ^ t := by gcongr
    _ = (P : ℝ) ^ (C * m) * ((m.choose t : ℝ) * 2 ^ t / (P : ℝ) ^ t) := by ring
    _ ≤ (P : ℝ) ^ (C * m) * 1 := by gcongr; exact (div_le_one (by positivity)).mpr h6
    _ = _ := mul_one _

/-- **Good keys exist.** -/
theorem exists_good_keys (l D s t : ℕ) (hl : 0 < l) (hD : 0 < D) (ht : 0 < t) (hP0 : 0 < P) (hPs : 6 * D * s ≤ P) (hPt : 6 * m ≤ t * P)
    (hlm : 4 * m ≤ 2 ^ l) (htP : 4 * (D * l * P) ≤ 2 ^ t) :
    ∃ K : Keys (D * l) m P, Expands K s D ∧ ∀ p, deg K univ p < t := by
  classical
  by_contra hno
  push Not at hno
  set M : ℝ := (P : ℝ) ^ (D * l * m) with hM
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have hM0 : 0 < M := by positivity
  let ZZ := (univ : Finset (Finset (Fin m))).filter fun Z => 0 < Z.card ∧ Z.card ≤ s
  have hcov : (univ : Finset (Keys (D * l) m P)) ⊆ (ZZ.biUnion fun Z => univ.filter fun K => (nb K Z).card + l * Z.card ≤ D * l * Z.card) ∪
      (univ : Finset (Fin (D * l) × Fin P)).biUnion fun p => univ.filter fun K => t ≤ deg K univ p := by
    intro K _
    by_cases hK : Expands K s D
    · obtain ⟨p, hp⟩ := hno K hK
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)
    · unfold Expands at hK; push Not at hK
      obtain ⟨Z, hZ, hb⟩ := hK
      refine mem_union_left _ (mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨mem_univ _, ?_, hZ⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
      · rcases Nat.eq_zero_or_pos Z.card with h0 | h0
        · rw [h0] at hb; simp at hb
        · exact h0
      · have e : D * l * Z.card = D * (l * Z.card) := by ring
        rw [e] at hb ⊢
        rw [← mul_add] at hb
        exact (lt_of_mul_lt_mul_left hb (Nat.zero_le _)).le
  have h1 : M ≤ ∑ Z ∈ ZZ, ((univ.filter fun K : Keys (D * l) m P => (nb K Z).card + l * Z.card ≤ D * l * Z.card).card : ℝ) +
      ∑ p : Fin (D * l) × Fin P, ((univ.filter fun K : Keys (D * l) m P => t ≤ deg K univ p).card : ℝ) := by
    have hu : M = ((univ : Finset (Keys (D * l) m P)).card : ℝ) := by
      rw [card_univ, hM]; simp only [Keys, Fintype.card_fun, Fintype.card_fin]; push_cast; rw [← pow_mul, mul_comm m]
    rw [hu]
    refine ((Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans (card_union_le _ _))).trans ?_
    rw [Nat.cast_add]; exact add_le_add (by exact_mod_cast card_biUnion_le) (by exact_mod_cast card_biUnion_le)
  have h2 : ∑ p : Fin (D * l) × Fin P, ((univ.filter fun K : Keys (D * l) m P => t ≤ deg K univ p).card : ℝ) ≤ M / 4 := by
    calc _ ≤ ∑ _p : Fin (D * l) × Fin P, M / 2 ^ t := sum_le_sum fun p _ => by rw [le_div_iff₀ (by positivity)]; exact bad_deg t ht hP0 hPt p
      _ = (D * l * P : ℕ) * (M / 2 ^ t) := by rw [sum_const, card_univ, nsmul_eq_mul]; simp
      _ ≤ M / 4 := by
          have : (4 : ℝ) * (D * l * P : ℕ) ≤ 2 ^ t := by exact_mod_cast htP
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have h3 : ∑ Z ∈ ZZ, ((univ.filter fun K : Keys (D * l) m P => (nb K Z).card + l * Z.card ≤ D * l * Z.card).card : ℝ) ≤ M / 2 := by
    have hx : ∀ Z ∈ ZZ, ((univ.filter fun K : Keys (D * l) m P => (nb K Z).card + l * Z.card ≤ D * l * Z.card).card : ℝ) ≤ M * (1 / 2 ^ l) ^ Z.card := by
      intro Z hZ
      obtain ⟨-, h0, hs⟩ := mem_filter.mp hZ
      have := bad_set l D s hl hD hPs hP0 Z hs h0
      rw [div_pow, one_pow, ← pow_mul, mul_one_div, le_div_iff₀ (by positivity)]
      exact this
    have hmr : (m : ℝ) * (1 / 2 ^ l) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4 : ℝ) * m ≤ 2 ^ l := by exact_mod_cast hlm
      linarith
    have hexp : ∑ Z ∈ (univ : Finset (Finset (Fin m))), ((1 : ℝ) / 2 ^ l) ^ (Finset.card Z) = (1 / 2 ^ l + 1) ^ m := by
      have := (Finset.prod_add_one (s := (univ : Finset (Fin m))) (f := fun _ => (1 : ℝ) / 2 ^ l))
      rw [prod_const, card_univ, Fintype.card_fin] at this
      rw [this, ← powerset_univ]
      exact sum_congr rfl fun Z _ => (prod_const _).symm
    have hle : (1 / 2 ^ l + 1 : ℝ) ^ m ≤ 3 / 2 := by
      calc (1 / 2 ^ l + 1 : ℝ) ^ m ≤ Real.exp (1 / 2 ^ l) ^ m := by gcongr; exact Real.add_one_le_exp _
        _ = Real.exp (m * (1 / 2 ^ l)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hmr
        _ ≤ 3 / 2 := by
            have := Real.abs_exp_sub_one_sub_id_le (x := 1 / 4) (by norm_num [abs_of_pos])
            have := (abs_le.mp this).2
            linarith
    have hsub : ZZ ⊆ univ.erase ∅ := by
      intro Z hZ
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl; simpa using (mem_filter.mp hZ).2.1
    calc _ ≤ ∑ Z ∈ ZZ, M * ((1 : ℝ) / 2 ^ l) ^ Z.card := sum_le_sum hx
      _ ≤ ∑ Z ∈ (univ : Finset (Finset (Fin m))).erase ∅, M * ((1 : ℝ) / 2 ^ l) ^ Z.card := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = M * ((1 / 2 ^ l + 1) ^ m - 1) := by
          rw [← mul_sum, ← hexp, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin m)))]; simp
      _ ≤ M * (3 / 2 - 1) := by gcongr
      _ = M / 2 := by ring
  linarith

end SuperGap.One
