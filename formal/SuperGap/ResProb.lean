import SuperGap.DepthBits
/-!
# Almost every relabelling spreads well

`U = [P] ⊕ [P]` is the set of keys. Every `k` in `dom` has two keys, `inl (ka k)` and `inr (kb k)`, and at most `F` members share both.
For a uniformly random permutation `π` and classes `T p` of size at most `P`, with probability at least `1 - 1/(5m)`, for every class and
every set `A` of keys, at most `5 F |A|` members of the class have both keys in `A`.
-/
open Finset
namespace SuperGap.Res
variable {m P : ℕ}

lemma desc_le (T m s : ℕ) (h : T ≤ m) : T.descFactorial s * m ^ s ≤ m.descFactorial s * T ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (T - s) * m ≤ (m - s) * T := by
      rcases le_total T s with h' | h'
      · simp [Nat.sub_eq_zero_of_le h']
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h'
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
        have e1 : s + a - s = a := by omega
        have e2 : s + a + b - s = a + b := by omega
        rw [e1, e2]; nlinarith [Nat.zero_le (b * s)]
    calc (T - s) * T.descFactorial s * (m ^ s * m) = ((T - s) * m) * (T.descFactorial s * m ^ s) := by ring
      _ ≤ ((m - s) * T) * (m.descFactorial s * T ^ s) := Nat.mul_le_mul h1 ih
      _ = _ := by ring

/-- Permutations that send `S` into `T`. -/
lemma count_into (S T : Finset (Fin m)) :
    (univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ S, π j ∈ T).card * m ^ S.card ≤ m.factorial * T.card ^ S.card := by
  classical
  have hS : S.card ≤ m := (card_le_univ _).trans (by simp)
  have hT : T.card ≤ m := (card_le_univ _).trans (by simp)
  have h1 : (univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ S, π j ∈ T).card ≤
      T.card.choose S.card * (S.card.factorial * (m - S.card).factorial) := by
    have hsub : (univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ S, π j ∈ T) ⊆
        (powersetCard S.card T).biUnion fun S' => univ.filter fun π : Equiv.Perm (Fin m) => ∀ j, j ∈ S ↔ π j ∈ S' := by
      intro π hπ
      have hπ' := (mem_filter.mp hπ).2
      refine mem_biUnion.mpr ⟨S.image π, mem_powersetCard.mpr ⟨?_, card_image_of_injective _ π.injective⟩, ?_⟩
      · intro x hx; obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact hπ' j hj
      · refine mem_filter.mpr ⟨mem_univ _, fun j => ⟨mem_image_of_mem _, fun h => ?_⟩⟩
        obtain ⟨i, hi, e⟩ := mem_image.mp h; rwa [← π.injective e]
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun S' hS' => ?_
    have := Depth.card_fiber S S'
    rwa [(mem_powersetCard.mp hS').2] at this
  have h2 : T.card.choose S.card * S.card.factorial = T.card.descFactorial S.card := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  calc _ ≤ T.card.choose S.card * (S.card.factorial * (m - S.card).factorial) * m ^ S.card := Nat.mul_le_mul_right _ h1
    _ = (m - S.card).factorial * (T.card.descFactorial S.card * m ^ S.card) := by rw [← h2]; ring
    _ ≤ (m - S.card).factorial * (m.descFactorial S.card * T.card ^ S.card) := Nat.mul_le_mul_left _ (desc_le _ _ _ hT)
    _ = _ := by rw [← mul_assoc, Nat.factorial_mul_descFactorial hS]

lemma pow_div_fact (x : ℝ) (hx : 0 ≤ x) (s : ℕ) (hs : 0 < s) : x ^ s / s.factorial ≤ (x * Real.exp 1 / s) ^ s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h := Real.pow_div_factorial_le_exp (x := (s : ℝ)) hs'.le s
  have e : (x * Real.exp 1 / s) ^ s = x ^ s / s ^ s * Real.exp s := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]; ring
  rw [e]
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  have hp : (0 : ℝ) < (s : ℝ) ^ s := by positivity
  calc x ^ s / s.factorial = x ^ s / s ^ s * ((s : ℝ) ^ s / s.factorial) := by field_simp
    _ ≤ _ := by gcongr

section
variable {F : ℕ} (dom : Finset (Fin m)) (ka kb : Fin m → Fin P)

/-- Members with both keys in `A`. -/
def box (A : Finset (Fin P ⊕ Fin P)) : Finset (Fin m) := dom.filter fun k => .inl (ka k) ∈ A ∧ .inr (kb k) ∈ A

lemma box_card (hF : ∀ a b, (dom.filter fun k => ka k = a ∧ kb k = b).card ≤ F) (A : Finset (Fin P ⊕ Fin P)) :
    4 * (box dom ka kb A).card ≤ F * A.card ^ 2 := by
  classical
  have h1 : (box dom ka kb A).card ≤ F * (A.toLeft ×ˢ A.toRight).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun k => (ka k, kb k)) ?_ F ?_
    · intro k hk
      have := (mem_filter.mp hk).2
      exact mem_product.mpr ⟨mem_toLeft.mpr this.1, mem_toRight.mpr this.2⟩
    · rintro ⟨a, b⟩ _
      refine (card_le_card ?_).trans (hF a b)
      intro k hk
      obtain ⟨h, e⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(mem_filter.mp h).1, by simpa using e⟩
  have h2 : A.toLeft.card + A.toRight.card = A.card := card_toLeft_add_card_toRight
  rw [card_product] at h1
  calc 4 * (box dom ka kb A).card ≤ F * (4 * (A.toLeft.card * A.toRight.card)) := by nlinarith
    _ ≤ F * A.card ^ 2 := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← h2]; zify; nlinarith [sq_nonneg ((A.toLeft.card : ℤ) - A.toRight.card)]

/-- The bad permutations for one class and one set of keys. -/
lemma bad_one (hm : 0 < m) (T : Finset (Fin m)) (A : Finset (Fin P ⊕ Fin P)) (s : ℕ) :
    ((univ.filter fun π : Equiv.Perm (Fin m) => s ≤ ((box dom ka kb A).filter fun k => π k ∈ T).card).card : ℝ) ≤
      m.factorial * ((box dom ka kb A).card.choose s * ((T.card : ℝ) / m) ^ s) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : (univ.filter fun π : Equiv.Perm (Fin m) => s ≤ ((box dom ka kb A).filter fun k => π k ∈ T).card) ⊆
      (powersetCard s (box dom ka kb A)).biUnion fun S => univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ S, π j ∈ T := by
    intro π hπ
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (mem_filter.mp hπ).2
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hS.trans (filter_subset _ _), hc⟩,
      mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp (hS hj)).2⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  calc _ ≤ ((∑ S ∈ powersetCard s (box dom ka kb A), (univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ S, π j ∈ T).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _S ∈ powersetCard s (box dom ka kb A), (m.factorial : ℝ) * ((T.card : ℝ) / m) ^ s := by
        push_cast
        refine sum_le_sum fun S hS => ?_
        have h := count_into S T
        rw [(mem_powersetCard.mp hS).2] at h
        have h' : ((univ.filter fun π : Equiv.Perm (Fin m) => ∀ j ∈ S, π j ∈ T).card : ℝ) * (m : ℝ) ^ s ≤ m.factorial * (T.card : ℝ) ^ s := by
          exact_mod_cast h
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]; exact h'
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]; ring

lemma exp_six : Real.exp 1 * (Real.exp 1 / 5) ^ 5 ≤ 13 / 100 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  calc Real.exp 1 * (Real.exp 1 / 5) ^ 5 ≤ 2.7182818286 * (2.7182818286 / 5) ^ 5 := by gcongr
    _ ≤ _ := by norm_num

/-- The bound for one class and all key sets of size `t`. -/
lemma term_le (hP : 0 < P) (hmP : P ^ 2 ≤ 2 * m) (hF0 : 1 ≤ F) {t b T : ℕ} (ht : 1 ≤ t) (ht2 : t ≤ 2 * P) (hb : 4 * b ≤ F * t ^ 2)
    (hT : T ≤ P) : ((2 * P).choose t : ℝ) * (b.choose (5 * F * t) * ((T : ℝ) / m) ^ (5 * F * t)) ≤ (39 / 100) ^ t / (8 * P ^ 3) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hF' : (1 : ℝ) ≤ F := by exact_mod_cast hF0
  have hm' : (P : ℝ) ^ 2 ≤ 2 * m := by exact_mod_cast hmP
  have hm0 : (0 : ℝ) < m := by nlinarith [sq_pos_of_pos hP']
  have hb' : 4 * (b : ℝ) ≤ F * t ^ 2 := by exact_mod_cast hb
  have hT' : (T : ℝ) ≤ P := by exact_mod_cast hT
  have ht2' : (t : ℝ) ≤ 2 * P := by exact_mod_cast ht2
  set z : ℝ := t / (2 * P) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; exact ht2'
  set s := 5 * F * t with hs
  have hs0 : 0 < s := by positivity
  have hs' : (s : ℝ) = 5 * F * t := by rw [hs]; push_cast; ring
  have he := Real.exp_pos 1
  have h1 : (b.choose s : ℝ) * ((T : ℝ) / m) ^ s ≤ (Real.exp 1 * z / 5) ^ s := by
    calc (b.choose s : ℝ) * ((T : ℝ) / m) ^ s ≤ (b : ℝ) ^ s / s.factorial * ((T : ℝ) / m) ^ s := by
          gcongr; exact Nat.choose_le_pow_div s b
      _ = ((b : ℝ) * (T / m)) ^ s / s.factorial := by rw [mul_pow]; ring
      _ ≤ ((b : ℝ) * (T / m) * Real.exp 1 / s) ^ s := pow_div_fact _ (by positivity) _ hs0
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have a1 : (b : ℝ) * (T / m) ≤ F * t ^ 2 / 4 * (2 / P) := by
            have : (T : ℝ) / m ≤ 2 / P := by rw [div_le_div_iff₀ hm0 hP']; nlinarith
            have : (b : ℝ) ≤ F * t ^ 2 / 4 := by linarith
            gcongr
          calc (b : ℝ) * (T / m) * Real.exp 1 / s ≤ (F * t ^ 2 / 4 * (2 / P)) * Real.exp 1 / s := by gcongr
            _ = _ := by rw [hs', hz]; field_simp; ring
  have h2 : (Real.exp 1 * z / 5) ^ s ≤ (Real.exp 1 * z / 5) ^ (5 * t) := by
    refine pow_le_pow_of_le_one (by positivity) ?_ (by rw [hs]; nlinarith)
    have := Real.exp_one_lt_d9
    rw [div_le_one (by norm_num)]; nlinarith
  have h3 : ((2 * P).choose t : ℝ) ≤ (Real.exp 1 / z) ^ t := by
    calc ((2 * P).choose t : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t (2 * P)
      _ ≤ (((2 * P : ℕ) : ℝ) * Real.exp 1 / t) ^ t := pow_div_fact _ (by positivity) _ (by omega)
      _ = _ := by congr 1; rw [hz]; push_cast; field_simp
  have h4 : (Real.exp 1 / z) ^ t * (Real.exp 1 * z / 5) ^ (5 * t) = (Real.exp 1 * (Real.exp 1 / 5) ^ 5) ^ t * (z ^ 4) ^ t := by
    rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; field_simp
  have h5 : (z ^ 4) ^ t ≤ z ^ 3 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hz0.le hz1 (by omega)
  have h6 : (t : ℝ) ^ 3 ≤ 3 ^ t := by
    have : ∀ t : ℕ, 1 ≤ t → t ^ 3 ≤ 3 ^ t := by
      intro t ht
      rcases (by omega : t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | h
      · norm_num
      · norm_num
      · induction t, h using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          have := ih (by omega)
          have h3 : (n + 1) ^ 3 ≤ 3 * n ^ 3 := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
            have e : 3 * (3 + k) ^ 3 = (3 + k + 1) ^ 3 + (2 * k ^ 3 + 15 * k ^ 2 + 33 * k + 17) := by ring
            rw [e]; exact Nat.le_add_right _ _
          calc (n + 1) ^ 3 ≤ 3 * n ^ 3 := h3
            _ ≤ 3 * 3 ^ n := by omega
            _ = _ := by rw [pow_succ]; ring
    exact_mod_cast this t ht
  calc _ ≤ (Real.exp 1 / z) ^ t * (Real.exp 1 * z / 5) ^ (5 * t) := by gcongr; exact h1.trans h2
    _ = (Real.exp 1 * (Real.exp 1 / 5) ^ 5) ^ t * (z ^ 4) ^ t := h4
    _ ≤ (13 / 100) ^ t * z ^ 3 := by gcongr; exact exp_six
    _ = (13 / 100) ^ t * (t : ℝ) ^ 3 / (8 * P ^ 3) := by rw [hz]; field_simp; ring
    _ ≤ (13 / 100) ^ t * 3 ^ t / (8 * P ^ 3) := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

/-- **Almost every permutation spreads every class.** -/
theorem spread_prob (hP : 0 < P) (hmP : P ^ 2 ≤ 2 * m) (hPm : m ≤ P ^ 2) (hF0 : 1 ≤ F)
    (hF : ∀ a b, (dom.filter fun k => ka k = a ∧ kb k = b).card ≤ F) (T : Fin P ⊕ Fin P → Finset (Fin m)) (hT : ∀ p, (T p).card ≤ P) :
    5 * (m : ℝ) * ((univ.filter fun π : Equiv.Perm (Fin m) => ¬ ∀ p, ∀ A : Finset (Fin P ⊕ Fin P),
      ((box dom ka kb A).filter fun k => π k ∈ T p).card ≤ 5 * F * A.card).card : ℝ) ≤ m.factorial := by
  classical
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hm : 0 < m := by have := pow_pos hP 2; omega
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  set Bad : (Fin P ⊕ Fin P) → Finset (Fin P ⊕ Fin P) → Finset (Equiv.Perm (Fin m)) := fun p A =>
    univ.filter fun π => 5 * F * A.card ≤ ((box dom ka kb A).filter fun k => π k ∈ T p).card
  have hsub : (univ.filter fun π : Equiv.Perm (Fin m) => ¬ ∀ p, ∀ A : Finset (Fin P ⊕ Fin P),
      ((box dom ka kb A).filter fun k => π k ∈ T p).card ≤ 5 * F * A.card) ⊆
      univ.biUnion fun p => (univ.powerset.filter fun A => 1 ≤ A.card).biUnion fun A => Bad p A := by
    intro π hπ
    have h := (mem_filter.mp hπ).2
    push Not at h
    obtain ⟨p, A, hA⟩ := h
    refine mem_biUnion.mpr ⟨p, mem_univ _, mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨by simp, ?_⟩, mem_filter.mpr ⟨mem_univ _, hA.le⟩⟩⟩
    by_contra hc
    have : A = ∅ := by rw [← card_eq_zero]; omega
    subst this
    simp [box] at hA
  have hone : ∀ p, (((univ.powerset.filter fun A : Finset (Fin P ⊕ Fin P) => 1 ≤ A.card).biUnion fun A => Bad p A).card : ℝ) ≤
      m.factorial * (16 / 25 / (8 * P ^ 3)) := by
    intro p
    calc _ ≤ ((∑ A ∈ univ.powerset.filter fun A : Finset (Fin P ⊕ Fin P) => 1 ≤ A.card, (Bad p A).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ A ∈ univ.powerset.filter fun A : Finset (Fin P ⊕ Fin P) => 1 ≤ A.card,
            (m.factorial : ℝ) * ((39 / 100) ^ A.card / (8 * P ^ 3) / (2 * P).choose A.card) := by
          push_cast
          refine sum_le_sum fun A hA => ?_
          have hA1 := (mem_filter.mp hA).2
          have hA2 : A.card ≤ 2 * P := (card_le_univ _).trans (by simp; omega)
          refine (bad_one dom ka kb hm (T p) A _).trans ?_
          have hc : (0 : ℝ) < (2 * P).choose A.card := by exact_mod_cast Nat.choose_pos hA2
          gcongr
          rw [le_div_iff₀ hc, mul_comm]
          exact term_le hP hmP hF0 hA1 hA2 (box_card dom ka kb hF A) (hT p)
      _ = m.factorial * ∑ t ∈ (range (2 * P + 1)).filter fun t => 1 ≤ t, (39 / 100 : ℝ) ^ t / (8 * P ^ 3) := by
          rw [← mul_sum]; congr 1
          rw [sum_filter, sum_filter]
          have := sum_powerset_apply_card (fun t => if 1 ≤ t then (39 / 100 : ℝ) ^ t / (8 * P ^ 3) / (2 * P).choose t else 0)
            (x := (univ : Finset (Fin P ⊕ Fin P)))
          rw [this]
          have hu : (univ : Finset (Fin P ⊕ Fin P)).card = 2 * P := by simp; omega
          rw [hu]
          refine sum_congr rfl fun t ht => ?_
          have hc : (0 : ℝ) < (2 * P).choose t := by exact_mod_cast Nat.choose_pos (by have := mem_range.mp ht; omega)
          split_ifs
          · rw [nsmul_eq_mul]; field_simp
          · simp
      _ ≤ _ := by
          gcongr
          rw [← sum_div]
          gcongr
          have h1 : ∑ t ∈ (range (2 * P + 1)).filter (fun t => 1 ≤ t), (39 / 100 : ℝ) ^ t = ∑ t ∈ range (2 * P), (39 / 100 : ℝ) ^ (t + 1) := by
            rw [sum_filter, sum_range_succ']; simp
          rw [h1]
          simp_rw [pow_succ]
          rw [← sum_mul]
          have h2 := (summable_geometric_of_lt_one (r := (39 / 100 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum (range (2 * P))
            (fun i _ => by positivity)
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h2
          calc _ ≤ (1 - 39 / 100 : ℝ)⁻¹ * (39 / 100) := by gcongr
            _ ≤ _ := by norm_num
  have h1 : ((univ.filter fun π : Equiv.Perm (Fin m) => ¬ ∀ p, ∀ A : Finset (Fin P ⊕ Fin P),
      ((box dom ka kb A).filter fun k => π k ∈ T p).card ≤ 5 * F * A.card).card : ℝ) ≤ 2 * P * (m.factorial * (16 / 25 / (8 * P ^ 3))) := by
    calc _ ≤ ((∑ p : Fin P ⊕ Fin P, ((univ.powerset.filter fun A : Finset (Fin P ⊕ Fin P) => 1 ≤ A.card).biUnion fun A => Bad p A).card : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p : Fin P ⊕ Fin P, (m.factorial : ℝ) * (16 / 25 / (8 * P ^ 3)) := by push_cast; exact sum_le_sum fun p _ => hone p
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have hmP' : (m : ℝ) ≤ P ^ 2 := by exact_mod_cast hPm
  calc _ ≤ 5 * (P : ℝ) ^ 2 * (2 * P * (m.factorial * (16 / 25 / (8 * P ^ 3)))) := by gcongr
    _ = 4 / 5 * m.factorial := by field_simp; ring
    _ ≤ _ := by linarith
end
end SuperGap.Res
