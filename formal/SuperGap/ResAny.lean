import SuperGap.ResFinal
/-!
# Any fixed list of reshufflings, with a format chosen for it

`K` are keys, `ρ` is a permutation that renames the features before the keys are read. For every fixed `π` and all but a fraction `1/(5m)` of
the `ρ`, the step `π` is good for the keys `K b (ρ j)`. So fewer than `5 m` permutations have a common format.
-/
set_option linter.deprecated false
open Finset
namespace SuperGap.Res
open SuperGap.Depth SuperGap.Edge SuperGap.And2
set_option linter.unusedSectionVars false

variable {m P : ℕ}

/-- Permutations with prescribed values on `W`. -/
lemma count_fix (W : Finset (Fin m)) (f : Fin m → Fin m) :
    (univ.filter fun ρ : Equiv.Perm (Fin m) => ∀ w ∈ W, ρ w = f w).card ≤ (m - W.card).factorial := by
  classical
  by_cases h : ∃ ρ₀ : Equiv.Perm (Fin m), ∀ w ∈ W, ρ₀ w = f w
  · obtain ⟨ρ₀, h₀⟩ := h
    have him : ∀ ρ : {ρ : Equiv.Perm (Fin m) // ∀ w ∈ W, ρ w = f w}, ∀ j, j ∉ W ↔ ρ.1 j ∉ W.image ρ₀ := by
      intro ρ j
      refine not_congr ⟨fun hj => mem_image.mpr ⟨j, hj, by rw [h₀ j hj, ρ.2 j hj]⟩, fun hj => ?_⟩
      obtain ⟨w, hw, e⟩ := mem_image.mp hj
      rw [h₀ w hw, ← ρ.2 w hw] at e
      exact ρ.1.injective e ▸ hw
    let G : {ρ : Equiv.Perm (Fin m) // ∀ w ∈ W, ρ w = f w} → ({x // x ∉ W} ≃ {x // x ∉ W.image ρ₀}) := fun ρ => ρ.1.subtypeEquiv (him ρ)
    have hG : Function.Injective G := by
      intro ρ σ h
      apply Subtype.ext; apply Equiv.ext; intro j
      by_cases hj : j ∈ W
      · rw [ρ.2 j hj, σ.2 j hj]
      · exact congrArg Subtype.val (Equiv.congr_fun h ⟨j, hj⟩)
    have h1 := Fintype.card_le_of_injective G hG
    have c : Fintype.card {x // x ∉ W} = Fintype.card {x // x ∉ W.image ρ₀} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, card_image_of_injective _ ρ₀.injective]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq c), Fintype.card_subtype_compl, Fintype.card_subtype] at h1
    simpa using h1
  · rw [filter_false_of_mem fun ρ _ hρ => h ⟨ρ, hρ⟩]; simp

/-- Permutations that send `S` into `B` and `S'` into `L`. -/
lemma count_two (S S' B L : Finset (Fin m)) (hd : Disjoint S S') :
    (univ.filter fun ρ : Equiv.Perm (Fin m) => (∀ j ∈ S, ρ j ∈ B) ∧ ∀ j ∈ S', ρ j ∈ L).card ≤
      (m - (S.card + S'.card)).factorial * (B.card ^ S.card * L.card ^ S'.card) := by
  classical
  have hc : (Fintype.piFinset fun w : {w // w ∈ S ∪ S'} => if w.1 ∈ S then B else L).card = B.card ^ S.card * L.card ^ S'.card := by
    rw [Fintype.card_piFinset, prod_coe_sort (S ∪ S') (fun w => (if w ∈ S then B else L).card), prod_union hd]
    congr 1
    · rw [prod_congr rfl fun w hw => by rw [if_pos hw], prod_const]
    · rw [prod_congr rfl fun w hw => by rw [if_neg (disjoint_right.mp hd hw)], prod_const]
  rw [← hc]
  refine card_le_mul_card_image_of_maps_to (f := fun ρ : Equiv.Perm (Fin m) => fun w : {w // w ∈ S ∪ S'} => ρ w.1) ?_ _ ?_
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := (mem_filter.mp hρ).2
    refine Fintype.mem_piFinset.mpr fun w => ?_
    by_cases hw : w.1 ∈ S
    · rw [if_pos hw]; exact h1 _ hw
    · rw [if_neg hw]; exact h2 _ ((mem_union.mp w.2).resolve_left hw)
  · intro f _
    rw [← card_union_of_disjoint hd]
    refine (card_le_card fun ρ hρ => ?_).trans (count_fix (S ∪ S') fun j => if h : j ∈ S ∪ S' then f ⟨j, h⟩ else j)
    have h := (mem_filter.mp hρ).2
    refine mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩
    rw [← h]; simp only [hw, dite_true]

/-- A third of the points that `π` moves are moved out of their own set. -/
lemma exists_indep (π : Equiv.Perm (Fin m)) (N : Finset (Fin m)) (hN : ∀ j ∈ N, π j ≠ j) :
    ∃ S ⊆ N, Disjoint S (S.image π) ∧ N.card ≤ 3 * S.card := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image (N.powerset.filter fun S => Disjoint S (S.image π)) card ⟨∅, by simp⟩
  obtain ⟨hSN, hd⟩ := mem_filter.mp hS
  rw [mem_powerset] at hSN
  refine ⟨S, hSN, hd, ?_⟩
  have hsub : N ⊆ S ∪ (S.image π ∪ S.image π.symm) := by
    intro j hj
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    have := hmax (insert j S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj hSN), ?_⟩)
    · rw [card_insert_of_notMem h1] at this; omega
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_insert.mp hx with e | e
        · exact hN _ hj e
        · exact h3 (mem_image.mpr ⟨_, e, by simp⟩)
      · rcases mem_insert.mp hx with e | e
        · exact h2 (e ▸ mem_image_of_mem _ hy)
        · exact disjoint_left.mp hd e (mem_image_of_mem _ hy)
  calc N.card ≤ _ := card_le_card hsub
    _ ≤ S.card + (S.card + S.card) := (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)) _)
    _ = _ := by ring

lemma exp_fourteen : Real.exp 1 * (4 * Real.exp 1 / 14) ^ 14 ≤ 13 / 100 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  calc Real.exp 1 * (4 * Real.exp 1 / 14) ^ 14 ≤ 2.7182818286 * (4 * 2.7182818286 / 14) ^ 14 := by gcongr
    _ ≤ _ := by norm_num

/-- The number behind the union bound. -/
lemma term_any (hP : 0 < P) (hmP : P ^ 2 ≤ 2 * m) {t b : ℕ} (ht : 1 ≤ t) (ht2 : t ≤ 2 * P) (hb : 4 * b ≤ t ^ 2) (hm4 : 4 * (14 * t) ≤ m) :
    ((2 * P).choose t : ℝ) * ((m.choose (14 * t) : ℝ) * ((m - (14 * t + 14 * t)).factorial * ((b : ℝ) ^ (14 * t) * (P : ℝ) ^ (14 * t)))) ≤
      m.factorial * ((39 / 100) ^ t / (8 * P ^ 3)) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hm' : (P : ℝ) ^ 2 ≤ 2 * m := by exact_mod_cast hmP
  have hm0 : (0 : ℝ) < m := by nlinarith [sq_pos_of_pos hP']
  have hb' : 4 * (b : ℝ) ≤ t ^ 2 := by exact_mod_cast hb
  have ht2' : (t : ℝ) ≤ 2 * P := by exact_mod_cast ht2
  set z : ℝ := t / (2 * P) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; exact ht2'
  have he := Real.exp_pos 1
  set s := 14 * t with hs
  have hs0 : 0 < s := by positivity
  have hs' : (s : ℝ) = 14 * t := by rw [hs]; push_cast; ring
  have hfac : ((m - (s + s)).factorial : ℝ) * ((m : ℝ) / 2) ^ (s + s) ≤ m.factorial := by
    have h1 : (m - (s + s)).factorial * m.descFactorial (s + s) = m.factorial := Nat.factorial_mul_descFactorial (by omega)
    have h2 := Nat.pow_sub_le_descFactorial m (s + s)
    have h3 : (m : ℝ) / 2 ≤ ((m + 1 - (s + s) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : m ≤ (m + 1 - (s + s)) * 2)
    rw [← h1]; push_cast
    have h2' : (((m + 1 - (s + s) : ℕ) : ℝ)) ^ (s + s) ≤ m.descFactorial (s + s) := by exact_mod_cast h2
    gcongr
    exact (pow_le_pow_left₀ (by positivity) h3 _).trans h2'
  have h1 : (m.choose s : ℝ) * ((b : ℝ) ^ s * (P : ℝ) ^ s) ≤ (4 * Real.exp 1 * z / 14) ^ s * ((m : ℝ) / 2) ^ (s + s) := by
    calc _ ≤ (m : ℝ) ^ s / s.factorial * ((b : ℝ) ^ s * (P : ℝ) ^ s) := by gcongr; exact Nat.choose_le_pow_div s m
      _ = (4 * b * P / m) ^ s / s.factorial * ((m : ℝ) / 2) ^ (s + s) := by
          rw [pow_add, div_pow, div_pow, mul_pow, mul_pow]
          have : (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := by rw [← mul_pow]; norm_num
          rw [this]; field_simp
      _ ≤ (4 * b * P / m * Real.exp 1 / s) ^ s * ((m : ℝ) / 2) ^ (s + s) := by gcongr; exact pow_div_fact _ (by positivity) _ hs0
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
          have a1 : 4 * (b : ℝ) * P / m ≤ t ^ 2 * (2 / P) := by
            have : (P : ℝ) / m ≤ 2 / P := by rw [div_le_div_iff₀ hm0 hP']; nlinarith
            rw [mul_div_assoc]; gcongr
          calc 4 * (b : ℝ) * P / m * Real.exp 1 / s ≤ t ^ 2 * (2 / P) * Real.exp 1 / s := by gcongr
            _ = _ := by rw [hs', hz]; field_simp; ring
  have h3 : ((2 * P).choose t : ℝ) ≤ (Real.exp 1 / z) ^ t := by
    calc ((2 * P).choose t : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t (2 * P)
      _ ≤ (((2 * P : ℕ) : ℝ) * Real.exp 1 / t) ^ t := pow_div_fact _ (by positivity) _ (by omega)
      _ = _ := by congr 1; rw [hz]; push_cast; field_simp
  have h4 : (Real.exp 1 / z) ^ t * (4 * Real.exp 1 * z / 14) ^ s = (Real.exp 1 * (4 * Real.exp 1 / 14) ^ 14) ^ t * (z ^ 13) ^ t := by
    rw [hs, pow_mul, ← mul_pow, ← mul_pow]; congr 1; field_simp
  have h5 : (z ^ 13) ^ t ≤ z ^ 3 := by rw [← pow_mul]; exact pow_le_pow_of_le_one hz0.le hz1 (by omega)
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
  calc _ = ((2 * P).choose t : ℝ) * (((m.choose s : ℝ) * ((b : ℝ) ^ s * (P : ℝ) ^ s)) * (m - (s + s)).factorial) := by ring
    _ ≤ (Real.exp 1 / z) ^ t * (((4 * Real.exp 1 * z / 14) ^ s * ((m : ℝ) / 2) ^ (s + s)) * (m - (s + s)).factorial) := by gcongr
    _ = ((Real.exp 1 / z) ^ t * (4 * Real.exp 1 * z / 14) ^ s) * ((m - (s + s)).factorial * ((m : ℝ) / 2) ^ (s + s)) := by ring
    _ ≤ ((39 / 100) ^ t / (8 * P ^ 3)) * m.factorial := by
        refine mul_le_mul ?_ hfac (by positivity) (by positivity)
        rw [h4]
        calc _ ≤ (13 / 100) ^ t * z ^ 3 := by gcongr; exact exp_fourteen
          _ = (13 / 100) ^ t * (t : ℝ) ^ 3 / (8 * P ^ 3) := by rw [hz]; field_simp; ring
          _ ≤ (13 / 100) ^ t * 3 ^ t / (8 * P ^ 3) := by gcongr
          _ = _ := by rw [← mul_pow]; norm_num
    _ = _ := by ring

/-- Union bound over the keys `p` and the sets `A` of keys. -/
lemma union_keys (hP : 0 < P) (hPm : m ≤ P ^ 2) (Bad : Bool × Fin P → Finset (Bool × Fin P) → Finset (Equiv.Perm (Fin m)))
    (h : ∀ p A, 1 ≤ A.card → ((2 * P).choose A.card : ℝ) * ((Bad p A).card : ℝ) ≤ m.factorial * ((39 / 100) ^ A.card / (8 * P ^ 3))) :
    5 * (m : ℝ) * ((univ.biUnion fun p => (univ.powerset.filter fun A => 1 ≤ A.card).biUnion fun A => Bad p A).card : ℝ) ≤ m.factorial := by
  classical
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hu : (univ : Finset (Bool × Fin P)).card = 2 * P := by simp
  have hone : ∀ p, (((univ.powerset.filter fun A : Finset (Bool × Fin P) => 1 ≤ A.card).biUnion fun A => Bad p A).card : ℝ) ≤
      m.factorial * (16 / 25 / (8 * P ^ 3)) := by
    intro p
    calc _ ≤ ((∑ A ∈ univ.powerset.filter fun A : Finset (Bool × Fin P) => 1 ≤ A.card, (Bad p A).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ A ∈ univ.powerset.filter fun A : Finset (Bool × Fin P) => 1 ≤ A.card,
            (m.factorial : ℝ) * ((39 / 100) ^ A.card / (8 * P ^ 3) / (2 * P).choose A.card) := by
          push_cast
          refine sum_le_sum fun A hA => ?_
          have hA2 : A.card ≤ 2 * P := (card_le_univ _).trans (by rw [← card_univ, hu])
          have hc : (0 : ℝ) < (2 * P).choose A.card := by exact_mod_cast Nat.choose_pos hA2
          rw [← mul_div_assoc, le_div_iff₀ hc, mul_comm]
          exact h p A (mem_filter.mp hA).2
      _ = m.factorial * ∑ t ∈ (range (2 * P + 1)).filter fun t => 1 ≤ t, (39 / 100 : ℝ) ^ t / (8 * P ^ 3) := by
          rw [← mul_sum]; congr 1
          rw [sum_filter, sum_filter]
          have := sum_powerset_apply_card (fun t => if 1 ≤ t then (39 / 100 : ℝ) ^ t / (8 * P ^ 3) / (2 * P).choose t else 0)
            (x := (univ : Finset (Bool × Fin P)))
          rw [this, hu]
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
  have h1 : ((univ.biUnion fun p => (univ.powerset.filter fun A => 1 ≤ A.card).biUnion fun A => Bad p A).card : ℝ) ≤
      2 * P * (m.factorial * (16 / 25 / (8 * P ^ 3))) := by
    calc _ ≤ ((∑ p : Bool × Fin P, ((univ.powerset.filter fun A : Finset (Bool × Fin P) => 1 ≤ A.card).biUnion fun A => Bad p A).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _p : Bool × Fin P, (m.factorial : ℝ) * (16 / 25 / (8 * P ^ 3)) := by push_cast; exact sum_le_sum fun p _ => hone p
      _ = _ := by rw [sum_const, nsmul_eq_mul, hu]; push_cast; ring
  have hmP' : (m : ℝ) ≤ P ^ 2 := by exact_mod_cast hPm
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  calc _ ≤ 5 * (P : ℝ) ^ 2 * (2 * P * (m.factorial * (16 / 25 / (8 * P ^ 3)))) := by gcongr
    _ = 4 / 5 * m.factorial := by field_simp; ring
    _ ≤ _ := by linarith

/-- The keys after renaming by `ρ`. -/
def ren (K : Bool → Fin m → Fin P) (ρ : Equiv.Perm (Fin m)) (b : Bool) (j : Fin m) : Fin P := K b (ρ j)

open Classical in
/-- **Every permutation is good for almost every renaming of the features.** -/
theorem good_ren {K : Bool → Fin m → Fin P} (hK : ∀ j k, (∀ b, K b j = K b k) → j = k) (hP : 0 < P) (h1 : P ^ 2 ≤ 2 * m) (h2 : m ≤ P ^ 2)
    (π : Equiv.Perm (Fin m)) :
    5 * (m : ℝ) * ((univ.filter fun ρ : Equiv.Perm (Fin m) => ¬ Good (ren K ρ) 43 (rel π (idL m))).card : ℝ) ≤ m.factorial := by
  set Bx : Finset (Bool × Fin P) → Finset (Fin m) := fun A => univ.filter fun x => ∀ b, (b, K b x) ∈ A with hBx
  set Ln : Bool × Fin P → Finset (Fin m) := fun p => univ.filter fun x => K p.1 x = p.2 with hLn
  have hLnP : ∀ p, (Ln p).card ≤ P := by
    intro p
    calc (Ln p).card ≤ (univ : Finset (Fin P)).card := by
          refine card_le_card_of_injOn (fun j => K (!p.1) j) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
          intro j hj k hk h
          have hj' := (mem_filter.mp (mem_coe.mp hj)).2
          have hk' := (mem_filter.mp (mem_coe.mp hk)).2
          refine hK _ _ fun b => ?_
          by_cases hb : b = p.1
          · rw [hb, hj', hk']
          · rw [show b = !p.1 by revert hb; cases b <;> cases p.1 <;> simp]; exact h
      _ = P := by simp
  have hBxA : ∀ A, 4 * (Bx A).card ≤ A.card ^ 2 := by
    intro A
    have := box_card (F := 1) (univ : Finset (Fin m)) (K false) (K true) (fun a b => card_le_one.mpr fun j hj k hk => by
      have hj' := (mem_filter.mp hj).2; have hk' := (mem_filter.mp hk).2
      exact hK _ _ fun b => by cases b; exacts [hj'.1.trans hk'.1.symm, hj'.2.trans hk'.2.symm]) (A.map (Equiv.boolProdEquivSum (Fin P)).toEmbedding)
    rw [card_map, one_mul] at this
    refine le_trans (Nat.mul_le_mul_left 4 (card_le_card fun x hx => ?_)) this
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, mem_map.mpr ⟨_, hx' false, rfl⟩, mem_map.mpr ⟨_, hx' true, rfl⟩⟩
  set X : Equiv.Perm (Fin m) → Bool × Fin P → Finset (Bool × Fin P) → Finset (Fin m) := fun ρ p A =>
    univ.filter fun j => ρ j ∈ Bx A ∧ ρ (π j) ∈ Ln p with hX
  set Bad : Bool × Fin P → Finset (Bool × Fin P) → Finset (Equiv.Perm (Fin m)) := fun p A => univ.filter fun ρ => 43 * A.card < (X ρ p A).card with hBad
  have hsub : (univ.filter fun ρ : Equiv.Perm (Fin m) => ¬ Good (ren K ρ) 43 (rel π (idL m))) ⊆
      univ.biUnion fun p => (univ.powerset.filter fun A => 1 ≤ A.card).biUnion fun A => Bad p A := by
    intro ρ hρ
    have h := (mem_filter.mp hρ).2
    unfold Good at h
    push Not at h
    obtain ⟨p, A, hA⟩ := h
    have hle : ((rel π (idL m)).dom.filter fun k => ren K ρ p.1 k = p.2 ∧ ∀ b, (b, ren K ρ b ((rel π (idL m)).S k 0)) ∈ A).card ≤ (X ρ p A).card := by
      refine card_le_card_of_injOn (fun k => π.symm k) ?_ (fun a _ b _ h => π.symm.injective h)
      intro k hk
      obtain ⟨-, a, b⟩ := mem_filter.mp (mem_coe.mp hk)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, b⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
      simpa [ren] using a
    refine mem_biUnion.mpr ⟨p, mem_univ _, mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨by simp, ?_⟩, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩⟩
    by_contra hc
    have e : A = ∅ := by rw [← card_eq_zero]; omega
    subst e
    have : X ρ p ∅ = ∅ := by simp [hX, hBx]
    rw [this] at hle; simp at hA hle
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)) (union_keys hP h2 Bad fun p A hA => ?_)
  have hA2 : A.card ≤ 2 * P := (card_le_univ _).trans (by simp)
  by_cases hbig : P ≤ 43 * A.card
  · have : Bad p A = ∅ := by
      refine filter_eq_empty_iff.mpr fun ρ _ hρ => ?_
      have : (X ρ p A).card ≤ (Ln p).card := card_le_card_of_injOn (fun j => ρ (π j)) (fun j hj => (mem_filter.mp (mem_coe.mp hj)).2.2)
        (fun a _ b _ h => π.injective (ρ.injective h))
      have := hLnP p; omega
    rw [this]; simp; positivity
  · push Not at hbig
    have hm4 : 4 * (14 * A.card) ≤ m := by nlinarith
    refine le_trans ?_ (term_any (m := m) hP h1 hA hA2 (hBxA A) hm4)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hcov : Bad p A ⊆ ((powersetCard (14 * A.card) univ).filter fun S : Finset (Fin m) => Disjoint S (S.image π)).biUnion fun S =>
        univ.filter fun ρ : Equiv.Perm (Fin m) => (∀ j ∈ S, ρ j ∈ Bx A) ∧ ∀ j ∈ S.image π, ρ j ∈ Ln p := by
      intro ρ hρ
      have hρ' := (mem_filter.mp hρ).2
      have hfix : ((X ρ p A).filter fun j => π j = j).card ≤ A.card := by
        refine card_le_card_of_injOn (fun j => (!p.1, K (!p.1) (ρ j))) ?_ ?_
        · intro j hj
          exact mem_coe.mpr ((mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hj)).1).2.1).2 _)
        · intro j hj k hk h
          obtain ⟨hj1, hj2⟩ := mem_filter.mp (mem_coe.mp hj)
          obtain ⟨hk1, hk2⟩ := mem_filter.mp (mem_coe.mp hk)
          have hj3 := (mem_filter.mp (mem_filter.mp hj1).2.2).2
          have hk3 := (mem_filter.mp (mem_filter.mp hk1).2.2).2
          rw [hj2] at hj3; rw [hk2] at hk3
          refine ρ.injective (hK _ _ fun b => ?_)
          by_cases hb : b = p.1
          · rw [hb, hj3, hk3]
          · rw [show b = !p.1 by revert hb; cases b <;> cases p.1 <;> simp]; exact (Prod.ext_iff.mp h).2
      have hsplit := card_filter_add_card_filter_not (s := X ρ p A) (fun j => π j = j)
      obtain ⟨S, hS, hd, hc⟩ := exists_indep π ((X ρ p A).filter fun j => ¬ π j = j) fun j hj => (mem_filter.mp hj).2
      obtain ⟨S', hS', hc'⟩ := exists_subset_card_eq (show 14 * A.card ≤ S.card by omega)
      refine mem_biUnion.mpr ⟨S', mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc'⟩,
        disjoint_of_subset_left hS' (disjoint_of_subset_right (image_subset_image hS') hd)⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · intro j hj; exact (mem_filter.mp (mem_filter.mp (hS (hS' hj))).1).2.1
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp (mem_filter.mp (hS (hS' hi))).1).2.2
    calc ((Bad p A).card : ℝ) ≤ ((∑ S ∈ (powersetCard (14 * A.card) univ).filter fun S : Finset (Fin m) => Disjoint S (S.image π),
          (univ.filter fun ρ : Equiv.Perm (Fin m) => (∀ j ∈ S, ρ j ∈ Bx A) ∧ ∀ j ∈ S.image π, ρ j ∈ Ln p).card : ℕ) : ℝ) := by
            exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      _ ≤ ((∑ _S ∈ (powersetCard (14 * A.card) univ).filter fun S : Finset (Fin m) => Disjoint S (S.image π),
          (m - (14 * A.card + 14 * A.card)).factorial * ((Bx A).card ^ (14 * A.card) * P ^ (14 * A.card)) : ℕ) : ℝ) := by
            refine Nat.cast_le.mpr (sum_le_sum fun S hS => ?_)
            obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
            have hc := (mem_powersetCard.mp hS1).2
            have := count_two S (S.image π) (Bx A) (Ln p) hS2
            rw [card_image_of_injective _ π.injective, hc] at this
            exact this.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hLnP p) _)))
      _ ≤ ((m.choose (14 * A.card) * ((m - (14 * A.card + 14 * A.card)).factorial * ((Bx A).card ^ (14 * A.card) * P ^ (14 * A.card))) : ℕ) : ℝ) := by
            rw [sum_const, smul_eq_mul]
            refine Nat.cast_le.mpr (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_))
            rw [card_powersetCard]; simp
      _ = _ := by push_cast; ring

/-- **Any fixed list of fewer than `5 m` permutations has a format of width `O(√m)` in which each of them costs one layer of ReLU units.**
The permutations are arbitrary; the format depends on them. -/
theorem any_list (v T m : ℕ) (hv : 1 ≤ v) (hm : 0 < m) (hT : T < 5 * m) (π : Fin T → Equiv.Perm (Fin m)) :
    ∃ (P n : ℕ) (f : Format m v P n) (N : Net T n), P ^ 2 ≤ 2 * m ∧ n = 516 * (v * 2 ^ v) * P ∧ f.Ok ∧
      (∀ i, |N i| ≤ (v + 6) * (2 * m)) ∧ f.Moves v (List.ofFn π) N := by
  classical
  obtain ⟨P, hP, h1, h2, K, hK⟩ := exists_keys m hm
  have hex : ∃ ρ : Equiv.Perm (Fin m), ∀ t, Good (ren K ρ) 43 (rel (π t) (idL m)) := by
    by_contra hno
    push Not at hno
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have a : (m.factorial : ℝ) ≤ ∑ t, ((univ.filter fun ρ : Equiv.Perm (Fin m) => ¬ Good (ren K ρ) 43 (rel (π t) (idL m))).card : ℝ) := by
      have : (univ : Finset (Equiv.Perm (Fin m))) ⊆ univ.biUnion fun t => univ.filter fun ρ => ¬ Good (ren K ρ) 43 (rel (π t) (idL m)) := by
        intro ρ _
        obtain ⟨t, ht⟩ := hno ρ
        exact mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
      have := (card_le_card this).trans card_biUnion_le
      rw [card_univ, Fintype.card_perm, Fintype.card_fin] at this
      exact_mod_cast this
    have b : 5 * (m : ℝ) * ∑ t, ((univ.filter fun ρ : Equiv.Perm (Fin m) => ¬ Good (ren K ρ) 43 (rel (π t) (idL m))).card : ℝ) ≤ T * m.factorial := by
      rw [mul_sum]
      refine (sum_le_sum fun t _ => good_ren hK hP h1 h2 (π t)).trans (by simp)
    have c : (T : ℝ) < 5 * m := by exact_mod_cast hT
    nlinarith [mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 5 * m), mul_lt_mul_of_pos_right c hf]
  obtain ⟨ρ, hρ⟩ := hex
  have hK' : ∀ j k, (∀ b, ren K ρ b j = ren K ρ b k) → j = k := fun j k h => ρ.injective (hK _ _ h)
  have hc : Fintype.card (H v P 43) = 516 * (v * 2 ^ v) * P := by rw [card_H]; ring
  let e : H v P 43 ≃ Fin (516 * (v * 2 ^ v) * P) := Fintype.equivFinOfCardEq hc
  let sl : Fin v ≃ (Fin (0 + 1) → Fin v) := show Fin v ≃ (Fin 1 → Fin v) from (Equiv.funUnique (Fin 1) (Fin v)).symm
  let f : Format m v P (516 * (v * 2 ^ v) * P) := ⟨ren K ρ, fun g i => enc (ren K ρ) g (e.symm i), fun x i => rd x (e.symm i)⟩
  obtain ⟨N, hN, h⟩ := good_stack (κ := 43) (by omega) le_rfl hK' sl e _ ((List.ofFn π).map fun π => rel π (idL m)) rfl (by
    intro M hM
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hM
    obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hσ
    exact hρ t)
  obtain ⟨N', hN', h'⟩ := moves_cast (f := f) (l := List.ofFn π) (W := (v + 6) * (2 * m)) (show _ = T by simp) ⟨N, fun i => (hN i).trans (by
    have : ((P : ℤ) ^ 2) ^ (0 + 1) ≤ 2 * m := by rw [zero_add, pow_one]; exact_mod_cast h1
    exact mul_le_mul_of_nonneg_left this (by positivity)), moves_of_runs h⟩
  refine ⟨P, _, f, N', h1, rfl, ⟨fun g j => st_read hK' g j, ?_, fun x i => rd_abs _ _, ?_⟩, hN', h'⟩
  · intro g x
    change ∑ i, rd x (e.symm i) * enc (ren K ρ) g (e.symm i) = _
    rw [← rd_enc (κ := 43) (by omega) (ren K ρ) g x, ← Equiv.sum_comp e]; simp
  · intro g i
    change enc (ren K ρ) g (e.symm i) = 0 ∨ enc (ren K ρ) g (e.symm i) = 1
    unfold enc; split_ifs
    · exact st_cases ..
    · exact .inl rfl

/-! ## AND gates with arbitrary names -/

/-- A layer with fan-out at most `F` at the first input is covered by `F` permutations that send first inputs to outputs. -/
lemma exists_perms {r F : ℕ} (L : Layer (Fin m) (r + 1)) (hF : Fan F L) :
    ∃ σ : Fin F → Equiv.Perm (Fin m), ∀ k ∈ L.dom, ∃ c, σ c (L.S k 0) = k := by
  classical
  obtain ⟨G, h1, h2, -⟩ := exists_G L hF
  have hex : ∀ c, ∃ σ : Equiv.Perm (Fin m), ∀ j k, (G c j).map Prod.fst = some k → σ j = k := by
    intro c
    let g : {j // ∃ k, (G c j).map Prod.fst = some k} → Fin m := fun j => j.2.choose
    have hg : ∀ j, (G c j.1).map Prod.fst = some (g j) := fun j => j.2.choose_spec
    have hs : ∀ j k, (G c j).map Prod.fst = some k → L.S k 0 = j := by
      intro j k h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (h1 _ _ _ ha).2.1
    have hi : Function.Injective g := by
      intro a b h
      apply Subtype.ext
      rw [← hs _ _ (hg a), ← hs _ _ (hg b), h]
    refine ⟨(Equiv.ofInjective g hi).extendSubtype, fun j k h => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem _ j ⟨k, h⟩]
    exact (Option.some.inj (h.symm.trans (hg ⟨j, k, h⟩))).symm
  choose σ hσ using hex
  refine ⟨σ, fun k hk => ?_⟩
  obtain ⟨c, hc⟩ := h2 k hk
  exact ⟨c, hσ c _ _ (by rw [hc]; rfl)⟩

lemma good_of_perms {r F κ : ℕ} {K : Bool → Fin m → Fin P} (L : Layer (Fin m) (r + 1)) (σ : Fin F → Equiv.Perm (Fin m))
    (h : ∀ k ∈ L.dom, ∃ c, σ c (L.S k 0) = k) (hg : ∀ c, Good K κ (rel (σ c) (idL m))) : Good K (κ * F) L := by
  classical
  intro p A
  have hsub : (L.dom.filter fun k => K p.1 k = p.2 ∧ ∀ b, (b, K b (L.S k 0)) ∈ A) ⊆
      univ.biUnion fun c => (rel (σ c) (idL m)).dom.filter fun k => K p.1 k = p.2 ∧ ∀ b, (b, K b ((rel (σ c) (idL m)).S k 0)) ∈ A := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hk
    obtain ⟨c, hc⟩ := h k h1
    have e : (rel (σ c) (idL m)).S k 0 = L.S k 0 := by
      change (σ c).symm k = _
      rw [Equiv.symm_apply_eq]; exact hc.symm
    refine mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨by simp [rel, idL], h2, fun b => ?_⟩⟩
    rw [e]; exact h3 b
  calc _ ≤ ∑ c : Fin F, _ := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _c : Fin F, κ * A.card := sum_le_sum fun c _ => hg c p A
    _ = _ := by simp; ring

/-- **Any fixed list of `T` layers of AND gates with `F T < 5 m` has a format of width `O(√m)` in which each of them costs one layer of
ReLU units.** `F` bounds the number of gates of a layer that share their first input. -/
theorem any_list_and (r F v T m : ℕ) (hF : 1 ≤ F) (hv : 1 ≤ v) (hm : 0 < m) (hT : F * T < 5 * m) (L : Fin T → Layer (Fin m) (r + 1))
    (hL : ∀ t, Fan F (L t)) :
    ∃ (P n : ℕ) (f : Format m (v ^ (r + 1)) P n) (N : Net T n), P ^ 2 ≤ 2 * m ∧ n = 516 * (v ^ (r + 1) * 2 ^ v ^ (r + 1)) * F * P ∧ f.Ok ∧
      (∀ i, |N i| ≤ (v ^ (r + 1) + 6) * (2 * m) ^ (r + 1)) ∧ f.Runs v (List.ofFn L) N := by
  classical
  obtain ⟨P, hP, h1, h2, K, hK⟩ := exists_keys m hm
  choose σ hσ using fun t => exists_perms (L t) (hL t)
  have hex : ∃ ρ : Equiv.Perm (Fin m), ∀ x : Fin T × Fin F, Good (ren K ρ) 43 (rel (σ x.1 x.2) (idL m)) := by
    by_contra hno
    push Not at hno
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have a : (m.factorial : ℝ) ≤ ∑ x : Fin T × Fin F, ((univ.filter fun ρ : Equiv.Perm (Fin m) => ¬ Good (ren K ρ) 43 (rel (σ x.1 x.2) (idL m))).card : ℝ) := by
      have : (univ : Finset (Equiv.Perm (Fin m))) ⊆ univ.biUnion fun x : Fin T × Fin F => univ.filter fun ρ => ¬ Good (ren K ρ) 43 (rel (σ x.1 x.2) (idL m)) := by
        intro ρ _
        obtain ⟨x, hx⟩ := hno ρ
        exact mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
      have := (card_le_card this).trans card_biUnion_le
      rw [card_univ, Fintype.card_perm, Fintype.card_fin] at this
      exact_mod_cast this
    have b : 5 * (m : ℝ) * ∑ x : Fin T × Fin F, ((univ.filter fun ρ : Equiv.Perm (Fin m) => ¬ Good (ren K ρ) 43 (rel (σ x.1 x.2) (idL m))).card : ℝ) ≤
        (F * T : ℕ) * m.factorial := by
      rw [mul_sum]
      refine (sum_le_sum fun x _ => good_ren hK hP h1 h2 (σ x.1 x.2)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_comm F T]
    have c : ((F * T : ℕ) : ℝ) < 5 * m := by exact_mod_cast hT
    nlinarith [mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 5 * m), mul_lt_mul_of_pos_right c hf]
  obtain ⟨ρ, hρ⟩ := hex
  have hK' : ∀ j k, (∀ b, ren K ρ b j = ren K ρ b k) → j = k := fun j k h => ρ.injective (hK _ _ h)
  have hc : Fintype.card (H (v ^ (r + 1)) P (43 * F)) = 516 * (v ^ (r + 1) * 2 ^ v ^ (r + 1)) * F * P := by rw [card_H]; ring
  let e : H (v ^ (r + 1)) P (43 * F) ≃ Fin (516 * (v ^ (r + 1) * 2 ^ v ^ (r + 1)) * F * P) := Fintype.equivFinOfCardEq hc
  let f : Format m (v ^ (r + 1)) P (516 * (v ^ (r + 1) * 2 ^ v ^ (r + 1)) * F * P) :=
    ⟨ren K ρ, fun g i => enc (ren K ρ) g (e.symm i), fun x i => rd x (e.symm i)⟩
  obtain ⟨N, hN, h⟩ := good_stack (κ := 43 * F) (by omega) (Nat.le_self_pow (by omega) v) hK' finFunctionFinEquiv.symm e _ (List.ofFn L) rfl (by
    intro M hM
    obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hM
    exact good_of_perms (L t) (σ t) (hσ t) fun c => hρ (t, c))
  obtain ⟨N', hN', h'⟩ := runs_cast (f := f) (v := v) (l := List.ofFn L) (W := (v ^ (r + 1) + 6) * (2 * m) ^ (r + 1)) (show _ = T from List.length_ofFn)
    ⟨N, fun i => (hN i).trans (by
      push_cast
      have : ((P : ℤ) ^ 2) ^ (r + 1) ≤ (2 * m) ^ (r + 1) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) _
      exact mul_le_mul_of_nonneg_left this (by positivity)), h⟩
  refine ⟨P, _, f, N', h1, rfl, ⟨fun g j => st_read hK' g j, ?_, fun x i => rd_abs _ _, ?_⟩, hN', h'⟩
  · intro g x
    change ∑ i, rd x (e.symm i) * enc (ren K ρ) g (e.symm i) = _
    rw [← rd_enc (κ := 43 * F) (by omega) (ren K ρ) g x, ← Equiv.sum_comp e]; simp
  · intro g i
    change enc (ren K ρ) g (e.symm i) = 0 ∨ enc (ren K ρ) g (e.symm i) = 1
    unfold enc; split_ifs
    · exact st_cases ..
    · exact .inl rfl
end SuperGap.Res
