import SuperGap.Decode
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

lemma choose_le (n s : ℕ) (hs : 0 < s) : (n.choose s : ℝ) ≤ (Real.exp 1 * n / s) ^ s := by
  have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
  have h2 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp _ (by positivity) _
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  have e : (Real.exp 1 * n / s) ^ s = Real.exp s * n ^ s / s ^ s := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
  rw [e]; refine h1.trans ?_
  rw [div_le_div_iff₀ hf (by positivity)]
  rw [div_le_iff₀ hf] at h2
  calc (n : ℝ) ^ s * s ^ s ≤ n ^ s * (Real.exp s * s.factorial) := by gcongr
    _ = _ := by ring

/-- One term of the union bound for (P2). -/
lemma term_le (m N s : ℕ) (hs : 2 ≤ s) (hsm : s ≤ m) (hN : 2 * m ≤ N) :
    (m.choose s : ℝ) * ((3 * N).choose (s - 1)) * (((s - 1 : ℕ) : ℝ) / (3 * N)) ^ (3 * s)
      ≤ ((s : ℝ) / (4 * m)) ^ s := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsr : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have c1 : ((3 * N).choose (s - 1) : ℝ) ≤ (3 * N).choose s := by
    have := Nat.choose_le_succ_of_lt_half_left (r := s - 1) (n := 3 * N) (by omega)
    rw [show s - 1 + 1 = s by omega] at this
    exact_mod_cast this
  have c2 : (((s - 1 : ℕ) : ℝ) / (3 * N)) ^ (3 * s) ≤ ((s : ℝ) / (3 * N)) ^ (3 * s) := by
    gcongr; exact Nat.sub_le _ _
  have he : Real.exp 1 ^ 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    nlinarith
  calc _ ≤ (Real.exp 1 * m / s) ^ s * (Real.exp 1 * (3 * N : ℕ) / s) ^ s * ((s : ℝ) / (3 * N)) ^ (3 * s) := by
        refine mul_le_mul (mul_le_mul (choose_le m s (by omega)) (c1.trans (choose_le _ s (by omega)))
          (by positivity) (by positivity)) c2 (by positivity) (by positivity)
    _ = (Real.exp 1 ^ 2 / 9 * (m * s / N ^ 2)) ^ s := by
        rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; push_cast; field_simp; ring
    _ ≤ _ := by
        have hq : (m : ℝ) * s / N ^ 2 ≤ s / (4 * m) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h : (2 : ℝ) * m ≤ N := by exact_mod_cast hN
          have : (2 * (m : ℝ)) ^ 2 ≤ N ^ 2 := by gcongr
          nlinarith
        refine pow_le_pow_left₀ (by positivity) ?_ s
        calc Real.exp 1 ^ 2 / 9 * (m * s / N ^ 2) ≤ 1 * (m * s / N ^ 2) := by
              gcongr; rw [div_le_one (by norm_num)]; exact he
          _ ≤ _ := by rw [one_mul]; exact hq

/-- The sum over `s` is at most `1/m²`. -/
lemma series_le (m : ℕ) (hm : 2 ≤ m) : ∑ s ∈ Icc 2 m, ((s : ℝ) / (4 * m)) ^ s ≤ 1 / (m : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set a : ℕ → ℝ := fun s => ((s : ℝ) / (4 * m)) ^ s with ha
  have step : ∀ s, 2 ≤ s → s + 1 ≤ m → a (s + 1) ≤ 7 / 10 * a s := by
    intro s hs hsm
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have h1 : (1 + 1 / (s : ℝ)) ^ s ≤ Real.exp 1 := by
      calc _ ≤ Real.exp (1 / s) ^ s := by gcongr; linarith [Real.add_one_le_exp (1 / (s : ℝ))]
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    have h2 : a (s + 1) = ((s + 1 : ℝ) / (4 * m)) * (1 + 1 / (s : ℝ)) ^ s * a s := by
      simp only [ha]; push_cast
      rw [pow_succ, mul_assoc, ← mul_pow, mul_comm]; congr 2; field_simp
    have h3 : (s + 1 : ℝ) / (4 * m) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (s + 1 : ℝ) ≤ m := by exact_mod_cast hsm
      linarith
    have ha0 : 0 ≤ a s := by simp only [ha]; positivity
    rw [h2]; refine mul_le_mul_of_nonneg_right ?_ ha0
    calc _ ≤ 1 / 4 * Real.exp 1 := mul_le_mul h3 h1 (by positivity) (by norm_num)
      _ ≤ _ := by linarith [Real.exp_one_lt_d9]
  have key : ∀ S, 2 ≤ S → S ≤ m → ∑ s ∈ Icc 2 S, a s + 7 / 3 * a S ≤ 10 / 3 * a 2 := by
    intro S hS
    induction S, hS using Nat.le_induction with
    | base => intro _; simp; linarith
    | succ S hS ih =>
      intro h
      rw [sum_Icc_succ_top (by omega)]
      linarith [ih (by omega), step S hS h]
  have h := key m hm le_rfl
  have hn : 0 ≤ a m := by simp only [ha]; positivity
  have h2 : a 2 = 1 / 4 * (1 / (m : ℝ) ^ 2) := by simp only [ha]; push_cast; field_simp; ring
  have : 0 < 1 / (m : ℝ) ^ 2 := by positivity
  show ∑ s ∈ Icc 2 m, a s ≤ _
  linarith

/-- AM-GM for three numbers. -/
lemma amgm3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : x * y * z ≤ ((x + y + z) / 3) ^ 3 := by
  nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (x - z)), mul_nonneg hz (sq_nonneg (x - y)),
    mul_nonneg hx (sq_nonneg (x - y)), mul_nonneg hx (sq_nonneg (x - z)), mul_nonneg hy (sq_nonneg (y - x)),
    mul_nonneg hy (sq_nonneg (y - z)), mul_nonneg hz (sq_nonneg (z - x)), mul_nonneg hz (sq_nonneg (z - y))]

section Model
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {q G r : ℕ}

/-- Blocks: six blocks used for addressing (three pairs) and `r` further ones, `w = 6 + r`. -/
abbrev Blk (r : ℕ) := (Fin 3 × Bool) ⊕ Fin r
abbrev Code (κ : Type*) (q r : ℕ) := κ → Blk r → Fin q
abbrev Cell (q G : ℕ) := Fin 3 × Fin q × Fin G

/-- The three cells of a feature. -/
def cell (cls : Fin q → Fin G) (x : Blk r → Fin q) (t : Fin 3) : Cell q G :=
  (t, x (.inl (t, false)), cls (x (.inl (t, true))))

def GoodP1 (P : Code κ q r) : Prop := ∀ i j k, k ≠ i → k ≠ j → ∃ b, P k b ≠ P i b ∧ P k b ≠ P j b
def GoodP2 (cls : Fin q → Fin G) (P : Code κ q r) : Prop :=
  ∃ θ : κ → Fin 3, Function.Injective fun k => cell cls (P k) (θ k)

open Classical in
/-- Number of single-feature positions whose three cells all lie in `Y`. -/
lemma one_feature (cls : Fin q → Fin G) (f : ℕ) (hcls : ∀ g, (univ.filter fun p => cls p = g).card = f)
    (Y : Finset (Cell q G)) :
    ((univ.filter fun x : Blk r → Fin q => ∀ t, cell cls x t ∈ Y).card : ℝ)
      ≤ ((Y.card : ℝ) * f / 3) ^ 3 * (q : ℝ) ^ r := by
  let Yt : Fin 3 → Finset (Fin q × Fin G) := fun t => univ.filter fun z => (t, z) ∈ Y
  let Zt : Fin 3 → Finset (Fin q × Fin q) := fun t => univ.filter fun z => (t, z.1, cls z.2) ∈ Y
  have hZ : ∀ t, (Zt t).card = (Yt t).card * f := by
    intro t
    have : (Zt t).card = ∑ z ∈ Yt t, ((Zt t).filter fun y => (y.1, cls y.2) = z).card :=
      card_eq_sum_card_fiberwise fun y hy => by
        simp only [Zt, Yt, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢; exact hy
    rw [this, sum_const_nat (m := f)]
    rintro ⟨a, g⟩ hz
    rw [← hcls g]
    refine card_bij' (fun y _ => y.2) (fun p _ => (a, p)) ?_ ?_ ?_ ?_
    · intro y hy; simp only [mem_filter, Prod.mk.injEq, mem_univ, true_and] at hy ⊢; exact hy.2.2
    · intro p hp
      simp only [Yt, Zt, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp hz ⊢
      refine ⟨by rw [hp]; exact hz, ?_⟩
      simp [hp]
    · intro y hy; simp only [mem_filter, Prod.mk.injEq] at hy; ext <;> simp [← hy.2.1]
    · intro p _; rfl
  have hY : ∑ t, (Yt t).card = Y.card := by
    have : Y.card = ∑ t : Fin 3, (Y.filter fun y => y.1 = t).card :=
      card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _)
    rw [this]
    refine sum_congr rfl fun t _ => ?_
    refine card_bij' (fun z _ => (t, z)) (fun y _ => y.2) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Yt, mem_filter, mem_univ, true_and] at hz ⊢; exact ⟨hz, trivial⟩
    · rintro ⟨t', z⟩ hy; simp only [Yt, mem_filter, mem_univ, true_and] at hy ⊢; rw [← hy.2]; exact hy.1
    · intro z _; rfl
    · rintro ⟨t', z⟩ hy; simp only [mem_filter] at hy; simp [hy.2]
  have hcount : (univ.filter fun x : Blk r → Fin q => ∀ t, cell cls x t ∈ Y).card ≤ (∏ t, (Zt t).card) * q ^ r := by
    have e : (∏ t, (Zt t).card) * q ^ r = ((Fintype.piFinset Zt) ×ˢ (univ : Finset (Fin r → Fin q))).card := by
      rw [card_product, Fintype.card_piFinset, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [e]
    refine card_le_card_of_injOn (fun x => (fun t => (x (.inl (t, false)), x (.inl (t, true))), fun j => x (.inr j))) ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [coe_product, Set.mem_prod, mem_coe, Fintype.mem_piFinset, mem_univ, and_true]
      intro t; simp only [Zt, mem_filter, mem_univ, true_and]; exact hx t
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      funext b
      rcases b with ⟨t, b⟩ | j
      · have := congrFun h.1 t; simp only [Prod.mk.injEq] at this
        cases b; exacts [this.1, this.2]
      · exact congrFun h.2 j
  calc _ ≤ (((∏ t, (Zt t).card) * q ^ r : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = (((Yt 0).card : ℝ) * f) * ((Yt 1).card * f) * ((Yt 2).card * f) * (q : ℝ) ^ r := by
        rw [Fin.prod_univ_three, hZ, hZ, hZ]; push_cast; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (amgm3 (by positivity) (by positivity) (by positivity)).trans (le_of_eq ?_)
        rw [← hY, Fin.sum_univ_three]; push_cast; ring

/-- If (P2) fails, some `s ≥ 2` features have all their cells in a set of `s - 1` cells. -/
lemma hall (cls : Fin q → Fin G) (P : Code κ q r) (hN : 2 * Fintype.card κ ≤ q * G) (h : ¬ GoodP2 cls P) :
    ∃ s ∈ Icc 2 (Fintype.card κ), ∃ A ∈ powersetCard s (univ : Finset κ),
      ∃ Y ∈ powersetCard (s - 1) (univ : Finset (Cell q G)), ∀ k ∈ A, ∀ t, cell cls (P k) t ∈ Y := by
  classical
  let N : κ → Finset (Cell q G) := fun k => univ.image (cell cls (P k))
  have h1 : ¬ ∃ g : κ → Cell q G, Function.Injective g ∧ ∀ k, g k ∈ N k := by
    rintro ⟨g, hg, hm⟩
    have : ∀ k, ∃ t, cell cls (P k) t = g k := fun k => by simpa [N] using hm k
    choose θ hθ using this
    exact h ⟨θ, by simpa only [hθ] using hg⟩
  rw [← all_card_le_biUnion_card_iff_exists_injective] at h1
  push Not at h1
  obtain ⟨A, hA⟩ := h1
  have hne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hA
  obtain ⟨k, hk⟩ := hne
  have hpos : 0 < (A.biUnion N).card := card_pos.mpr ⟨cell cls (P k) 0, mem_biUnion.mpr ⟨k, hk, by simp [N]⟩⟩
  have hAc : A.card ≤ Fintype.card κ := card_le_univ A
  have hcells : Fintype.card (Cell q G) = 3 * (q * G) := by simp
  obtain ⟨Y, hY1, hY2⟩ := exists_superset_card_eq (s := A.biUnion N) (n := A.card - 1) (by omega) (by rw [hcells]; omega)
  refine ⟨A.card, mem_Icc.mpr ⟨by omega, hAc⟩, A, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, Y,
    mem_powersetCard.mpr ⟨subset_univ _, hY2⟩, fun k hk t => hY1 (mem_biUnion.mpr ⟨k, hk, by simp [N]⟩)⟩

open Classical in
/-- Lemma 9, (P2): the fraction of codes without an assignment is at most `1/m²`. -/
theorem p2_fails (cls : Fin q → Fin G) (f : ℕ) (hf : q = G * f) (hq : 0 < q)
    (hcls : ∀ g, (univ.filter fun p => cls p = g).card = f)
    (hm : 2 ≤ Fintype.card κ) (hN : 2 * Fintype.card κ ≤ q * G) :
    ((univ.filter fun P : Code κ q r => ¬ GoodP2 cls P).card : ℝ)
      ≤ 1 / (Fintype.card κ : ℝ) ^ 2 * Fintype.card (Code κ q r) := by
  set m := Fintype.card κ with hmdef
  set n := q * G with hn
  let Ev : Finset κ → Finset (Cell q G) → Finset (Code κ q r) := fun A Y =>
    univ.filter fun P => ∀ k ∈ A, ∀ t, cell cls (P k) t ∈ Y
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hG : 0 < G := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hf0 : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hfr : (0 : ℝ) < f := by exact_mod_cast hf0
  have hqf : (q : ℝ) = G * f := by exact_mod_cast hf
  set tot : ℝ := (q : ℝ) ^ (6 + r) with htot
  have htot0 : 0 < tot := by positivity
  have hcardx : (Fintype.card (Blk r → Fin q) : ℝ) = tot := by simp [htot]
  have hall' : (Fintype.card (Code κ q r) : ℝ) = tot ^ m := by
    rw [Fintype.card_fun]; push_cast [hcardx]; rfl
  have ev : ∀ s, ∀ A ∈ powersetCard s (univ : Finset κ), ∀ Y ∈ powersetCard (s - 1) (univ : Finset (Cell q G)),
      ((Ev A Y).card : ℝ) ≤ (((s - 1 : ℕ) : ℝ) / (3 * n)) ^ (3 * s) * tot ^ m := by
    intro s A hA Y hY
    have hA := (mem_powersetCard.mp hA).2
    have hY := (mem_powersetCard.mp hY).2
    have e : Ev A Y = Fintype.piFinset fun k => if k ∈ A then
        (univ.filter fun x : Blk r → Fin q => ∀ t, cell cls x t ∈ Y) else univ := by
      ext P; simp only [Ev, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      refine forall_congr' fun k => ?_
      by_cases hk : k ∈ A <;> simp [hk]
    rw [e, Fintype.card_piFinset, Nat.cast_prod]
    have one := one_feature (r := r) cls f hcls Y
    have eq1 : ((Y.card : ℝ) * f / 3) ^ 3 * (q : ℝ) ^ r = (((s - 1 : ℕ) : ℝ) / (3 * n)) ^ 3 * tot := by
      rw [hY, htot, pow_add, hn]; push_cast; rw [hqf]; field_simp
    rw [eq1] at one
    calc _ ≤ ∏ k : κ, if k ∈ A then (((s - 1 : ℕ) : ℝ) / (3 * n)) ^ 3 * tot else tot := by
          refine prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
          by_cases hk : k ∈ A
          · simp only [hk, if_true]; exact one
          · simp only [hk, if_false]; rw [card_univ, hcardx]
      _ = ∏ k : κ, (if k ∈ A then (((s - 1 : ℕ) : ℝ) / (3 * n)) ^ 3 else 1) * tot := by
          refine prod_congr rfl fun k _ => ?_; split_ifs <;> simp
      _ = _ := by
          rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const, hA, ← pow_mul]
  have hsub : (univ.filter fun P : Code κ q r => ¬ GoodP2 cls P) ⊆ (Icc 2 m).biUnion fun s =>
      (powersetCard s (univ : Finset κ)).biUnion fun A =>
        (powersetCard (s - 1) (univ : Finset (Cell q G))).biUnion fun Y => Ev A Y := by
    intro P hP
    obtain ⟨s, hs, A, hA, Y, hY, h⟩ := hall cls P hN (mem_filter.mp hP).2
    exact mem_biUnion.mpr ⟨s, hs, mem_biUnion.mpr ⟨A, hA, mem_biUnion.mpr ⟨Y, hY, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩⟩
  have hc : ((univ.filter fun P : Code κ q r => ¬ GoodP2 cls P).card : ℝ)
      ≤ ∑ s ∈ Icc 2 m, ∑ A ∈ powersetCard s (univ : Finset κ),
          ∑ Y ∈ powersetCard (s - 1) (univ : Finset (Cell q G)), ((Ev A Y).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun s _ =>
      card_biUnion_le.trans (sum_le_sum fun A _ => card_biUnion_le)))
  refine hc.trans ?_
  rw [hall']
  calc _ ≤ ∑ s ∈ Icc 2 m, ((s : ℝ) / (4 * m)) ^ s * tot ^ m := by
        refine sum_le_sum fun s hs => ?_
        rw [mem_Icc] at hs
        calc _ ≤ ∑ _A ∈ powersetCard s (univ : Finset κ), ∑ _Y ∈ powersetCard (s - 1) (univ : Finset (Cell q G)),
                (((s - 1 : ℕ) : ℝ) / (3 * n)) ^ (3 * s) * tot ^ m :=
              sum_le_sum fun A hA => sum_le_sum fun Y hY => ev s A hA Y hY
          _ = ((m.choose s : ℝ) * ((3 * n).choose (s - 1)) * (((s - 1 : ℕ) : ℝ) / (3 * n)) ^ (3 * s)) * tot ^ m := by
              simp only [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
              rw [show Fintype.card (Cell q G) = 3 * n by simp [hn], ← hmdef]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (term_le m n s hs.1 hs.2 hN) (by positivity)
    _ = (∑ s ∈ Icc 2 m, ((s : ℝ) / (4 * m)) ^ s) * tot ^ m := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (series_le m hm) (by positivity)

open Classical in
/-- Lemma 9, (P1): the fraction of codes that fail is at most `m³ (2/q)^w`, with `w = 6 + r`. -/
theorem p1_fails (hq : 0 < q) :
    ((univ.filter fun P : Code κ q r => ¬ GoodP1 P).card : ℝ)
      ≤ (Fintype.card κ : ℝ) ^ 3 * (2 / q) ^ (6 + r) * Fintype.card (Code κ q r) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let Ev : κ × κ × κ → Finset (Code κ q r) := fun z =>
    univ.filter fun P => z.2.2 ≠ z.1 ∧ z.2.2 ≠ z.2.1 ∧ ∀ b, P z.2.2 b = P z.1 b ∨ P z.2.2 b = P z.2.1 b
  have hsub : (univ.filter fun P : Code κ q r => ¬ GoodP1 P) ⊆ univ.biUnion Ev := by
    intro P hP
    have := (mem_filter.mp hP).2
    simp only [GoodP1, not_forall, not_exists] at this
    obtain ⟨i, j, k, h1, h2, h3⟩ := this
    refine mem_biUnion.mpr ⟨(i, j, k), mem_univ _, mem_filter.mpr ⟨mem_univ _, h1, h2, fun b => ?_⟩⟩
    have := h3 b; tauto
  have ev : ∀ z, ((Ev z).card : ℝ) ≤ (2 / q) ^ (6 + r) * Fintype.card (Code κ q r) := by
    rintro ⟨i, j, k⟩
    have h1 : (Ev (i, j, k)).card ≤ Fintype.card (({l : κ // l ≠ k} → Blk r → Fin q) × (Blk r → Bool)) := by
      rw [← card_univ]
      refine card_le_card_of_injOn (fun P => (fun l => P l, fun b => decide (P k b = P i b))) (fun _ _ => mem_univ _) ?_
      intro P hP P' hP' he
      simp only [Ev, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP hP'
      simp only [Prod.mk.injEq] at he
      have hoff : ∀ l, l ≠ k → P l = P' l := fun l hl => congrFun he.1 ⟨l, hl⟩
      funext l
      by_cases hl : l = k
      · subst hl; funext b
        have h2 := congrFun he.2 b
        have hi := congrFun (hoff i hP.1.symm) b
        have hj := congrFun (hoff j hP.2.1.symm) b
        have a := hP.2.2 b; have a' := hP'.2.2 b
        simp only [decide_eq_decide] at h2
        by_cases h3 : P l b = P i b
        · rw [h3, h2.mp h3, hi]
        · rw [a.resolve_left h3, a'.resolve_left (fun h => h3 (h2.mpr h)), hj]
      · exact hoff l hl
    have hk : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨k⟩
    have h2 : (Fintype.card (({l : κ // l ≠ k} → Blk r → Fin q) × (Blk r → Bool)) : ℝ)
        = (2 / q) ^ (6 + r) * Fintype.card (Code κ q r) := by
      have e : Fintype.card {l : κ // l ≠ k} = Fintype.card κ - 1 := by simp [Fintype.card_subtype_compl]
      have e2 : Fintype.card (Blk r) = 6 + r := by simp
      simp only [Fintype.card_prod, Fintype.card_fun, e, e2, Fintype.card_fin, Fintype.card_bool]
      push_cast
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hk
      rw [hc, Nat.add_sub_cancel_left, pow_add ((q : ℝ) ^ (6 + r)) 1 c, pow_one, div_pow]
      have : (q : ℝ) ^ (6 + r) ≠ 0 := by positivity
      field_simp
    calc _ ≤ _ := by exact_mod_cast h1
      _ = _ := h2
  calc _ ≤ ((univ.biUnion Ev).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ z, ((Ev z).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _z : κ × κ × κ, (2 / (q : ℝ)) ^ (6 + r) * Fintype.card (Code κ q r) := sum_le_sum fun z _ => ev z
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
end Model
end SuperGap
