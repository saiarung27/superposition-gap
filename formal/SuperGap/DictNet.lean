import SuperGap.Stage
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {I V₀ : Type} {n : ℕ} {e₀ : V₀ ↪ Fin n} {y₀ : V₀ → I → ℤ} {D : ℕ}

lemma par_and_left {k : ℕ} (m : Bool) (f : Fin k → Bool) : par (fun j => m && f j) = (m && par f) := by
  cases m <;> simp [par]

lemma tableStage' {V Vc J W : Type} [Fintype V] [Fintype Vc] [Fintype J] [Fintype W] {A B k : ℕ} (hk : A + B = k)
    {y : V → I → ℤ} (h : Rz e₀ y₀ D y) (T : (Fin k → Bool) → W → Bool)
    (px : J → Fin k → V) (hpx : ∀ j, Function.Injective (px j)) (pv : J → V) (pc : Vc → V)
    (x : J → I → Fin k → Bool) (v : J → I → Bool)
    (hx : ∀ j i S, y (px j i) S = bi (x j S i)) (hv : ∀ j S, y (pv j) S = bi (v j S)) (hc : ∀ c S, 0 ≤ y (pc c) S)
    (hAB : k ≤ n) (hn : 1 ≤ n)
    (w1 : Fintype.card J * 2 ^ A + (Fintype.card J * 2 ^ B + Fintype.card Vc) ≤ n)
    (w2 : Fintype.card J * (2 ^ B * Fintype.card W) + Fintype.card Vc ≤ n)
    (w3 : Fintype.card J * Fintype.card W + Fintype.card Vc ≤ n) :
    Rz e₀ y₀ (D + 3) (Sum.elim (fun (z : J × W) S => bi (v z.1 S && T (x z.1 S) z.2)) fun c S => y (pc c) S) := by
  subst hk; exact tableStage h T px hpx pv pc x v hx hv hc hAB hn w1 w2 w3

lemma exists_hash' {r : ℕ} (R E : ℕ) (hE : E = R + 3) (hRE : R ≤ E) (K : Finset (Fin r → Bool)) (hK : K.card ≤ 2 ^ R) :
    ∃ (s₀ : Fin (r + E) → Bool) (seed : (Fin R → Bool) → Fin (r + E) → Bool) (mask off : (Fin R → Bool) → Fin E → Bool),
      (∀ g i, mask g i = true → off g i = false) ∧
      Set.InjOn (fun (x : Fin r → Bool) (i : Fin E) =>
        off (fun i => toep s₀ x (Fin.castLE hRE i)) i ^^ (mask (fun i => toep s₀ x (Fin.castLE hRE i)) i
          && toep (seed (fun i => toep s₀ x (Fin.castLE hRE i))) x i)) K := by
  subst hE; exact exists_hash R K hK

/-- **Lemma 6.** For a finite set `K` of keys and values `val`, fourteen layers map a word `x` and a valid bit
`v` to `val x` and the bit `1` if `v = 1` and `x ∈ K`, and to zeros otherwise. -/
theorem dictStage {V ω : Type} [Fintype V] [Fintype ω] {r R A B A' B' : ℕ} (hA : A + B = R) (hA' : A' + B' = R + 3)
    {y : V → I → ℤ} (h : Rz e₀ y₀ D y) (K : Finset (Fin r → Bool)) (hK : K.card ≤ 2 ^ R)
    (val : (Fin r → Bool) → ω → Bool) (px : Fin r → V) (hpx : Function.Injective px) (pv : V)
    (x : I → Fin r → Bool) (v : I → Bool) (hx : ∀ i S, y (px i) S = bi (x S i)) (hv : ∀ S, y pv S = bi (v S))
    (w1 : (R + 3) * r + 2 * (R + 3) + r + 1 ≤ n) (w2 : 2 ^ A + 2 ^ B + r + 1 ≤ n)
    (w3 : 2 ^ B * (r + 3 * (R + 3)) + r + 1 ≤ n) (w4 : 2 ^ A' + 2 ^ B' + r ≤ n)
    (w5 : 2 ^ B' * (r + Fintype.card ω + 1) + 2 * r + Fintype.card ω + 1 ≤ n) :
    Rz e₀ y₀ (D + 14) (Sum.elim (fun w S => bi (v S && (decide (x S ∈ K) && val (x S) w)))
      fun (_ : Unit) S => bi (v S && decide (x S ∈ K))) := by
  classical
  have hRr : R * r ≤ (R + 3) * r := Nat.mul_le_mul_right _ (by omega)
  have hB1 : r + 3 * (R + 3) ≤ 2 ^ B * (r + 3 * (R + 3)) := Nat.le_mul_of_pos_left _ (by positivity)
  have hB2 : r + Fintype.card ω + 1 ≤ 2 ^ B' * (r + Fintype.card ω + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨E, hE⟩ : ∃ E, E = R + 3 := ⟨_, rfl⟩
  rw [← hE] at hA' w1 w3 hRr hB1
  have hRE : R ≤ E := by omega
  obtain ⟨s₀, seed, mask, off, hno, hinj⟩ := exists_hash' R E hE hRE K hK
  let bk : (Fin r → Bool) → Fin R → Bool := fun k i => toep s₀ k (Fin.castLE hRE i)
  let addr : (Fin r → Bool) → Fin E → Bool := fun k i => off (bk k) i ^^ (mask (bk k) i && toep (seed (bk k)) k i)
  have haddr : Set.InjOn addr K := hinj
  -- bucket bits
  have r1 := parityStage (O := Fin R) (Vc := Fin r ⊕ Unit) h (fun _ j => px j) (fun _ => hpx)
    (fun i j => s₀ ⟨(Fin.castLE hRE i : ℕ) + j, by have := (Fin.castLE hRE i).2; omega⟩) (fun _ j S => x S j)
    (fun _ j S => hx j S) (Sum.elim px fun _ => pv)
    (by rintro (j | _) S
        · simp only [Sum.elim_inl, hx]; exact bi_nonneg _
        · simp only [Sum.elim_inr, hv]; exact bi_nonneg _)
    (by omega) (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
  -- first table
  let T1 : (Fin R → Bool) → (Fin (r + E) ⊕ (Fin E ⊕ Fin E)) → Bool := fun g => Sum.elim (seed g) (Sum.elim (mask g) (off g))
  have r2 := tableStage' (J := Unit) (Vc := Fin r ⊕ Unit) hA r1 T1 (fun _ i => .inl i)
    (fun _ _ _ h => by simpa using h) (fun _ => .inr (.inr ())) Sum.inr (fun _ S => bk (x S)) (fun _ S => v S)
    (fun _ i S => rfl) (fun _ S => by simp only [Sum.elim_inr, hv])
    (by rintro (j | _) S
        · simp only [Sum.elim_inl, Sum.elim_inr, hx]; exact bi_nonneg _
        · simp only [Sum.elim_inr, hv]; exact bi_nonneg _)
    (by omega) (by omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, one_mul]
        rw [show r + E + (E + E) = r + 3 * E by ring]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
  -- products
  let pr : Fin E → Fin r → I → Bool := fun i j S =>
    (v S && mask (bk (x S)) i) && (v S && seed (bk (x S)) ⟨i + j, by omega⟩) && x S j
  have r3 := r2.step (V' := (Fin E × Fin r) ⊕ (Fin E ⊕ (Fin r ⊕ Unit)))
    (Sum.elim (fun z S => bi (pr z.1 z.2 S)) (Sum.elim (fun i S => bi (v S && off (bk (x S)) i))
      (Sum.elim (fun j S => bi (x S j)) fun _ S => bi (v S))))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega) (by
      rintro (⟨i, j⟩ | i | j | _)
      · refine ⟨fun u => u (.inl ((), .inr (.inl i))) + u (.inl ((), .inl ⟨i + j, by omega⟩)) + u (.inr (.inl j)), -2,
          (((Fm.proj _).add (Fm.proj _)).add (Fm.proj _)).mono (L := 4) (by norm_num), ?_, fun S => ?_⟩
        · have : 2 ≤ n := by have := i.2; omega
          simpa using this
        · simp only [Sum.elim_inl, Sum.elim_inr, hx, pr, T1]; exact (and3 _ _ _).symm
      · exact Nrn.keep _ (Sum.inl ((), Sum.inr (Sum.inr i))) fun S => bi_nonneg _
      · refine ⟨fun u => u (.inr (.inl j)), 0, (Fm.proj _).mono (by norm_num), by simp, fun S => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, hx, add_zero, relu_bi]
      · refine ⟨fun u => u (.inr (.inr ())), 0, (Fm.proj _).mono (by norm_num), by simp, fun S => ?_⟩
        simp only [Sum.elim_inr, hv, add_zero, relu_bi])
  -- masked hash
  have r4 := parityStage (O := Fin E) (Vc := Fin E ⊕ (Fin r ⊕ Unit)) r3 (fun i j => .inl (i, j))
    (fun _ _ _ h => by simpa using h) (fun _ _ => true) pr (fun _ _ _ => rfl) Sum.inr
    (by rintro (i | j | _) S <;> exact bi_nonneg _) (by omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
  -- address
  let adr : I → Fin E → Bool := fun S i => (v S && off (bk (x S)) i) ^^ par fun j => true && pr i j S
  have hadr : ∀ S, v S = true → adr S = addr (x S) := by
    intro S hS; funext i
    simp only [adr, addr, pr, hS, Bool.true_and, Bool.and_assoc]
    rw [par_and_left]; rfl
  have r5 := r4.step (V' := Fin E ⊕ (Fin r ⊕ Unit))
    (Sum.elim (fun i S => bi (adr S i)) (Sum.elim (fun j S => bi (x S j)) fun _ S => bi (v S)))
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega) (by
      rintro (i | j | _)
      · refine ⟨fun u => u (.inr (.inl i)) + u (.inl i), 0, ((Fm.proj _).add (Fm.proj _)).mono (by norm_num),
          by simp, fun S => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
        have key : bi (v S && off (bk (x S)) i) + bi (par fun j => true && pr i j S) = bi (adr S i) := by
          simp only [adr]
          by_cases hm : (v S && mask (bk (x S)) i) = true
          · have : off (bk (x S)) i = false := hno _ _ (by simp only [Bool.and_eq_true] at hm; exact hm.2)
            rw [this]; simp
          · have : (par fun j => true && pr i j S) = false := by
              simp only [Bool.not_eq_true] at hm
              simp only [pr, hm, Bool.false_and, Bool.and_false]; simp [par]
            rw [this]; simp
        rw [key, relu_bi]
      · exact Nrn.keep _ (Sum.inr (Sum.inr (Sum.inl j))) fun S => bi_nonneg _
      · exact Nrn.keep _ (Sum.inr (Sum.inr (Sum.inr ()))) fun S => bi_nonneg _)
  -- second table
  let T2 : (Fin E → Bool) → (Fin r ⊕ (ω ⊕ Unit)) → Bool := fun c =>
    if h : ∃ k ∈ K, addr k = c then Sum.elim h.choose (Sum.elim (val h.choose) fun _ => true) else fun _ => false
  have r6 := tableStage' (J := Unit) (Vc := Fin r) hA' r5 T2 (fun _ i => .inl i)
    (fun _ _ _ h => by simpa using h) (fun _ => .inr (.inr ())) (fun j => Sum.inr (Sum.inl j)) (fun _ S => adr S) (fun _ S => v S)
    (fun _ i S => rfl) (fun _ S => rfl) (fun j S => bi_nonneg _) (by omega) (by omega)
    (by simp only [Fintype.card_fin, Fintype.card_unit]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, one_mul]; rw [← add_assoc]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
  let κ : I → Fin r → Bool := fun S j => v S && T2 (adr S) (.inl j)
  let yy : ω → I → Bool := fun w S => v S && T2 (adr S) (.inr (.inl w))
  let fl : I → Bool := fun S => v S && T2 (adr S) (.inr (.inr ()))
  have r7 := r6.step (V' := (Fin r × Bool) ⊕ (ω ⊕ Unit))
    (Sum.elim (fun z S => if z.2 then relu (bi (κ S z.1) - bi (x S z.1)) else relu (bi (x S z.1) - bi (κ S z.1)))
      (Sum.elim (fun w S => bi (yy w S)) fun _ S => bi (fl S)))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega) (by
      rintro (⟨j, b⟩ | w | _)
      · cases b
        · exact ⟨fun u => u (.inr j) - u (.inl ((), .inl j)), 0, ((Fm.proj _).sub (Fm.proj _)).mono (by norm_num),
            by simp, fun S => by rw [add_zero]; rfl⟩
        · exact ⟨fun u => u (.inl ((), .inl j)) - u (.inr j), 0, ((Fm.proj _).sub (Fm.proj _)).mono (by norm_num),
            by simp, fun S => by rw [add_zero]; rfl⟩
      · exact Nrn.keep _ (Sum.inl ((), Sum.inr (Sum.inl w))) fun S => bi_nonneg _
      · exact Nrn.keep _ (Sum.inl ((), Sum.inr (Sum.inr ()))) fun S => bi_nonneg _)
  have hfy : ∀ w S, fl S = false → yy w S = false := by
    intro w S hf
    simp only [fl, yy, T2] at hf ⊢
    split_ifs at hf ⊢ with hc
    · simp only [Sum.elim_inr, Bool.and_true] at hf; rw [hf]; rfl
    · simp
  have sem : ∀ S, (fl S && decide (κ S = x S)) = (v S && decide (x S ∈ K)) ∧
      ∀ w, (yy w S && decide (κ S = x S)) = (v S && (decide (x S ∈ K) && val (x S) w)) := by
    intro S
    cases hS : v S with
    | false => simp [fl, yy, hS]
    | true =>
      have ha := hadr S hS
      simp only [fl, yy, κ, hS, ha, Bool.true_and, T2]
      by_cases hc : ∃ k ∈ K, addr k = addr (x S)
      · have hs := hc.choose_spec
        simp only [dif_pos hc, Sum.elim_inl, Sum.elim_inr, Bool.true_and]
        by_cases hm : x S ∈ K
        · have e : hc.choose = x S := haddr hs.1 hm hs.2
          simp [e, hm]
        · have e : hc.choose ≠ x S := fun e => hm (e ▸ hs.1)
          have e' : ¬ ((fun j => hc.choose j) = x S) := e
          simp [e', hm]
      · have hm : x S ∉ K := fun hm => hc ⟨_, hm, rfl⟩
        simp [dif_neg hc, hm]
  have fd : Fm 1 fun u : (Fin r × Bool) ⊕ (ω ⊕ Unit) → ℤ => ∑ z : Fin r × Bool, 1 * u (.inl z) :=
    Fm.sum 1 Sum.inl Sum.inl_injective _ fun _ => by simp
  have ed : ∀ S, ∑ z : Fin r × Bool, 1 * (if z.2 then relu (bi (κ S z.1) - bi (x S z.1)) else relu (bi (x S z.1) - bi (κ S z.1)))
      = dist (fun j => bi (κ S j)) (fun j => bi (x S j)) := by
    intro S; rw [Fintype.sum_prod_type, dist]
    refine sum_congr rfl fun j _ => ?_
    simp
  exact r7.step _ (by simp only [Fintype.card_sum, Fintype.card_unit]; omega) (by
    rintro (w | _)
    · refine ⟨fun u => u (.inr (.inl w)) + (u (.inr (.inr ())) - ∑ z : Fin r × Bool, 1 * u (.inl z)), -1,
        ((Fm.proj _).add ((Fm.proj _).sub fd)).mono (by norm_num), by simp; omega, fun S => ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, ed]
      rw [← sub_eq_add_neg, (dict_output (κ S) (x S) (yy w S) (fl S) (hfy w S)).1, (sem S).2 w]
    · refine ⟨fun u => u (.inr (.inr ())) - ∑ z : Fin r × Bool, 1 * u (.inl z), 0,
        ((Fm.proj _).sub fd).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, ed, add_zero]
      rw [(dict_output (κ S) (x S) false (fl S) (fun _ => rfl)).2, (sem S).1])

/-- Splitting `k` address bits so that both sides of the table are small. -/
lemma split_bits (h k l N : ℕ) (hN : N = 2 ^ h) (c : ℕ) (h1 : 2 ^ k * l ≤ c * N ^ 2) (hl : l ≤ c * N) :
    ∃ A B, A + B = k ∧ 2 ^ A ≤ N ∧ 2 ^ B * l ≤ c * N := by
  rcases le_total h k with hh | hh
  · refine ⟨h, k - h, by omega, hN.ge, ?_⟩
    have hp : 0 < 2 ^ h := by positivity
    have e : 2 ^ k = 2 ^ h * 2 ^ (k - h) := by rw [← pow_add]; congr 1; omega
    refine Nat.le_of_mul_le_mul_left ?_ hp
    calc 2 ^ h * (2 ^ (k - h) * l) = 2 ^ k * l := by rw [e]; ring
      _ ≤ c * N ^ 2 := h1
      _ = 2 ^ h * (c * N) := by rw [hN]; ring
  · refine ⟨k, 0, by omega, ?_, by simpa using hl⟩
    rw [hN]; exact Nat.pow_le_pow_right (by norm_num) hh

/-- Lemma 6 with its width: `N` is a power of two with `2^l l ≤ 4 N²`, and `l` bounds all word lengths. -/
theorem dictStage_width {V ω : Type} [Fintype V] [Fintype ω] {r h l N c : ℕ} (hN : N = 2 ^ h) (hl2 : 2 ≤ l)
    (hl : l ≤ N) (hll : l ^ 2 ≤ 4 * N) (h1 : 2 ^ l * l ≤ 4 * N ^ 2) (hr : r ≤ 2 * l) (hω : Fintype.card ω ≤ c * l)
    (hn : 50 * (c + 3) * N ≤ n)
    {y : V → I → ℤ} (hy : Rz e₀ y₀ D y) (K : Finset (Fin r → Bool)) (hK : K.card ≤ 2 ^ l)
    (val : (Fin r → Bool) → ω → Bool) (px : Fin r → V) (hpx : Function.Injective px) (pv : V)
    (x : I → Fin r → Bool) (v : I → Bool) (hx : ∀ i S, y (px i) S = bi (x S i)) (hv : ∀ S, y pv S = bi (v S)) :
    Rz e₀ y₀ (D + 14) (Sum.elim (fun w S => bi (v S && (decide (x S ∈ K) && val (x S) w)))
      fun (_ : Unit) S => bi (v S && decide (x S ∈ K))) := by
  obtain ⟨A, B, hA, a1, a2⟩ := split_bits h l l N hN 4 h1 (by omega)
  obtain ⟨A', B', hA', b1, b2⟩ := split_bits h (l + 3) l N hN 32 (by rw [pow_add]; nlinarith) (by omega)
  have a3 : 2 ^ B ≤ 4 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans a2
  have b3 : 2 ^ B' ≤ 32 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans b2
  have hcN : c * l ≤ c * N := Nat.mul_le_mul_left _ hl
  have hn' : 50 * (c * N) + 150 * N ≤ n := by
    calc _ = 50 * (c + 3) * N := by ring
      _ ≤ n := hn
  refine dictStage hA hA' hy K hK val px hpx pv x v hx hv ?_ (by omega) ?_ (by omega) ?_
  · have : (l + 3) * r ≤ 2 * l ^ 2 + 6 * l := by
      calc _ ≤ (l + 3) * (2 * l) := Nat.mul_le_mul_left _ hr
        _ = _ := by ring
    omega
  · have : 2 ^ B * (r + 3 * (l + 3)) ≤ 10 * (2 ^ B * l) := by
      calc _ ≤ 2 ^ B * (10 * l) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  · have : 2 ^ B' * (r + Fintype.card ω + 1) ≤ (c + 3) * (2 ^ B' * l) := by
      calc _ ≤ 2 ^ B' * ((c + 3) * l) := Nat.mul_le_mul_left _ (by
            have : (c + 3) * l = c * l + 3 * l := by ring
            omega)
        _ = _ := by ring
    have h3 : (c + 3) * (2 ^ B' * l) ≤ 32 * (c * N) + 96 * N := by
      calc _ ≤ (c + 3) * (32 * N) := Nat.mul_le_mul_left _ b2
        _ = _ := by ring
    omega
end SuperGap
