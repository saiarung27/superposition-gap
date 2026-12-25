import SuperGap.SgnProb
open Finset
namespace SuperGap.Sgn
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# ±1 codes at the borderline, part 3: the network

Depth 2, width `4n`. The first layer holds two associative memories: one lights the chosen `+1`
positions of the long targets, the other recognizes the few features with a short target. The
second layer writes weight `w` on the lit positions and `Y j` for every recognized short target.
-/

section Two
variable {n : ℕ}
abbrev V4 (n : ℕ) := Fin 4 × Fin n

/-- A depth-2 network given by two matrices on `V4 n`. -/
def net4 (R : Fin 2 → V4 n → Option (V4 n) → ℤ) : Net 2 (4 * n) := fun z =>
  R z.1 (finProdFinEquiv.symm z.2.1) (z.2.2.map finProdFinEquiv.symm)

lemma net4_eval (R : Fin 2 → V4 n → Option (V4 n) → ℤ) (z : Fin (4 * n) → ℤ) (a : V4 n) :
    (net4 R).eval z (finProdFinEquiv a)
      = relu (∑ b, R 1 a (some b) * relu (∑ t, R 0 b (some t) * z (finProdFinEquiv t) + R 0 b none)
          + R 1 a none) := by
  have h : (net4 R).eval z = layer (fun i k => net4 R (1, i, k))
      (layer (fun i k => net4 R (0, i, k)) z) := by
    simp [Net.eval, List.finRange_succ, List.finRange_zero]
  have hl : ∀ (l : Fin 2) (y : Fin (4 * n) → ℤ) (c : V4 n),
      layer (fun i k => net4 R (l, i, k)) y (finProdFinEquiv c)
        = relu (∑ b, R l c (some b) * y (finProdFinEquiv b) + R l c none) := by
    intro l y c
    simp only [layer, net4, Equiv.symm_apply_apply, Option.map_some, Option.map_none]
    congr 2
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
  rw [h, hl]; congr 2
  exact sum_congr rfl fun b _ => by rw [hl]

lemma net4_size (R : Fin 2 → V4 n → Option (V4 n) → ℤ) :
    (net4 R).size = ∑ z : Fin 2 × V4 n × Option (V4 n), cost (R z.1 z.2.1 z.2.2) := by
  unfold Net.size
  let e : Fin 2 × V4 n × Option (V4 n) ≃ Fin 2 × Fin (4 * n) × Option (Fin (4 * n)) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr finProdFinEquiv (Equiv.optionCongr finProdFinEquiv))
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨l, a, k⟩ := z
  cases k <;> simp [e, net4]
end Two

section Build
variable {n : ℕ} [NeZero n] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The two layers. -/
def lay (W W' : Fin n → Fin n → ℤ) (θ w : ℤ) (V : Fin n → Fin n → ℤ) :
    Fin 2 → V4 n → Option (V4 n) → ℤ := fun l a k =>
  if l = 0 then
    match k with
    | none => if a.1 = 0 ∨ a.1 = 2 then 1 - θ else -θ
    | some b => if b.1 = 0 then (if a.1 = 0 ∨ a.1 = 1 then W a.2 b.2 else W' a.2 b.2) else 0
  else
    match k with
    | none => 0
    | some b => if a.1 = 0 then
        (if b.1 = 0 then (if b.2 = a.2 then w else 0)
         else if b.1 = 1 then (if b.2 = a.2 then -w else 0)
         else if b.1 = 2 then V a.2 b.2 else -V a.2 b.2) else 0

/-- Input: the superposed code in the first block. -/
def inp4 (h : κ → Fin n → Bool) (A : Finset κ) (a : V4 n) : ℤ :=
  if a.1 = 0 then ∑ k ∈ A, (if h k a.2 = true then 1 else 0) else 0

lemma lay_eval (W W' : Fin n → Fin n → ℤ) (θ w : ℤ) (V : Fin n → Fin n → ℤ)
    (z : Fin (4 * n) → ℤ) (x : Fin n → ℤ)
    (hz : ∀ a : V4 n, z (finProdFinEquiv a) = if a.1 = 0 then x a.2 else 0) (i : Fin n) :
    (net4 (lay W W' θ w V)).eval z (finProdFinEquiv ((0 : Fin 4), i))
      = relu (w * (relu (∑ b, W i b * x b - θ + 1) - relu (∑ b, W i b * x b - θ))
          + ∑ i', V i i' * (relu (∑ b, W' i' b * x b - θ + 1) - relu (∑ b, W' i' b * x b - θ))) := by
  rw [net4_eval]
  have h0 : ∀ b : V4 n, ∑ t : V4 n, lay W W' θ w V 0 b (some t) * z (finProdFinEquiv t)
      = ∑ i', (if b.1 = 0 ∨ b.1 = 1 then W b.2 i' else W' b.2 i') * x i' := by
    intro b
    simp only [hz, lay, if_true]
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    simp
  simp only [h0]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [lay, if_true, one_ne_zero, if_false]
  have e10 : (1 : Fin 4) ≠ 0 := by decide
  have e20 : (2 : Fin 4) ≠ 0 := by decide
  have e30 : (3 : Fin 4) ≠ 0 := by decide
  have e21 : (2 : Fin 4) ≠ 1 := by decide
  have e31 : (3 : Fin 4) ≠ 1 := by decide
  have e32 : (3 : Fin 4) ≠ 2 := by decide
  have e12 : (1 : Fin 4) ≠ 2 := by decide
  simp only [e10, e20, e30, e21, e31, e32, e12, if_false, if_true, true_or, or_true, false_or,
    or_false, ite_mul, zero_mul, sum_ite_eq', sum_ite_eq, mem_univ, add_zero]
  have r1 : ∀ s : ℤ, s + (1 - θ) = s - θ + 1 := fun s => by ring
  have r2 : ∀ s : ℤ, s + -θ = s - θ := fun s => by ring
  simp only [r1, r2, mul_sub, sum_sub_distrib, neg_mul, sum_neg_distrib]
  ring

/-- Bit cost. -/
lemma lay_size (W W' : Fin n → Fin n → ℤ) (hW : ∀ a b, W a b = 0 ∨ W a b = 1)
    (hW' : ∀ a b, W' a b = 0 ∨ W' a b = 1) (θ w : ℤ) (V : Fin n → Fin n → ℤ) (Q : Finset (Fin n))
    (hV : ∀ i, ∀ i' ∉ Q, V i i' = 0) (X : ℕ) (hθ : (1 - θ).natAbs ≤ X) (hθ' : θ.natAbs ≤ X)
    (hw : w.natAbs ≤ X) (hVX : ∀ i i', (V i i').natAbs ≤ X) :
    (net4 (lay W W' θ w V)).size
      ≤ 3 * (2 * (4 * n) * (4 * n + 1)) + (6 * n + 2 * n * Q.card) * (2 * Nat.log 2 X) := by
  classical
  rw [net4_size]
  set R := lay W W' θ w V
  set big : Finset (Fin 2 × V4 n × Option (V4 n)) :=
    (univ.image fun a : V4 n => ((0 : Fin 2), a, (none : Option (V4 n))))
      ∪ (univ.image fun z : Bool × Fin n =>
          ((1 : Fin 2), ((0 : Fin 4), z.2), some ((if z.1 then (0 : Fin 4) else 1), z.2)))
      ∪ (((univ : Finset Bool) ×ˢ ((univ : Finset (Fin n)) ×ˢ Q)).image fun z =>
          ((1 : Fin 2), ((0 : Fin 4), z.2.1), some ((if z.1 then (2 : Fin 4) else 3), z.2.2)))
  have hbig : big.card ≤ 6 * n + 2 * n * Q.card := by
    refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans ?_) ?_)
    · refine (add_le_add card_image_le card_image_le).trans (le_of_eq ?_)
      simp [Fintype.card_prod]; ring
    · refine card_image_le.trans (le_of_eq ?_)
      simp [card_product]; ring
  have hall : ∀ z : Fin 2 × V4 n × Option (V4 n), cost (R z.1 z.2.1 z.2.2) ≤ 3 + 2 * Nat.log 2 X := by
    rintro ⟨l, a, k⟩
    apply cost_le_log
    have h1 : ∀ y : ℤ, y = 0 ∨ y = 1 → y.natAbs ≤ X := fun y hy => by
      rcases hy with rfl | rfl
      · simp
      · have : 1 ≤ X := by omega
        simpa using this
    simp only [R, lay]
    by_cases hl : l = 0
    · rw [if_pos hl]
      cases k with
      | none =>
        dsimp only
        by_cases ha : a.1 = 0 ∨ a.1 = 2
        · rw [if_pos ha]; exact hθ
        · rw [if_neg ha]; simpa using hθ'
      | some b =>
        dsimp only
        by_cases hb : b.1 = 0
        · rw [if_pos hb]
          by_cases ha : a.1 = 0 ∨ a.1 = 1
          · rw [if_pos ha]; exact h1 _ (hW _ _)
          · rw [if_neg ha]; exact h1 _ (hW' _ _)
        · rw [if_neg hb]; simp
    · rw [if_neg hl]
      cases k with
      | none => simp
      | some b =>
        dsimp only
        split_ifs <;> first
          | exact hw | exact hVX _ _ | (rw [Int.natAbs_neg]; exact hw)
          | (rw [Int.natAbs_neg]; exact hVX _ _) | simp
  have hsmall : ∀ z : Fin 2 × V4 n × Option (V4 n), z ∉ big → cost (R z.1 z.2.1 z.2.2) ≤ 3 := by
    rintro ⟨l, a, k⟩ hz
    apply cost_le_three
    simp only [big, mem_union, not_or] at hz
    obtain ⟨⟨z0, z1⟩, z2⟩ := hz
    simp only [R, lay]
    by_cases hl : l = 0
    · rw [if_pos hl]
      cases k with
      | none => exact absurd (mem_image.mpr ⟨a, mem_univ _, by rw [hl]⟩) z0
      | some b =>
        dsimp only; split_ifs
        · rcases hW a.2 b.2 with h | h <;> simp [h]
        · rcases hW' a.2 b.2 with h | h <;> simp [h]
        · simp
    · have hl1 : l = 1 := by fin_cases l <;> simp_all
      rw [if_neg hl]
      cases k with
      | none => simp
      | some b =>
        obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
        dsimp only
        by_cases ha : a1 = 0
        · rw [if_pos ha]
          by_cases h0 : b1 = 0
          · rw [if_pos h0]
            by_cases h : b2 = a2
            · exact absurd (mem_image.mpr ⟨(true, a2), mem_univ _, by simp [hl1, ha, h0, h]⟩) z1
            · simp [h]
          · rw [if_neg h0]
            by_cases h1 : b1 = 1
            · rw [if_pos h1]
              by_cases h : b2 = a2
              · exact absurd (mem_image.mpr ⟨(false, a2), mem_univ _, by simp [hl1, ha, h1, h]⟩) z1
              · simp [h]
            · rw [if_neg h1]
              by_cases hq : b2 ∈ Q
              · exfalso
                by_cases h2 : b1 = 2
                · exact z2 (mem_image.mpr ⟨(true, a2, b2), by simp [hq], by simp [hl1, ha, h2]⟩)
                · have h3 : b1 = 3 := by omega
                  exact z2 (mem_image.mpr ⟨(false, a2, b2), by simp [hq], by simp [hl1, ha, h3]⟩)
              · rw [hV a2 b2 hq]; simp
        · simp [ha]
  have hcard : Fintype.card (Fin 2 × V4 n × Option (V4 n)) = 2 * (4 * n) * (4 * n + 1) := by
    simp [Fintype.card_prod, Fintype.card_option]; ring
  calc _ ≤ ∑ z : Fin 2 × V4 n × Option (V4 n), (3 + if z ∈ big then 2 * Nat.log 2 X else 0) := by
        refine sum_le_sum fun z _ => ?_
        by_cases h : z ∈ big
        · rw [if_pos h]; exact hall z
        · rw [if_neg h]; simpa using hsmall z h
    _ = 3 * Fintype.card (Fin 2 × V4 n × Option (V4 n)) + big.card * (2 * Nat.log 2 X) := by
        rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_ite_mem, univ_inter, sum_const,
          smul_eq_mul]; ring
    _ ≤ _ := by rw [hcard]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbig) _

/-- Positions lit for the feature `k`: chosen positions of a long target. -/
def UL (τ : ℕ) (U : κ → Finset (Fin n)) (π : Equiv.Perm κ) (C : κ → Col n) (k : κ) : Finset (Fin n) :=
  if (P (C (π k))).card < τ then ∅ else U (π k)
/-- The detector of a feature with a short target. -/
def UD (τ : ℕ) (ψ : κ → Fin n) (π : Equiv.Perm κ) (C : κ → Col n) (k : κ) : Finset (Fin n) :=
  if (P (C (π k))).card < τ then {ψ k} else ∅

open Classical in
/-- Output weights of the detectors. -/
noncomputable def Vw (τ z B : ℕ) (ψ : κ → Fin n) (π : Equiv.Perm κ) (C : κ → Col n)
    (i i' : Fin n) : ℤ :=
  ∑ k ∈ univ.filter (fun k => (P (C (π k))).card < τ ∧ ψ k = i'), Y τ z B C (π k) i

/-- What it means that a ±1 code `(c, g)` with input code `h` is implemented by a network of depth 2
with at most `W` neurons and `Bd` bits. -/
def Solv (π : Equiv.Perm κ) (v W Bd : ℕ) (c g h : κ → Fin n → Bool) : Prop :=
  ∃ n' ≤ W, ∃ N : Net 2 n', N.size ≤ Bd ∧ ∃ ei eo : Fin n ↪ Fin n', ∀ A : Finset κ, A.card ≤ v →
    ∀ j, thrS (fun i => N.eval (pad ei fun b => ∑ k ∈ A, if h k b = true then 1 else 0) (eo i))
      (c j) (g j) ↔ j ∈ A.image π

/-- **The network does its job** when the code is typical and the memories make no mistake. -/
theorem solv_of_typ {τ z z₁ ℓ u m₁ s v w B θ N₀ : ℕ} {C : κ → Col n} {U : κ → Finset (Fin n)}
    (h : κ → Fin n → Bool) (π : Equiv.Perm κ) (ht : Typ τ z z₁ ℓ u m₁ C U)
    (hU : ∀ k, τ ≤ (P (C k)).card → U k ⊆ P (C k) ∧ (U k).card = s)
    (n1 : u + 2 * (8 * v * w + v * (B + 4 * u)) ≤ 2 * (w * s))
    (n2 : z₁ + 2 * (4 * v * w + 36 * v) ≤ 2 * B) (n3 : 2 * (B + 4 * v * w + 36 * v) ≤ z)
    (n4 : 2 * (4 * v * w + 36 * v) < ℓ) (n5 : 2 * (4 * v * w + 4 * τ * v) < ℓ) (n6 : B ≤ 4 * m₁)
    (hN₀ : (univ.filter fun j => (P (C j)).card < τ).card ≤ N₀) (hNn : N₀ ≤ n)
    (ψ : κ → Fin n) (hψ : ∀ k k', (P (C (π k))).card < τ → (P (C (π k'))).card < τ → ψ k = ψ k' → k = k')
    (hθ : ∀ k, θ ≤ ones (h k)) (hθn : θ ≤ n) (hwn : w ≤ n) (hBn : B + 4 ≤ n)
    (f1 : ∀ A : Finset κ, A.card ≤ v → ∀ i ∉ A.biUnion (UL τ U π C),
      aval (UL τ U π C) (fun k => supp (h k)) A i < θ)
    (f2 : ∀ A : Finset κ, A.card ≤ v → ∀ i ∉ A.biUnion (UD τ ψ π C),
      aval (UD τ ψ π C) (fun k => supp (h k)) A i < θ) :
    Solv π v (4 * n) (3 * (2 * (4 * n) * (4 * n + 1)) + (6 * n + 2 * n * N₀) * (2 * Nat.log 2 n))
      (fun k => (C k).1) (fun k => (C k).2) h := by
  classical
  have hY0 : ∀ j i, 0 ≤ Y τ z B C j i ∧ Y τ z B C j i ≤ B + 4 := fun j i => by
    unfold Y; split_ifs <;> constructor <;> omega
  have hV1 : ∀ i i', 0 ≤ Vw τ z B ψ π C i i' ∧ Vw τ z B ψ π C i i' ≤ B + 4 := fun i i' => by
    unfold Vw
    refine ⟨sum_nonneg fun k _ => (hY0 _ _).1, ?_⟩
    have hc : (univ.filter fun k => (P (C (π k))).card < τ ∧ ψ k = i').card ≤ 1 :=
      card_le_one.mpr fun a ha b hb => by
        have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2
        exact hψ a b ha'.1 hb'.1 (ha'.2.trans hb'.2.symm)
    refine (sum_le_card_nsmul _ _ _ fun k _ => (hY0 (π k) i).2).trans ?_
    rw [nsmul_eq_mul]
    calc _ ≤ (1 : ℤ) * (B + 4) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := one_mul _
  set Q : Finset (Fin n) := (univ.filter fun k => (P (C (π k))).card < τ).image ψ
  have hQ : Q.card ≤ N₀ := by
    refine card_image_le.trans (le_trans (le_of_eq ?_) hN₀)
    refine card_bij (fun k _ => π k) (fun k hk => by simpa using hk) (fun a _ b _ e => π.injective e)
      fun j hj => ⟨π.symm j, by simpa using hj, by simp⟩
  set hh : κ → Finset (Fin n) := fun k => supp (h k)
  let N := net4 (lay (Wm (UL τ U π C) hh) (Wm (UD τ ψ π C) hh) θ w (Vw τ z B ψ π C))
  let eb : Fin n ↪ Fin (4 * n) := ⟨fun i => finProdFinEquiv ((0 : Fin 4), i), fun a b e => by
    simpa using finProdFinEquiv.injective e⟩
  refine ⟨4 * n, le_rfl, N, ?_, eb, eb, fun A hA j => ?_⟩
  · refine (lay_size _ _ (Wm_01 _ _) (Wm_01 _ _) θ w _ Q (fun i i' hi' => ?_) n (by omega)
      (by simpa using hθn) (by simpa using hwn) fun i i' => ?_).trans (by gcongr)
    · unfold Vw; rw [filter_eq_empty_iff.mpr, sum_empty]
      rintro k - ⟨h1, h2⟩
      exact hi' (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩)
    · have := hV1 i i'; omega
  · have hout : (fun i => N.eval (pad eb fun b => ∑ k ∈ A, if h k b = true then 1 else 0) (eb i))
        = yF τ z B w C U (A.image π) := by
      funext i
      have hx : ∀ b, (∑ k ∈ A, if h k b = true then (1 : ℤ) else 0) = xin hh A b := fun b => by
        unfold xin; exact sum_congr rfl fun k _ => by simp [hh, supp]
      show N.eval _ (finProdFinEquiv ((0 : Fin 4), i)) = _
      rw [lay_eval _ _ _ _ _ _ (fun b => xin hh A b) (fun a => ?_) i]
      swap
      · obtain ⟨a1, a2⟩ := a
        by_cases ha : a1 = 0
        · subst ha; rw [if_pos rfl, ← hx]; exact pad_apply eb _ a2
        · rw [if_neg ha]; unfold pad
          rw [Function.extend_apply']; · rfl
          rintro ⟨b, hb⟩; exact ha (by simpa using (congrArg Prod.fst (finProdFinEquiv.injective hb)).symm)
      have hav : ∀ (U' : κ → Finset (Fin n)) (i' : Fin n),
          ∑ b, Wm U' hh i' b * xin hh A b = aval U' hh A i' := fun U' i' => rfl
      simp only [hav]
      have hlit : ∀ (U' : κ → Finset (Fin n)), (∀ i ∉ A.biUnion U', aval U' hh A i < θ) → ∀ i',
          relu (aval U' hh A i' - θ + 1) - relu (aval U' hh A i' - θ)
            = if i' ∈ A.biUnion U' then 1 else 0 := fun U' hf i' => by
        have := yout_eq U' hh θ 1 hθ A hf i'
        unfold yout at this; rwa [one_mul] at this
      rw [hlit _ (f1 A hA)]
      simp only [hlit _ (f2 A hA)]
      have e1 : (i ∈ A.biUnion (UL τ U π C)) ↔
          i ∈ ((A.image π).filter fun j => τ ≤ (P (C j)).card).biUnion U := by
        simp only [mem_biUnion, mem_filter, mem_image, UL]
        constructor
        · rintro ⟨k, hk, hi⟩
          split_ifs at hi with hs
          · simp at hi
          · exact ⟨π k, ⟨⟨k, hk, rfl⟩, not_lt.mp hs⟩, hi⟩
        · rintro ⟨j, ⟨⟨k, hk, rfl⟩, hs⟩, hi⟩
          exact ⟨k, hk, by rw [if_neg (not_lt.mpr hs)]; exact hi⟩
      have e2 : ∑ i', Vw τ z B ψ π C i i' * (if i' ∈ A.biUnion (UD τ ψ π C) then (1 : ℤ) else 0)
          = ∑ j ∈ (A.image π).filter (fun j => (P (C j)).card < τ), Y τ z B C j i := by
        have e3 : ∀ i', Vw τ z B ψ π C i i' * (if i' ∈ A.biUnion (UD τ ψ π C) then (1 : ℤ) else 0)
            = ∑ k ∈ A.filter (fun k => (P (C (π k))).card < τ),
                if ψ k = i' then Y τ z B C (π k) i else 0 := by
          intro i'
          by_cases hi' : i' ∈ A.biUnion (UD τ ψ π C)
          · rw [if_pos hi', mul_one]
            obtain ⟨k, hk, hik⟩ := mem_biUnion.mp hi'
            unfold UD at hik; split_ifs at hik with hs
            swap
            · simp at hik
            have hik' := mem_singleton.mp hik
            unfold Vw
            rw [sum_eq_single k, sum_eq_single k]
            · rw [if_pos hik'.symm]
            · intro k' hk' hne
              refine if_neg fun e => hne (hψ k' k (mem_filter.mp hk').2 hs (e.trans hik'))
            · intro hn; exact absurd (mem_filter.mpr ⟨hk, hs⟩) hn
            · intro k' hk' hne
              have := (mem_filter.mp hk').2
              exact absurd (hψ k' k this.1 hs (this.2.trans hik')) hne
            · intro hn; exact absurd (mem_filter.mpr ⟨mem_univ _, hs, hik'.symm⟩) hn
          · rw [if_neg hi', mul_zero]; symm
            refine sum_eq_zero fun k hk => if_neg fun e => hi' ?_
            refine mem_biUnion.mpr ⟨k, (mem_filter.mp hk).1, ?_⟩
            unfold UD; rw [if_pos (mem_filter.mp hk).2, e]; simp
        simp only [e3]
        rw [sum_comm]
        simp only [sum_ite_eq, mem_univ, if_true]
        rw [filter_image, sum_image fun a _ b _ e => π.injective e]
      rw [e2]
      have hnn : 0 ≤ yF τ z B w C U (A.image π) i := by
        unfold yF
        refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num))
          (sum_nonneg fun j _ => (hY0 j i).1)
      rw [← relu_of hnn]; unfold yF
      congr 2
      exact congrArg _ (if_congr e1 rfl rfl)
    rw [hout]
    exact read ht hU n1 n2 n3 n4 n5 n6 (A.image π) (card_image_le.trans hA) j
end Build

end SuperGap.Sgn
