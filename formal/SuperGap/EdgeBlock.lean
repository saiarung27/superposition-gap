import SuperGap.EdgeSem
open Finset
namespace SuperGap.Edge
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Stacking at every density, part 2: the block network

`block`: a network of depth 24 with small parameters that maps `rep E w A` to
`rep E w (π(A))`, on the same neurons, for every active set `A` of size at most `v`.
-/

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d s : ℕ}
variable {c : κ → Fin d → Bool} {E : κ → Fin s → Fin d} {v w : ℕ}

lemma all_bits_on {T : ℕ} (Q : Finset (Fin T)) (f : Fin T → Bool) :
    relu (∑ t, (if t ∈ Q then (1 : ℤ) else 0) * bi (f t) + (1 - (Q.card : ℤ)))
      = bi (decide (∀ t ∈ Q, f t = true)) := by
  have h := all_bits fun t => decide (t ∈ Q → f t = true)
  have e : ∑ t : Fin T, bi (decide (t ∈ Q → f t = true))
      = ∑ t, (if t ∈ Q then (1 : ℤ) else 0) * bi (f t) + ((T : ℤ) - Q.card) := by
    have h2 : ∑ t : Fin T, (1 - if t ∈ Q then (1 : ℤ) else 0) = (T : ℤ) - Q.card := by
      rw [sum_sub_distrib]; simp
    rw [← h2, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases hq : t ∈ Q <;> cases hf : f t <;> simp [hq]
  rw [e] at h
  rw [show ∑ t, (if t ∈ Q then (1 : ℤ) else 0) * bi (f t) + (1 - (Q.card : ℤ))
    = ∑ t, (if t ∈ Q then (1 : ℤ) else 0) * bi (f t) + ((T : ℤ) - Q.card) + (1 - T) by ring, h]
  congr 1; exact decide_eq_decide.mpr (by simp only [decide_eq_true_eq])

section Front
variable {n₁ T lg : ℕ} (dig : Fin d → Fin lg → Bool)

/-- Bits of the position number `t`. -/
def addrBit (E : κ → Fin s → Fin d) (dig : Fin d → Fin lg → Bool) (A : Finset κ) (t : ℕ)
    (β : Fin lg) : Bool := decide (∃ i, tag E A t i = true ∧ dig i β = true)
/-- There is a position number `t`. -/
def hasPos (E : κ → Fin s → Fin d) (A : Finset κ) (t : ℕ) : Bool :=
  decide (∃ i, tag E A t i = true)

/-- The first five layers: list the nonzero positions in binary. -/
theorem frontStage (hw : 1 ≤ w) (e₁ : Fin d ↪ Fin n₁)
    (w1 : d * (T + 2) + 2 * d ≤ n₁) (w2 : T * lg + T ≤ n₁) (w3 : T * d ≤ n₁) (w4 : T + 2 ≤ n₁) :
    Rz e₁ (fun i (A : Act κ v) => rep E w A.1 i) 5
      (Sum.elim (fun (z : Fin T × Fin lg) (A : Act κ v) => bi (addrBit E dig A.1 z.1 z.2))
        fun (t : Fin T) A => bi (hasPos E A.1 t)) := by
  have r0 := Rz.zero e₁ (fun i (A : Act κ v) => rep E w A.1 i)
  have r1 := r0.step (V' := Fin d ⊕ Fin d)
    (Sum.elim (fun i A => relu (rep E w A.1 i)) fun i A => relu (rep E w A.1 i - 1))
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro (i | i)
      · exact ⟨_, 0, (Fm.proj i).mono (by norm_num), by simp, fun A => by simp⟩
      · exact ⟨_, -1, (Fm.proj i).mono (by norm_num), by
          rw [abs_neg, abs_one]; exact_mod_cast (by omega : 1 ≤ n₁), fun A => rfl⟩)
  -- rank thresholds, and the bits of the nonzero set
  have hrank : ∀ (A : Finset κ) (i : Fin d),
      ∑ i' : Fin d, (if i' < i then (1 : ℤ) else 0) * bi (decide (i' ∈ lit E A)) = rank E A i := by
    intro A i
    unfold rank; rw [card_filter]
    push_cast
    rw [← sum_filter_add_sum_filter_not univ (fun i' => i' ∈ lit E A)]
    have a1 : ∑ i' ∈ univ.filter (fun i' => ¬ i' ∈ lit E A),
        (if i' < i then (1 : ℤ) else 0) * bi (decide (i' ∈ lit E A)) = 0 :=
      sum_eq_zero fun i' h => by simp [(mem_filter.mp h).2]
    rw [a1, add_zero, filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun i' h => by simp [h]
  have r2 := r1.step (V' := (Fin d × Fin (T + 2)) ⊕ Fin d)
    (Sum.elim (fun z A => relu ((rank E A.1 z.1 : ℤ) - ((z.2 : ℕ) : ℤ) + 1))
      fun i A => bi (decide (i ∈ lit E A.1)))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega) (by
      rintro (⟨i, t⟩ | i)
      · refine ⟨fun z => ∑ x : Fin d ⊕ Fin d,
            (Sum.elim (fun i' => if i' < i then (1 : ℤ) else 0)
              (fun i' => -(if i' < i then (1 : ℤ) else 0)) x) * z x, 1 - ((t : ℕ) : ℤ),
          ⟨_, fun x => ?_, fun z => rfl⟩, ?_, fun A => ?_⟩
        · rcases x with i' | i' <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
        · have := t.2; rw [abs_le]; constructor <;> omega
        · dsimp only
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          rw [← sum_add_distrib, ← hrank A.1 i]
          have : ∀ i' : Fin d, (if i' < i then (1 : ℤ) else 0) * relu (rep E w A.1 i')
              + -(if i' < i then (1 : ℤ) else 0) * relu (rep E w A.1 i' - 1)
              = (if i' < i then (1 : ℤ) else 0) * bi (decide (i' ∈ lit E A.1)) := fun i' => by
            rw [← lit_bit hw A.1 i']; ring
          rw [sum_congr rfl fun i' _ => this i']; congr 1; ring
      · refine ⟨fun z => z (.inl i) + -1 * z (.inr i), 0, ?_, by simp, fun A => ?_⟩
        · refine ⟨fun x => Sum.elim (fun i' => if i' = i then (1 : ℤ) else 0)
            (fun i' => if i' = i then (-1 : ℤ) else 0) x, fun x => ?_, fun z => ?_⟩
          · rcases x with i' | i' <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
          · rw [Fintype.sum_sum_type]; simp [ite_mul]
        · simp only [Sum.elim_inl, Sum.elim_inr]
          rw [show relu (rep E w A.1 i) + -1 * relu (rep E w A.1 i - 1) + 0
            = relu (rep E w A.1 i) - relu (rep E w A.1 i - 1) by ring, lit_bit hw, relu_bi])
  have r3 := r2.step (V' := (Fin d × Fin (T + 1)) ⊕ Fin d)
    (Sum.elim (fun z A => bi (decide ((z.2 : ℕ) ≤ rank E A.1 z.1)))
      fun i A => bi (decide (i ∈ lit E A.1)))
    (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have : d * (T + 1) ≤ d * (T + 2) := Nat.mul_le_mul_left _ (by omega)
      omega) (by
      rintro (⟨i, t⟩ | i)
      · refine ⟨fun z => z (.inl (i, t.castSucc)) + -1 * z (.inl (i, t.succ)), 0, ?_, by simp,
          fun A => ?_⟩
        · refine ⟨fun x => (if x = .inl (i, t.castSucc) then (1 : ℤ) else 0)
            + (if x = .inl (i, t.succ) then (-1 : ℤ) else 0), fun x => ?_, fun z => ?_⟩
          · dsimp only; split_ifs <;> simp
          · simp [add_mul, sum_add_distrib, ite_mul]
        · simp only [Sum.elim_inl, Fin.val_castSucc, Fin.val_succ]
          rw [show ∀ a b : ℤ, a + -1 * b + 0 = a - b by intros; ring, ge_bit, relu_bi]
      · exact Nrn.keep _ (Sum.inr i) fun A => bi_nonneg _)
  have r4 := r3.step (V' := Fin T × Fin d) (fun z A => bi (tag E A.1 z.1 z.2))
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact w3) (by
      rintro ⟨t, i⟩
      refine ⟨fun z => z (.inr i) + z (.inl (i, t.castSucc)) + -1 * z (.inl (i, t.succ)), -1, ?_,
        by rw [abs_neg, abs_one]; exact_mod_cast (by omega : 1 ≤ n₁), fun A => ?_⟩
      · refine ⟨fun x => (if x = .inr i then (1 : ℤ) else 0)
            + (if x = .inl (i, t.castSucc) then (1 : ℤ) else 0)
            + (if x = .inl (i, t.succ) then (-1 : ℤ) else 0), fun x => ?_, fun z => ?_⟩
        · dsimp only; split_ifs <;> simp
        · simp [add_mul, sum_add_distrib, ite_mul]
      · simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_castSucc, Fin.val_succ]
        rw [show ∀ a b c : ℤ, a + b + -1 * c + -1 = a + b - c - 1 by intros; ring, tag_relu]
        unfold tag; simp)
  refine r4.step _ (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact w2) ?_
  rintro (⟨t, β⟩ | t)
  · refine ⟨fun z => ∑ i, bi (dig i β) * z (t, i), 0, (Fm.sum 1 (fun i => (t, i))
      (fun a b h => by simpa using h) _ fun i => by cases dig i β <;> simp).mono (by norm_num),
      by simp, fun A => ?_⟩
    simp only [Sum.elim_inl, add_zero, tag_sum A.1 t fun i => dig i β, relu_bi, addrBit]
  · refine ⟨fun z => ∑ i, 1 * z (t, i), 0, (Fm.sum 1 (fun i => (t, i))
      (fun a b h => by simpa using h) _ fun i => by simp).mono (by norm_num), by simp, fun A => ?_⟩
    have := tag_sum (E := E) A.1 t fun _ => true
    simp only [bi_true, and_true] at this
    simp only [Sum.elim_inr, add_zero, this, relu_bi, hasPos]
end Front

section Lookup
variable {n₁ T a b : ℕ}

/-- The key of a feature: its positions in binary. -/
def keyE (E : κ → Fin s → Fin d) (dig : Fin d → Fin (a + b) → Bool) (j : κ)
    (q : Fin (s * (a + b))) : Bool :=
  dig (E j (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2

/-- The key read from the list places `τ`. -/
def keyA (E : κ → Fin s → Fin d) (dig : Fin d → Fin (a + b) → Bool) (τ : Fin s → Fin T)
    (A : Finset κ) (q : Fin (s * (a + b))) : Bool :=
  addrBit E dig A (τ (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2

lemma addrBit_of {dig : Fin d → Fin (a + b) → Bool} {A : Finset κ} {t : ℕ} {i : Fin d}
    (h : tag E A t i = true) (β : Fin (a + b)) : addrBit E dig A t β = dig i β := by
  unfold addrBit
  by_cases hb : dig i β = true
  · rw [hb]; exact decide_eq_true ⟨i, h, hb⟩
  · rw [decide_eq_false, eq_comm]
    · simpa using hb
    · rintro ⟨i', h1, h2⟩; rw [tag_uniq A h1 h] at h2; exact hb h2

lemma key_hit (h : Good c E v w) {dig : Fin d → Fin (a + b) → Bool}
    (hd : Function.Injective dig) (A : Finset κ) (hA : A.card ≤ v) (τ : Fin s → Fin T) (j : κ) :
    ((∀ σ, hasPos E A (τ σ) = true) ∧ keyA E dig τ A = keyE E dig j) ↔ Hit E A τ j := by
  rw [hit_iff h A hA]
  constructor
  · rintro ⟨h1, h2⟩ σ
    obtain ⟨i, hi⟩ := of_decide_eq_true (h1 σ)
    have : i = E j σ := by
      apply hd; funext β
      have h3 := congrFun h2 (finProdFinEquiv (σ, β))
      simp only [keyA, keyE, Equiv.symm_apply_apply] at h3
      rw [← h3, addrBit_of hi]
    rw [← this]; exact hi
  · intro H
    refine ⟨fun σ => decide_eq_true ⟨_, H σ⟩, ?_⟩
    funext q; exact addrBit_of (H _) _

/-- Some feature is hit by `τ`. -/
def hitF (E : κ → Fin s → Fin d) (A : Finset κ) (τ : Fin s → Fin T) : Bool :=
  decide (∃ j, Hit E A τ j)
/-- The positions of its image, in binary. -/
def hitB (E : κ → Fin s → Fin d) (dig : Fin (d + 1) → Fin (a + b) → Bool) (π : Equiv.Perm κ)
    (A : Finset κ) (τ : Fin s → Fin T) (z : Fin s × Fin (a + b)) : Bool :=
  decide (∃ j, Hit E A τ j ∧ dig (out E (π j) z.1) z.2 = true)

/-- Layers 6 to 20: one lookup for the list places `τ`. -/
theorem lookupStage (h : Good c E v w) (hv : 1 ≤ v) {dig : Fin (d + 1) → Fin (a + b) → Bool}
    (hd : Function.Injective dig) (π : Equiv.Perm κ) (e₁ : Fin d ↪ Fin n₁)
    (τ : Fin s → Fin T) {R A₁ B₁ A₂ B₂ : ℕ} (hR : Fintype.card κ ≤ 2 ^ R)
    (hA : A₁ + B₁ = R) (hA' : A₂ + B₂ = R + 3)
    (w1 : d * (T + 2) + 2 * d ≤ n₁) (w2 : T * (a + b) + T ≤ n₁) (w3 : T * d ≤ n₁)
    (w4 : T + 2 ≤ n₁) (w5 : s * (a + b) + 1 ≤ n₁) (w6 : s ≤ n₁)
    (d1 : (R + 3) * (s * (a + b)) + 2 * (R + 3) + s * (a + b) + 1 ≤ n₁)
    (d2 : 2 ^ A₁ + 2 ^ B₁ + s * (a + b) + 1 ≤ n₁)
    (d3 : 2 ^ B₁ * (s * (a + b) + 3 * (R + 3)) + s * (a + b) + 1 ≤ n₁)
    (d4 : 2 ^ A₂ + 2 ^ B₂ + s * (a + b) ≤ n₁)
    (d5 : 2 ^ B₂ * (s * (a + b) + s * (a + b) + 1) + 2 * (s * (a + b)) + s * (a + b) + 1 ≤ n₁) :
    Rz e₁ (fun i (A : Act κ v) => rep E w A.1 i) 20
      (Sum.elim (fun z (A : Act κ v) => bi (hitB E dig π A.1 τ z))
        fun (_ : Unit) A => bi (hitF E A.1 τ)) := by
  classical
  have hd' : Function.Injective fun i : Fin d => dig i.castSucc := fun x y hxy =>
    Fin.castSucc_injective _ (hd hxy)
  have r5 := frontStage (v := v) (E := E) (fun i => dig i.castSucc) h.hw e₁ w1 w2 w3 w4
  have r6 := r5.step (V' := (Fin s × Fin (a + b)) ⊕ Unit)
    (Sum.elim (fun z A => bi (addrBit E (fun i => dig i.castSucc) A.1 (τ z.1) z.2))
      fun _ A => bi (decide (∀ σ, hasPos E A.1 (τ σ) = true)))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
        exact w5) (by
      rintro (⟨σ, β⟩ | _)
      · exact Nrn.keep _ (Sum.inl (τ σ, β)) fun A => bi_nonneg _
      · have hQ : (univ.image τ).card ≤ T := (card_le_univ _).trans (by simp)
        refine ⟨fun z => ∑ t, (if t ∈ univ.image τ then (1 : ℤ) else 0) * z (.inr t),
          1 - ((univ.image τ).card : ℤ),
          (Fm.sum 1 (fun t => Sum.inr t) (fun x y hxy => by simpa using hxy) _
            fun i => by split_ifs <;> simp).mono (by norm_num), by rw [abs_le]; constructor <;> omega,
          fun A => ?_⟩
        simp only [Sum.elim_inr]
        rw [all_bits_on (univ.image τ) fun t => hasPos E A.1 t]
        congr 1; exact decide_eq_decide.mpr (by simp))
  have hinj : Function.Injective (keyE E (fun i => dig i.castSucc)) := by
    intro j k e
    refine E_inj h hv fun σ => hd' (funext fun β => ?_)
    have := congrFun e (finProdFinEquiv (σ, β))
    simpa only [keyE, Equiv.symm_apply_apply] using this
  let K : Finset (Fin (s * (a + b)) → Bool) := univ.image (keyE E (fun i => dig i.castSucc))
  have hK : K.card ≤ 2 ^ R := card_image_le.trans (by rw [card_univ]; exact hR)
  let val : (Fin (s * (a + b)) → Bool) → Fin s × Fin (a + b) → Bool := fun k z =>
    if hk : ∃ j, keyE E (fun i => dig i.castSucc) j = k then dig (out E (π hk.choose) z.1) z.2 else false
  have hval : ∀ j z, val (keyE E (fun i => dig i.castSucc) j) z = dig (out E (π j) z.1) z.2 := by
    intro j z
    have hk : ∃ j', keyE E (fun i => dig i.castSucc) j' = keyE E (fun i => dig i.castSucc) j := ⟨j, rfl⟩
    simp only [val, dif_pos hk]; rw [hinj hk.choose_spec]
  have hω : Fintype.card (Fin s × Fin (a + b)) = s * (a + b) := by simp
  have r20 := dictStage hA hA' r6 K hK val (fun q => Sum.inl (finProdFinEquiv.symm q))
    (fun x y hxy => finProdFinEquiv.symm.injective (Sum.inl_injective hxy)) (Sum.inr ()) (fun A => keyA E (fun i => dig i.castSucc) τ A.1)
    (fun A => decide (∀ σ, hasPos E A.1 (τ σ) = true)) (fun q A => rfl) (fun A => rfl)
    d1 d2 d3 d4 (by rw [hω]; exact d5)
  have key : ∀ (A : Act κ v) (P : (Fin (s * (a + b)) → Bool) → Bool),
      (decide (∀ σ, hasPos E A.1 (τ σ) = true) && (decide (keyA E (fun i => dig i.castSucc) τ A.1 ∈ K)
        && P (keyA E (fun i => dig i.castSucc) τ A.1))) = decide (∃ j, Hit E A.1 τ j ∧ P (keyE E (fun i => dig i.castSucc) j) = true) := by
    intro A P
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, K, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h1, ⟨j, hj⟩, h3⟩
      exact ⟨j, (key_hit h hd' A.1 A.2 τ j).mp ⟨h1, hj.symm⟩, by rw [hj]; exact h3⟩
    · rintro ⟨j, h1, h2⟩
      obtain ⟨h3, h4⟩ := (key_hit h hd' A.1 A.2 τ j).mpr h1
      exact ⟨h3, ⟨j, h4.symm⟩, by rw [h4]; exact h2⟩
  convert r20 using 1
  funext z A
  rcases z with z | _
  · simp only [Sum.elim_inl]
    rw [key A fun k => val k z]; simp only [hval]; rfl
  · simp only [Sum.elim_inr]
    have := key A fun _ => true
    simp only [Bool.and_true, and_true] at this
    rw [this]; rfl
end Lookup

section Block
variable {n₁ n T a b : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The block network.** Depth 24, on the same neurons for input and output. -/
theorem block (h : Good c E v w) (hv : 1 ≤ v) {dig : Fin (d + 1) → Fin (a + b) → Bool}
    (hd : Function.Injective dig) (π : Equiv.Perm κ) (e₁ : Fin d ↪ Fin n₁) (e₀ : Fin d ↪ Fin n)
    (hT : v * s ≤ T) {R A₁ B₁ A₂ B₂ : ℕ} (hR : Fintype.card κ ≤ 2 ^ R)
    (hA : A₁ + B₁ = R) (hA' : A₂ + B₂ = R + 3)
    (w1 : d * (T + 2) + 2 * d ≤ n₁) (w2 : T * (a + b) + T ≤ n₁) (w3 : T * d ≤ n₁)
    (w4 : T + 2 ≤ n₁) (w5 : s * (a + b) + 1 ≤ n₁) (w6 : s ≤ n₁)
    (d1 : (R + 3) * (s * (a + b)) + 2 * (R + 3) + s * (a + b) + 1 ≤ n₁)
    (d2 : 2 ^ A₁ + 2 ^ B₁ + s * (a + b) + 1 ≤ n₁)
    (d3 : 2 ^ B₁ * (s * (a + b) + 3 * (R + 3)) + s * (a + b) + 1 ≤ n₁)
    (d4 : 2 ^ A₂ + 2 ^ B₂ + s * (a + b) ≤ n₁)
    (d5 : 2 ^ B₂ * (s * (a + b) + s * (a + b) + 1) + 2 * (s * (a + b)) + s * (a + b) + 1 ≤ n₁)
    (n1 : n₁ ≤ n) (n2 : Fintype.card (Fin s → Fin T) * n₁ ≤ n)
    (n3 : Fintype.card (Fin s → Fin T) * (s * w) * (2 ^ a + 2 ^ b) ≤ n)
    (n4 : Fintype.card (Fin s → Fin T) * (s * d) ≤ n) (n5 : a ≤ n) (n6 : b ≤ n) (n7 : w ≤ n) :
    Realized e₀ (fun i (A : Act κ v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (A.1.image π) i) := by
  classical
  have r21 := Rz.par (D := 19) e₁ e₀ (fun i (A : Act κ v) => rep E w A.1 i)
    (fun (τ : Fin s → Fin T) => (Sum.elim (fun z (A : Act κ v) => bi (hitB E dig π A.1 τ z))
        fun (_ : Unit) A => bi (hitF E A.1 τ)))
    (fun τ => lookupStage h hv hd π e₁ τ hR hA hA' w1 w2 w3 w4 w5 w6 d1 d2 d3 d4 d5) n1 n2
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
        exact w5)
  have cU : ∀ k, Fintype.card (Fin k → Bool) = 2 ^ k := fun k => by simp
  have bb : ∀ {k : ℕ} (x : Fin k → Bool), k ≤ n → |-∑ i, bi (x i)| ≤ (n : ℤ) := by
    intro k x hk
    rw [abs_neg, abs_of_nonneg (sum_nonneg fun i _ => bi_nonneg _)]
    calc ∑ i, bi (x i) ≤ ∑ _i : Fin k, (1 : ℤ) := sum_le_sum fun i _ => by cases x i <;> simp
      _ ≤ n := by simpa using hk
  let hiA : Act κ v → (Fin s → Fin T) → Fin s → Fin a → Bool := fun A τ σ β =>
    hitB E dig π A.1 τ (σ, Fin.castAdd b β)
  let loA : Act κ v → (Fin s → Fin T) → Fin s → Fin b → Bool := fun A τ σ β =>
    hitB E dig π A.1 τ (σ, Fin.natAdd a β)
  have r22 := r21.step
    (V' := ((Fin s → Fin T) × Fin s × Fin w) × ((Fin a → Bool) ⊕ (Fin b → Bool)))
    (fun z A => Sum.elim
      (fun x => if hitF E A.1 z.1.1 = true ∧ hiA A z.1.1 z.1.2.1 = x then (1 : ℤ) else 0)
      (fun x => if hitF E A.1 z.1.1 = true ∧ loA A z.1.1 z.1.2.1 = x then (1 : ℤ) else 0) z.2)
    (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, cU]
      exact n3) (by
      rintro ⟨⟨τ, σ, κ'⟩, x | x⟩
      · refine ⟨fun z => ∑ β, (if x β then 1 else -1) * z (τ, .inl (σ, Fin.castAdd b β))
            + z (τ, .inr ()), -∑ i, bi (x i),
          ((Fm.sum 1 (fun β => (τ, Sum.inl (σ, Fin.castAdd b β))) (fun p q hpq => by
            simpa using hpq) _ fun i => by split_ifs <;> simp).add (Fm.proj _)).mono (by norm_num),
          bb x n5, fun A => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← matching (hiA A τ σ) x (hitF E A.1 τ)]
        simp only [hiA, ite_mul, one_mul, neg_mul]; congr 1; ring
      · refine ⟨fun z => ∑ β, (if x β then 1 else -1) * z (τ, .inl (σ, Fin.natAdd a β))
            + z (τ, .inr ()), -∑ i, bi (x i),
          ((Fm.sum 1 (fun β => (τ, Sum.inl (σ, Fin.natAdd a β))) (fun p q hpq => by
            simpa using hpq) _ fun i => by split_ifs <;> simp).add (Fm.proj _)).mono (by norm_num),
          bb x n6, fun A => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← matching (loA A τ σ) x (hitF E A.1 τ)]
        simp only [loA, ite_mul, one_mul, neg_mul]; congr 1; ring)
  -- writing a position
  have hpos : ∀ (A : Act κ v) (τ : Fin s → Fin T) (σ : Fin s) (i : Fin d),
      ((hitF E A.1 τ = true ∧ hiA A τ σ = fun β => dig i.castSucc (Fin.castAdd b β)) ∧
        (hitF E A.1 τ = true ∧ loA A τ σ = fun β => dig i.castSucc (Fin.natAdd a β)))
      ↔ ∃ j, Hit E A.1 τ j ∧ out E (π j) σ = i.castSucc := by
    intro A τ σ i
    have hb : ∀ j, Hit E A.1 τ j → ∀ β, hitB E dig π A.1 τ (σ, β) = dig (out E (π j) σ) β := by
      intro j hj β
      unfold hitB
      by_cases hx : dig (out E (π j) σ) β = true
      · rw [hx]; exact decide_eq_true ⟨j, hj, hx⟩
      · rw [decide_eq_false, eq_comm]
        · simpa using hx
        · rintro ⟨k, hk, hk'⟩; rw [hit_uniq h hv A.1 hk hj] at hk'; exact hx hk'
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      obtain ⟨j, hj⟩ := of_decide_eq_true h1
      refine ⟨j, hj, hd (funext fun β => ?_)⟩
      rw [← hb j hj β]
      refine Fin.addCases (fun β => ?_) (fun β => ?_) β
      · exact congrFun h2 β
      · exact congrFun h3 β
    · rintro ⟨j, hj, he⟩
      rw [← he]
      have h1 : hitF E A.1 τ = true := decide_eq_true ⟨j, hj⟩
      exact ⟨⟨h1, funext fun β => hb j hj _⟩, h1, funext fun β => hb j hj _⟩
  have r23 := r22.step (V' := (Fin s → Fin T) × Fin s × Fin d)
    (fun z A => (w : ℤ) * bi (decide (∃ j, Hit E A.1 z.1 j ∧ out E (π j) z.2.1 = z.2.2.castSucc)))
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact n4) (by
      rintro ⟨τ, σ, i⟩
      refine ⟨fun z => ∑ κ' : Fin w, 1 * z ((τ, σ, κ'), .inl fun β => dig i.castSucc (Fin.castAdd b β))
          + ∑ κ' : Fin w, 1 * z ((τ, σ, κ'), .inr fun β => dig i.castSucc (Fin.natAdd a β)), -(w : ℤ),
        ((Fm.sum 1 (fun κ' => ((τ, σ, κ'), Sum.inl fun β => dig i.castSucc (Fin.castAdd b β)))
          (fun p q hpq => by simpa using hpq) _ fun i => by simp).add
         (Fm.sum 1 (fun κ' => ((τ, σ, κ'), Sum.inr fun β => dig i.castSucc (Fin.natAdd a β)))
          (fun p q hpq => by simpa using hpq) _ fun i => by simp)).mono (by norm_num),
        by rw [abs_neg, Nat.abs_cast]; exact_mod_cast n7, fun A => ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, one_mul]
      have hw0 : (0 : ℤ) ≤ w := Nat.cast_nonneg w
      have hp : decide ((hitF E A.1 τ = true ∧ hiA A τ σ = fun β => dig i.castSucc (Fin.castAdd b β)) ∧
          (hitF E A.1 τ = true ∧ loA A τ σ = fun β => dig i.castSucc (Fin.natAdd a β)))
          = decide (∃ j, Hit E A.1 τ j ∧ out E (π j) σ = i.castSucc) := decide_eq_decide.mpr (hpos A τ σ i)
      rw [← hp]
      by_cases p1 : hitF E A.1 τ = true
      · by_cases p2 : hiA A τ σ = fun β => dig i.castSucc (Fin.castAdd b β)
        · by_cases p3 : loA A τ σ = fun β => dig i.castSucc (Fin.natAdd a β)
          · simp [p1, p2, p3, relu]
          · simp [p1, p2, p3, relu]
        · by_cases p3 : loA A τ σ = fun β => dig i.castSucc (Fin.natAdd a β)
          · simp [p1, p2, p3, relu]
          · simp [p1, p2, p3, relu]
      · simp [p1, relu])
  refine r23.finish (V' := Fin d) _ e₀ fun i => ?_
  refine ⟨fun z => ∑ x : (Fin s → Fin T) × Fin s, 1 * z (x.1, x.2, i), 0,
    (Fm.sum 1 (fun x : (Fin s → Fin T) × Fin s => (x.1, x.2, i)) (fun p q hpq => by
      simp only [Prod.mk.injEq, and_true] at hpq; exact Prod.ext hpq.1 hpq.2) _
      fun i => by simp).mono (by norm_num), by simp, fun A => ?_⟩
  simp only [one_mul, add_zero]
  rw [rep_out h hv π A.1 ((card_lit A.1 A.2).trans hT) i, relu_of (rep_nonneg _ _)]
end Block

end SuperGap.Edge
