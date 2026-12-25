import SuperGap.EdgeLimit
open Finset
namespace SuperGap.Edge
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Theorem G: stacking AND gates, part 1: the block network

A layer computes, for each output feature `j` in a set `dom`, the AND of the `r` input features
`S j 0, ..., S j (r-1)` (repetitions allowed, so an output can also copy one input). Different outputs
have different input lists. `gblock`: a network of depth 24 maps `rep E w A` to `rep E w (gate L A)`.
-/

/-- A layer of AND gates of fan-in at most `r`. -/
structure Layer (κ : Type) (r : ℕ) where
  dom : Finset κ
  S : κ → Fin r → κ
  inj : ∀ j ∈ dom, ∀ k ∈ dom, S j = S k → j = k

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d s r : ℕ}
variable {c : κ → Fin d → Bool} {E : κ → Fin s → Fin d} {v w : ℕ}

/-- The features computed by the layer from the active set `A`. -/
def gate (L : Layer κ r) (A : Finset κ) : Finset κ := L.dom.filter fun j => ∀ i, L.S j i ∈ A

/-- The key of an output: all positions of all its inputs, in order. -/
def KE (E : κ → Fin s → Fin d) (L : Layer κ r) (j : κ) (q : Fin (r * s)) : Fin d :=
  E (L.S j (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2

/-- The same format with every position list repeated `r` times. -/
def XE (r : ℕ) (E : κ → Fin s → Fin d) (j : κ) (q : Fin (r * s)) : Fin d := E j (finProdFinEquiv.symm q).2

lemma image_XE (hr : 1 ≤ r) (j : κ) : univ.image (XE r E j) = univ.image (E j) := by
  ext i; simp only [mem_image, mem_univ, true_and, XE]
  constructor
  · rintro ⟨q, h⟩; exact ⟨_, h⟩
  · rintro ⟨σ, h⟩; exact ⟨finProdFinEquiv (⟨0, hr⟩, σ), by simpa using h⟩

lemma rep_XE (hr : 1 ≤ r) (A : Finset κ) (i : Fin d) : rep (XE r E) w A i = rep E w A i := by
  unfold rep; simp_rw [image_XE hr]

/-- The list places `τ` hold the key of the gate `j`. -/
def GHit (E : κ → Fin s → Fin d) (L : Layer κ r) (A : Finset κ) {T : ℕ} (τ : Fin (r * s) → Fin T) (j : κ) :
    Prop := j ∈ L.dom ∧ ∀ q, tag E A (τ q) (KE E L j q) = true

instance (L : Layer κ r) (A : Finset κ) {T : ℕ} (τ : Fin (r * s) → Fin T) (j : κ) :
    Decidable (GHit E L A τ j) := by unfold GHit; infer_instance

lemma KE_inj (h : Good c E v w) (hv : 1 ≤ v) (L : Layer κ r) {j k : κ} (hj : j ∈ L.dom) (hk : k ∈ L.dom)
    (e : ∀ q, KE E L j q = KE E L k q) : j = k := by
  refine L.inj j hj k hk (funext fun i => E_inj h hv fun σ => ?_)
  simpa [KE] using e (finProdFinEquiv (i, σ))

lemma ghit_uniq (h : Good c E v w) (hv : 1 ≤ v) (L : Layer κ r) (A : Finset κ) {T : ℕ}
    {τ : Fin (r * s) → Fin T} {j k : κ} (hj : GHit E L A τ j) (hk : GHit E L A τ k) : j = k :=
  KE_inj h hv L hj.1 hk.1 fun q => tag_uniq A (hj.2 q) (hk.2 q)

lemma ghit_gate (h : Good c E v w) (L : Layer κ r) (A : Finset κ) (hA : A.card ≤ v) {T : ℕ}
    {τ : Fin (r * s) → Fin T} {j : κ} (hj : GHit E L A τ j) : j ∈ gate L A := by
  refine mem_filter.mpr ⟨hj.1, fun i => h.key A hA _ fun σ => ?_⟩
  have := hj.2 (finProdFinEquiv (i, σ))
  simp only [KE, tag, Equiv.symm_apply_apply, decide_eq_true_eq] at this; exact this.1

lemma ghit_count (L : Layer κ r) (A : Finset κ) {T : ℕ} (hT : (lit E A).card ≤ T) {j : κ}
    (hj : j ∈ gate L A) : ∑ τ : Fin (r * s) → Fin T, (if GHit E L A τ j then (1 : ℤ) else 0) = 1 := by
  obtain ⟨hd, hS⟩ := mem_filter.mp hj
  have hl : ∀ q, KE E L j q ∈ lit E A := fun q => mem_lit_self (hS _) _
  let τ₀ : Fin (r * s) → Fin T := fun q => ⟨rank E A (KE E L j q), (rank_lt A (hl q)).trans_le hT⟩
  rw [sum_eq_single τ₀]
  · rw [if_pos ⟨hd, fun q => by simp [tag, hl q, τ₀]⟩]
  · intro τ _ hne; rw [if_neg]
    rintro ⟨-, h2⟩; apply hne; funext q; apply Fin.ext
    have := h2 q; simp only [tag, decide_eq_true_eq] at this; exact this.2.symm
  · simp

theorem grep_out (hr : 1 ≤ r) (h : Good c E v w) (hv : 1 ≤ v) (L : Layer κ r) (A : Finset κ)
    (hA : A.card ≤ v) {T : ℕ} (hT : (lit E A).card ≤ T) (i : Fin d) :
    ∑ z : (Fin (r * s) → Fin T) × Fin (r * s),
        (w : ℤ) * bi (decide (∃ j, GHit E L A z.1 j ∧ out (XE r E) j z.2 = i.castSucc))
      = rep E w (gate L A) i := by
  have h1 : ∀ z : (Fin (r * s) → Fin T) × Fin (r * s),
      bi (decide (∃ j, GHit E L A z.1 j ∧ out (XE r E) j z.2 = i.castSucc))
      = ∑ j ∈ gate L A, (if GHit E L A z.1 j then (1 : ℤ) else 0) *
          (if out (XE r E) j z.2 = i.castSucc then 1 else 0) := by
    rintro ⟨τ, σ⟩
    by_cases hj : ∃ j, GHit E L A τ j
    · obtain ⟨j, hj⟩ := hj
      rw [sum_eq_single j]
      · rw [if_pos hj, one_mul]
        by_cases he : out (XE r E) j σ = i.castSucc
        · rw [if_pos he, decide_eq_true ⟨j, hj, he⟩]; rfl
        · rw [if_neg he, decide_eq_false]
          · rfl
          · rintro ⟨k, hk, hk'⟩; rw [ghit_uniq h hv L A hk hj] at hk'; exact he hk'
      · intro k _ hne; rw [if_neg fun hk => hne (ghit_uniq h hv L A hk hj), zero_mul]
      · intro hn; exact absurd (ghit_gate h L A hA hj) hn
    · rw [decide_eq_false (by rintro ⟨j, hh, -⟩; exact hj ⟨j, hh⟩)]
      push_neg at hj
      exact (sum_eq_zero fun j _ => by rw [if_neg (hj j), zero_mul]).symm
  rw [← mul_sum, ← rep_XE hr]; unfold rep; congr 1
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [Fintype.sum_prod_type, sum_congr rfl fun τ _ => (mul_sum univ
    (fun σ => if out (XE r E) j σ = i.castSucc then (1 : ℤ) else 0)
      (if GHit E L A τ j then (1 : ℤ) else 0)).symm,
    ← sum_mul, ghit_count L A hT hj, one_mul, out_sum]

section Lookup
variable {n₁ T a b : ℕ}

/-- The key of a feature: its positions in binary. -/
def gkeyE (E : κ → Fin s → Fin d) (L : Layer κ r) (dig : Fin d → Fin (a + b) → Bool) (j : κ)
    (q : Fin ((r * s) * (a + b))) : Bool :=
  dig (KE E L j (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2

/-- The key read from the list places `τ`. -/
def gkeyA (E : κ → Fin s → Fin d) (dig : Fin d → Fin (a + b) → Bool) (τ : Fin (r * s) → Fin T)
    (A : Finset κ) (q : Fin ((r * s) * (a + b))) : Bool :=
  addrBit E dig A (τ (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2

lemma gkey_hit (L : Layer κ r) {dig : Fin d → Fin (a + b) → Bool}
    (hd : Function.Injective dig) (A : Finset κ) (τ : Fin (r * s) → Fin T) {j : κ} (hj : j ∈ L.dom) :
    ((∀ q, hasPos E A (τ q) = true) ∧ gkeyA E dig τ A = gkeyE E L dig j) ↔ GHit E L A τ j := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hj, fun q => ?_⟩
    obtain ⟨i, hi⟩ := of_decide_eq_true (h1 q)
    have : i = KE E L j q := by
      apply hd; funext β
      have h3 := congrFun h2 (finProdFinEquiv (q, β))
      simp only [gkeyA, gkeyE, Equiv.symm_apply_apply] at h3
      rw [← h3, addrBit_of hi]
    rw [← this]; exact hi
  · rintro ⟨-, H⟩
    refine ⟨fun q => decide_eq_true ⟨_, H q⟩, ?_⟩
    funext q; exact addrBit_of (H _) _

/-- Some feature is hit by `τ`. -/
def ghitF (E : κ → Fin s → Fin d) (L : Layer κ r) (A : Finset κ) (τ : Fin (r * s) → Fin T) : Bool :=
  decide (∃ j, GHit E L A τ j)
/-- The positions of its image, in binary. -/
def ghitB (E : κ → Fin s → Fin d) (L : Layer κ r) (dig : Fin (d + 1) → Fin (a + b) → Bool)
    (A : Finset κ) (τ : Fin (r * s) → Fin T) (z : Fin (r * s) × Fin (a + b)) : Bool :=
  decide (∃ j, GHit E L A τ j ∧ dig (out (XE r E) j z.1) z.2 = true)

/-- Layers 6 to 20: one lookup for the list places `τ`. -/
theorem glookupStage (h : Good c E v w) (hv : 1 ≤ v) {dig : Fin (d + 1) → Fin (a + b) → Bool}
    (hd : Function.Injective dig) (L : Layer κ r) (e₁ : Fin d ↪ Fin n₁)
    (τ : Fin (r * s) → Fin T) {R A₁ B₁ A₂ B₂ : ℕ} (hR : Fintype.card κ ≤ 2 ^ R)
    (hA : A₁ + B₁ = R) (hA' : A₂ + B₂ = R + 3)
    (w1 : d * (T + 2) + 2 * d ≤ n₁) (w2 : T * (a + b) + T ≤ n₁) (w3 : T * d ≤ n₁)
    (w4 : T + 2 ≤ n₁) (w5 : (r * s) * (a + b) + 1 ≤ n₁) (w6 : r * s ≤ n₁)
    (d1 : (R + 3) * ((r * s) * (a + b)) + 2 * (R + 3) + (r * s) * (a + b) + 1 ≤ n₁)
    (d2 : 2 ^ A₁ + 2 ^ B₁ + (r * s) * (a + b) + 1 ≤ n₁)
    (d3 : 2 ^ B₁ * ((r * s) * (a + b) + 3 * (R + 3)) + (r * s) * (a + b) + 1 ≤ n₁)
    (d4 : 2 ^ A₂ + 2 ^ B₂ + (r * s) * (a + b) ≤ n₁)
    (d5 : 2 ^ B₂ * ((r * s) * (a + b) + (r * s) * (a + b) + 1) + 2 * ((r * s) * (a + b)) + (r * s) * (a + b) + 1 ≤ n₁) :
    Rz e₁ (fun i (A : Act κ v) => rep E w A.1 i) 20
      (Sum.elim (fun z (A : Act κ v) => bi (ghitB E L dig A.1 τ z))
        fun (_ : Unit) A => bi (ghitF E L A.1 τ)) := by
  classical
  have hd' : Function.Injective fun i : Fin d => dig i.castSucc := fun x y hxy =>
    Fin.castSucc_injective _ (hd hxy)
  have r5 := frontStage (v := v) (E := E) (fun i => dig i.castSucc) h.hw e₁ w1 w2 w3 w4
  have r6 := r5.step (V' := (Fin (r * s) × Fin (a + b)) ⊕ Unit)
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
  have hinj : ∀ j ∈ L.dom, ∀ k ∈ L.dom, gkeyE E L (fun i => dig i.castSucc) j
      = gkeyE E L (fun i => dig i.castSucc) k → j = k := by
    intro j hj k hk e
    refine KE_inj h hv L hj hk fun q => hd' (funext fun β => ?_)
    have := congrFun e (finProdFinEquiv (q, β))
    simpa only [gkeyE, Equiv.symm_apply_apply] using this
  let K : Finset (Fin ((r * s) * (a + b)) → Bool) := L.dom.image (gkeyE E L (fun i => dig i.castSucc))
  have hK : K.card ≤ 2 ^ R := card_image_le.trans ((card_le_univ _).trans hR)
  let val : (Fin ((r * s) * (a + b)) → Bool) → Fin (r * s) × Fin (a + b) → Bool := fun k z =>
    if hk : ∃ j ∈ L.dom, gkeyE E L (fun i => dig i.castSucc) j = k then
      dig (out (XE r E) hk.choose z.1) z.2 else false
  have hval : ∀ j ∈ L.dom, ∀ z, val (gkeyE E L (fun i => dig i.castSucc) j) z
      = dig (out (XE r E) j z.1) z.2 := by
    intro j hj z
    have hk : ∃ j' ∈ L.dom, gkeyE E L (fun i => dig i.castSucc) j' = gkeyE E L (fun i => dig i.castSucc) j :=
      ⟨j, hj, rfl⟩
    simp only [val, dif_pos hk]; rw [hinj _ hk.choose_spec.1 j hj hk.choose_spec.2]
  have hω : Fintype.card (Fin (r * s) × Fin (a + b)) = (r * s) * (a + b) := by simp
  have r20 := dictStage hA hA' r6 K hK val (fun q => Sum.inl (finProdFinEquiv.symm q))
    (fun x y hxy => finProdFinEquiv.symm.injective (Sum.inl_injective hxy)) (Sum.inr ()) (fun A => gkeyA E (fun i => dig i.castSucc) τ A.1)
    (fun A => decide (∀ σ, hasPos E A.1 (τ σ) = true)) (fun q A => rfl) (fun A => rfl)
    d1 d2 d3 d4 (by rw [hω]; exact d5)
  have key : ∀ (A : Act κ v) (P : (Fin ((r * s) * (a + b)) → Bool) → Bool),
      (decide (∀ σ, hasPos E A.1 (τ σ) = true) && (decide (gkeyA E (fun i => dig i.castSucc) τ A.1 ∈ K)
        && P (gkeyA E (fun i => dig i.castSucc) τ A.1))) = decide (∃ j, GHit E L A.1 τ j ∧ P (gkeyE E L (fun i => dig i.castSucc) j) = true) := by
    intro A P
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, K, mem_image]
    constructor
    · rintro ⟨h1, ⟨j, hjd, hj⟩, h3⟩
      exact ⟨j, (gkey_hit L hd' A.1 τ hjd).mp ⟨h1, hj.symm⟩, by rw [hj]; exact h3⟩
    · rintro ⟨j, h1, h2⟩
      obtain ⟨h3, h4⟩ := (gkey_hit L hd' A.1 τ h1.1).mpr h1
      exact ⟨h3, ⟨j, h1.1, h4.symm⟩, by rw [h4]; exact h2⟩
  convert r20 using 1
  funext z A
  rcases z with z | _
  · simp only [Sum.elim_inl]
    rw [key A fun k => val k z]; unfold ghitB; congr 1
    exact decide_eq_decide.mpr (exists_congr fun j => and_congr_right fun hj => by rw [hval j hj.1])
  · simp only [Sum.elim_inr]
    have := key A fun _ => true
    simp only [Bool.and_true, and_true] at this
    rw [this]; rfl
end Lookup

section Block
variable {n₁ n T a b : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The block network.** Depth 24, on the same neurons for input and output. -/
theorem gblock (hr : 1 ≤ r) (h : Good c E v w) (hv : 1 ≤ v) {dig : Fin (d + 1) → Fin (a + b) → Bool}
    (hd : Function.Injective dig) (L : Layer κ r) (e₁ : Fin d ↪ Fin n₁) (e₀ : Fin d ↪ Fin n)
    (hT : v * s ≤ T) {R A₁ B₁ A₂ B₂ : ℕ} (hR : Fintype.card κ ≤ 2 ^ R)
    (hA : A₁ + B₁ = R) (hA' : A₂ + B₂ = R + 3)
    (w1 : d * (T + 2) + 2 * d ≤ n₁) (w2 : T * (a + b) + T ≤ n₁) (w3 : T * d ≤ n₁)
    (w4 : T + 2 ≤ n₁) (w5 : (r * s) * (a + b) + 1 ≤ n₁) (w6 : r * s ≤ n₁)
    (d1 : (R + 3) * ((r * s) * (a + b)) + 2 * (R + 3) + (r * s) * (a + b) + 1 ≤ n₁)
    (d2 : 2 ^ A₁ + 2 ^ B₁ + (r * s) * (a + b) + 1 ≤ n₁)
    (d3 : 2 ^ B₁ * ((r * s) * (a + b) + 3 * (R + 3)) + (r * s) * (a + b) + 1 ≤ n₁)
    (d4 : 2 ^ A₂ + 2 ^ B₂ + (r * s) * (a + b) ≤ n₁)
    (d5 : 2 ^ B₂ * ((r * s) * (a + b) + (r * s) * (a + b) + 1) + 2 * ((r * s) * (a + b)) + (r * s) * (a + b) + 1 ≤ n₁)
    (n1 : n₁ ≤ n) (n2 : Fintype.card (Fin (r * s) → Fin T) * n₁ ≤ n)
    (n3 : Fintype.card (Fin (r * s) → Fin T) * ((r * s) * w) * (2 ^ a + 2 ^ b) ≤ n)
    (n4 : Fintype.card (Fin (r * s) → Fin T) * ((r * s) * d) ≤ n) (n5 : a ≤ n) (n6 : b ≤ n) (n7 : w ≤ n) :
    Realized e₀ (fun i (A : Act κ v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (gate L A.1) i) := by
  classical
  have r21 := Rz.par (D := 19) e₁ e₀ (fun i (A : Act κ v) => rep E w A.1 i)
    (fun (τ : Fin (r * s) → Fin T) => (Sum.elim (fun z (A : Act κ v) => bi (ghitB E L dig A.1 τ z))
        fun (_ : Unit) A => bi (ghitF E L A.1 τ)))
    (fun τ => glookupStage h hv hd L e₁ τ hR hA hA' w1 w2 w3 w4 w5 w6 d1 d2 d3 d4 d5) n1 n2
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
        exact w5)
  have cU : ∀ k, Fintype.card (Fin k → Bool) = 2 ^ k := fun k => by simp
  have bb : ∀ {k : ℕ} (x : Fin k → Bool), k ≤ n → |-∑ i, bi (x i)| ≤ (n : ℤ) := by
    intro k x hk
    rw [abs_neg, abs_of_nonneg (sum_nonneg fun i _ => bi_nonneg _)]
    calc ∑ i, bi (x i) ≤ ∑ _i : Fin k, (1 : ℤ) := sum_le_sum fun i _ => by cases x i <;> simp
      _ ≤ n := by simpa using hk
  let hiA : Act κ v → (Fin (r * s) → Fin T) → Fin (r * s) → Fin a → Bool := fun A τ σ β =>
    ghitB E L dig A.1 τ (σ, Fin.castAdd b β)
  let loA : Act κ v → (Fin (r * s) → Fin T) → Fin (r * s) → Fin b → Bool := fun A τ σ β =>
    ghitB E L dig A.1 τ (σ, Fin.natAdd a β)
  have r22 := r21.step
    (V' := ((Fin (r * s) → Fin T) × Fin (r * s) × Fin w) × ((Fin a → Bool) ⊕ (Fin b → Bool)))
    (fun z A => Sum.elim
      (fun x => if ghitF E L A.1 z.1.1 = true ∧ hiA A z.1.1 z.1.2.1 = x then (1 : ℤ) else 0)
      (fun x => if ghitF E L A.1 z.1.1 = true ∧ loA A z.1.1 z.1.2.1 = x then (1 : ℤ) else 0) z.2)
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
        rw [← matching (hiA A τ σ) x (ghitF E L A.1 τ)]
        simp only [hiA, ite_mul, one_mul, neg_mul]; congr 1; ring
      · refine ⟨fun z => ∑ β, (if x β then 1 else -1) * z (τ, .inl (σ, Fin.natAdd a β))
            + z (τ, .inr ()), -∑ i, bi (x i),
          ((Fm.sum 1 (fun β => (τ, Sum.inl (σ, Fin.natAdd a β))) (fun p q hpq => by
            simpa using hpq) _ fun i => by split_ifs <;> simp).add (Fm.proj _)).mono (by norm_num),
          bb x n6, fun A => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← matching (loA A τ σ) x (ghitF E L A.1 τ)]
        simp only [loA, ite_mul, one_mul, neg_mul]; congr 1; ring)
  -- writing a position
  have hpos : ∀ (A : Act κ v) (τ : Fin (r * s) → Fin T) (σ : Fin (r * s)) (i : Fin d),
      ((ghitF E L A.1 τ = true ∧ hiA A τ σ = fun β => dig i.castSucc (Fin.castAdd b β)) ∧
        (ghitF E L A.1 τ = true ∧ loA A τ σ = fun β => dig i.castSucc (Fin.natAdd a β)))
      ↔ ∃ j, GHit E L A.1 τ j ∧ out (XE r E) j σ = i.castSucc := by
    intro A τ σ i
    have hb : ∀ j, GHit E L A.1 τ j → ∀ β, ghitB E L dig A.1 τ (σ, β) = dig (out (XE r E) j σ) β := by
      intro j hj β
      unfold ghitB
      by_cases hx : dig (out (XE r E) j σ) β = true
      · rw [hx]; exact decide_eq_true ⟨j, hj, hx⟩
      · rw [decide_eq_false, eq_comm]
        · simpa using hx
        · rintro ⟨k, hk, hk'⟩; rw [ghit_uniq h hv L A.1 hk hj] at hk'; exact hx hk'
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
      have h1 : ghitF E L A.1 τ = true := decide_eq_true ⟨j, hj⟩
      exact ⟨⟨h1, funext fun β => hb j hj _⟩, h1, funext fun β => hb j hj _⟩
  have r23 := r22.step (V' := (Fin (r * s) → Fin T) × Fin (r * s) × Fin d)
    (fun z A => (w : ℤ) * bi (decide (∃ j, GHit E L A.1 z.1 j ∧ out (XE r E) j z.2.1 = z.2.2.castSucc)))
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
      have hp : decide ((ghitF E L A.1 τ = true ∧ hiA A τ σ = fun β => dig i.castSucc (Fin.castAdd b β)) ∧
          (ghitF E L A.1 τ = true ∧ loA A τ σ = fun β => dig i.castSucc (Fin.natAdd a β)))
          = decide (∃ j, GHit E L A.1 τ j ∧ out (XE r E) j σ = i.castSucc) := decide_eq_decide.mpr (hpos A τ σ i)
      rw [← hp]
      by_cases p1 : ghitF E L A.1 τ = true
      · by_cases p2 : hiA A τ σ = fun β => dig i.castSucc (Fin.castAdd b β)
        · by_cases p3 : loA A τ σ = fun β => dig i.castSucc (Fin.natAdd a β)
          · simp [p1, p2, p3, relu]
          · simp [p1, p2, p3, relu]
        · by_cases p3 : loA A τ σ = fun β => dig i.castSucc (Fin.natAdd a β)
          · simp [p1, p2, p3, relu]
          · simp [p1, p2, p3, relu]
      · simp [p1, relu])
  refine r23.finish (V' := Fin d) _ e₀ fun i => ?_
  refine ⟨fun z => ∑ x : (Fin (r * s) → Fin T) × Fin (r * s), 1 * z (x.1, x.2, i), 0,
    (Fm.sum 1 (fun x : (Fin (r * s) → Fin T) × Fin (r * s) => (x.1, x.2, i)) (fun p q hpq => by
      simp only [Prod.mk.injEq, and_true] at hpq; exact Prod.ext hpq.1 hpq.2) _
      fun i => by simp).mono (by norm_num), by simp, fun A => ?_⟩
  simp only [one_mul, add_zero]
  rw [grep_out hr h hv L A.1 A.2 ((card_lit A.1 A.2).trans hT) i, relu_of (rep_nonneg _ _)]
/-- The block with a name `k` for the key length `r * s`. -/
theorem gblock_k {k : ℕ} (hk : r * s = k) (hr : 1 ≤ r) (h : Good c E v w) (hv : 1 ≤ v) {dig : Fin (d + 1) → Fin (a + b) → Bool}
    (hd : Function.Injective dig) (L : Layer κ r) (e₁ : Fin d ↪ Fin n₁) (e₀ : Fin d ↪ Fin n)
    (hT : v * s ≤ T) {R A₁ B₁ A₂ B₂ : ℕ} (hR : Fintype.card κ ≤ 2 ^ R)
    (hA : A₁ + B₁ = R) (hA' : A₂ + B₂ = R + 3)
    (w1 : d * (T + 2) + 2 * d ≤ n₁) (w2 : T * (a + b) + T ≤ n₁) (w3 : T * d ≤ n₁)
    (w4 : T + 2 ≤ n₁) (w5 : k * (a + b) + 1 ≤ n₁) (w6 : k ≤ n₁)
    (d1 : (R + 3) * (k * (a + b)) + 2 * (R + 3) + k * (a + b) + 1 ≤ n₁)
    (d2 : 2 ^ A₁ + 2 ^ B₁ + k * (a + b) + 1 ≤ n₁)
    (d3 : 2 ^ B₁ * (k * (a + b) + 3 * (R + 3)) + k * (a + b) + 1 ≤ n₁)
    (d4 : 2 ^ A₂ + 2 ^ B₂ + k * (a + b) ≤ n₁)
    (d5 : 2 ^ B₂ * (k * (a + b) + k * (a + b) + 1) + 2 * (k * (a + b)) + k * (a + b) + 1 ≤ n₁)
    (n1 : n₁ ≤ n) (n2 : Fintype.card (Fin k → Fin T) * n₁ ≤ n)
    (n3 : Fintype.card (Fin k → Fin T) * (k * w) * (2 ^ a + 2 ^ b) ≤ n)
    (n4 : Fintype.card (Fin k → Fin T) * (k * d) ≤ n) (n5 : a ≤ n) (n6 : b ≤ n) (n7 : w ≤ n) :
    Realized e₀ (fun i (A : Act κ v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (gate L A.1) i) := by
  subst hk
  exact gblock hr h hv hd L e₁ e₀ hT hR hA hA' w1 w2 w3 w4 w5 w6 d1 d2 d3 d4 d5 n1 n2 n3 n4 n5 n6 n7

end Block

end SuperGap.Edge
