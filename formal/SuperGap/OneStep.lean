import SuperGap.OneProb
/-!
# One step: one layer of ReLU units, then a fixed linear map

The state of a set `A` of features is the *sum* of their vectors. It does not depend on any order or slot.
-/
open Finset
noncomputable section
namespace SuperGap.One
variable {m C P : ℕ}

/-- The rectified linear unit. -/
def relu (z : ℝ) : ℝ := max z 0

/-- One layer of ReLU units with weights `W` and biases `c`, followed by the linear map `R`. -/
def layerOut {I U : Type*} [Fintype I] [Fintype U] (R : I → U → ℝ) (W : U → I → ℝ) (c : U → ℝ) (x : I → ℝ) : I → ℝ :=
  fun p => ∑ u, R p u * relu (∑ q, W u q * x q + c u)

/-- The vector of feature `j`: a one in each block. -/
def vec (K : Fin C → Fin m → Fin P) (j : Fin m) (p : Fin C × Fin P) : ℝ := if K p.1 j = p.2 then 1 else 0

/-- The state of a set of features. -/
def st (K : Fin C → Fin m → Fin P) (A : Finset (Fin m)) (p : Fin C × Fin P) : ℝ := ∑ j ∈ A, vec K j p

lemma st_eq (K : Fin C → Fin m → Fin P) (A : Finset (Fin m)) (p : Fin C × Fin P) : st K A p = deg K A p := by
  unfold st vec deg
  rw [card_filter]; push_cast; rfl

lemma sum_vec (K : Fin C → Fin m → Fin P) (w : Fin C × Fin P → ℝ) (j : Fin m) : ∑ p, w p * vec K j p = val K w j := by
  rw [val, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  simp [vec]

lemma sum_st (K : Fin C → Fin m → Fin P) (w : Fin C × Fin P → ℝ) (A : Finset (Fin m)) : ∑ p, w p * st K A p = ∑ j ∈ A, val K w j := by
  simp only [st, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_vec K w j

/-- An error `e` that moves no certificate for a set of at most `t` features by more than `β`. -/
def Harmless (t : ℕ) (β : ℝ) (e : Fin C × Fin P → ℝ) : Prop :=
  ∀ w : Fin C × Fin P → ℝ, (∀ p, |w p| ≤ 2 / C) → ∑ p, |w p| ≤ 4 * t → |∑ p, w p * e p| ≤ β

lemma harmless_of_le {t : ℕ} {β ε : ℝ} (hε : 0 ≤ ε) (h : 4 * (t : ℝ) * ε ≤ β) {e : Fin C × Fin P → ℝ} (he : ∀ p, |e p| ≤ ε) : Harmless t β e := by
  intro w _ hw
  calc _ ≤ ∑ p, |w p * e p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, |w p| * ε := sum_le_sum fun p _ => by rw [abs_mul]; gcongr; exact he p
    _ = (∑ p, |w p|) * ε := by rw [sum_mul]
    _ ≤ 4 * t * ε := by gcongr
    _ ≤ β := h

/-- `x` is the state of `A`, up to a harmless error and further errors of total size `a`. -/
def Near (K : Fin C → Fin m → Fin P) (A : Finset (Fin m)) (a : ℝ) (t : ℕ) (β : ℝ) (x : Fin C × Fin P → ℝ) : Prop :=
  ∃ e : Fin C × Fin P → ℝ, Harmless t β e ∧ ∑ p, |x p - st K A p - e p| ≤ a

/-- What a certificate is. -/
structure Cert (K : Fin C → Fin m → Fin P) (q : ℕ) (X : Finset (Fin m)) (w : Fin C × Fin P → ℝ) : Prop where
  small : ∀ p, |w p| ≤ 2 / C
  total : ∑ p, |w p| ≤ 4 * X.card
  one : ∀ j ∈ X, val K w j = 1
  zero : ∀ j ∉ X, |val K w j| ≤ 2 / q

/-- A certificate counts the active members of `X`, up to a small error. -/
lemma Cert.count {K : Fin C → Fin m → Fin P} {q v t : ℕ} {X A : Finset (Fin m)} {w x : Fin C × Fin P → ℝ} {a β : ℝ} (h : Cert K q X w)
    (hA : A.card ≤ v) (hX : X.card ≤ t) (hx : Near K A a t β x) :
    |∑ p, w p * x p - ((A ∩ X).card : ℝ)| ≤ v * (2 / q) + 2 / C * a + β := by
  obtain ⟨e, he, ha⟩ := hx
  have e1 : ∑ p, w p * x p - ((A ∩ X).card : ℝ) = ∑ j ∈ A \ X, val K w j + ∑ p, w p * (x p - st K A p - e p) + ∑ p, w p * e p := by
    have h1 : ∑ p, w p * st K A p = (A ∩ X).card + ∑ j ∈ A \ X, val K w j := by
      rw [sum_st, ← sum_inter_add_sum_sdiff A X, sum_congr rfl fun j hj => h.one j (mem_inter.mp hj).2]; simp
    have h2 : ∑ p, w p * x p = ∑ p, w p * st K A p + ∑ p, w p * (x p - st K A p - e p) + ∑ p, w p * e p := by
      rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring
    rw [h2, h1]; ring
  have hq0 : (0 : ℝ) ≤ 2 / q := by positivity
  have hC0 : (0 : ℝ) ≤ 2 / C := by positivity
  have b1 : |∑ j ∈ A \ X, val K w j| ≤ v * (2 / q) := by
    calc _ ≤ ∑ j ∈ A \ X, |val K w j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ A \ X, (2 / q : ℝ) := sum_le_sum fun j hj => h.zero j (mem_sdiff.mp hj).2
      _ = (A \ X).card * (2 / q : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact (card_le_card sdiff_subset).trans hA
  have b2 : |∑ p, w p * (x p - st K A p - e p)| ≤ 2 / C * a := by
    calc _ ≤ ∑ p, |w p * (x p - st K A p - e p)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, 2 / C * |x p - st K A p - e p| := sum_le_sum fun p _ => by rw [abs_mul]; gcongr; exact h.small p
      _ = 2 / C * ∑ p, |x p - st K A p - e p| := by rw [mul_sum]
      _ ≤ _ := by gcongr
  have b3 : |∑ p, w p * e p| ≤ β := he w h.small (h.total.trans (by gcongr))
  rw [e1]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)

/-- Two ReLUs make a step with two flat sides. -/
def ramp (z : ℝ) : ℝ := 2 * relu (z + 3 / 4) - 2 * relu (z + 1 / 4)

lemma ramp_one {z : ℝ} (h : -(1 / 4) ≤ z) : ramp z = 1 := by
  unfold ramp relu; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma ramp_zero {z : ℝ} (h : z ≤ -(3 / 4)) : ramp z = 0 := by
  unfold ramp relu; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma ramp_count {y : ℝ} {N : ℕ} (h : |y - N| ≤ 1 / 4) (t : ℕ) : ramp (y - (t + 1)) = if t < N then 1 else 0 := by
  have h' := abs_le.mp h
  split_ifs with ht
  · have : (t : ℝ) + 1 ≤ N := by exact_mod_cast ht
    exact ramp_one (by linarith)
  · have : (N : ℝ) ≤ t := by exact_mod_cast not_lt.mp ht
    exact ramp_zero (by linarith)

/-- The bias of the two units of a ramp. -/
def bias (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4
/-- The sign of the two units of a ramp. -/
def sg (b : Bool) : ℝ := if b then 2 else -2

lemma ramp_eq (z : ℝ) : ramp z = ∑ b, sg b * relu (z + bias b) := by
  simp [ramp, sg, bias, sub_eq_add_neg]

/-! ## Reshufflings -/

section Perm
variable (K : Fin C → Fin m → Fin P) (v : ℕ)

/-- Units of the reshuffling step: a coordinate, a level, and one of two ReLUs. -/
abbrev UP (C P v : ℕ) := (Fin C × Fin P) × Fin v × Bool

/-- The fixed linear map. -/
def RP (p : Fin C × Fin P) (u : UP C P v) : ℝ := if p = u.1 then sg u.2.2 else 0

/-- The features that are sent to a feature with key `p`. -/
def src (π : Equiv.Perm (Fin m)) (p : Fin C × Fin P) : Finset (Fin m) := univ.filter fun j => K p.1 (π j) = p.2

lemma card_src (π : Equiv.Perm (Fin m)) (p : Fin C × Fin P) : (src K π p).card = deg K univ p := by
  rw [src, deg]
  exact card_bij (fun j _ => π j) (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩) (fun _ _ _ _ h => π.injective h)
    fun k hk => ⟨π.symm k, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hk).2⟩, by simp⟩

lemma card_inter_src (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) (p : Fin C × Fin P) :
    (A ∩ src K π p).card = deg K (A.map π.toEmbedding) p := by
  rw [deg, filter_map, card_map]; congr 1; ext j; simp [src]

/-- The step for reshufflings is exact, whatever the errors were. -/
lemma perm_step {t q : ℕ} (hdeg : ∀ p, deg K univ p ≤ t) (π : Equiv.Perm (Fin m)) (w : Fin C × Fin P → Fin C × Fin P → ℝ)
    (hw : ∀ p, Cert K q (src K π p) (w p)) {A : Finset (Fin m)} (hA : A.card ≤ v) {a β : ℝ} {x : Fin C × Fin P → ℝ}
    (hx : Near K A a t β x) (hs : v * (2 / q) + 2 / C * a + β ≤ 1 / 4) :
    layerOut (RP v) (fun u => w u.1) (fun u => -((u.2.1 : ℕ) + 1 : ℝ) + bias u.2.2) x = st K (A.map π.toEmbedding) := by
  funext p
  have h1 := ((hw p).count hA ((card_src K π p).trans_le (hdeg p)) hx).trans hs
  rw [card_inter_src] at h1
  set y := ∑ q, w p q * x q
  have hd : deg K (A.map π.toEmbedding) p ≤ v := (card_filter_le _ _).trans (by rwa [card_map])
  calc _ = ∑ i : Fin v, ramp (y - ((i : ℕ) + 1)) := by
        rw [layerOut, Fintype.sum_prod_type, sum_eq_single p]
        · rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => ?_
          rw [ramp_eq]
          refine sum_congr rfl fun b _ => ?_
          simp only [RP, if_true]
          congr 2; ring
        · intro p' _ hp'; exact sum_eq_zero fun u _ => by simp [RP, Ne.symm hp']
        · intro h; exact absurd (mem_univ _) h
    _ = ∑ i : Fin v, (if (i : ℕ) < deg K (A.map π.toEmbedding) p then (1 : ℝ) else 0) := sum_congr rfl fun i _ => ramp_count h1 i
    _ = st K (A.map π.toEmbedding) p := by
        rw [st_eq, Fin.sum_univ_eq_sum_range (fun i => if i < deg K (A.map π.toEmbedding) p then (1 : ℝ) else 0) v, ← sum_filter]
        have : (range v).filter (· < deg K (A.map π.toEmbedding) p) = range (deg K (A.map π.toEmbedding) p) := by
          ext i; simp only [mem_filter, mem_range]; omega
        rw [this]; simp

end Perm

/-! ## Gates -/

/-- A layer of gates with two inputs: `S k false` and `S k true` are the inputs of gate `k`, and `h k` is its truth table. A gate gives `0` when
both inputs are `0`. AND, OR, XOR, "a and not b", and copying are all of this kind. -/
structure GLayer (m : ℕ) where
  /-- the inputs -/
  S : Fin m → Bool → Fin m
  /-- the truth table -/
  h : Fin m → Bool → Bool → Bool
  h0 : ∀ k, h k false false = false

/-- The gates that fire. -/
def GLayer.run (L : GLayer m) (A : Finset (Fin m)) : Finset (Fin m) := univ.filter fun k => L.h k (decide (L.S k false ∈ A)) (decide (L.S k true ∈ A)) = true

/-- Every feature is an input of at most `F` gates. -/
def GLayer.Fan (F : ℕ) (L : GLayer m) : Prop := ∀ j, (univ.filter fun k => ∃ b, L.S k b = j).card ≤ F

/-- The gates with an active input. -/
def GLayer.touched (L : GLayer m) (A : Finset (Fin m)) : Finset (Fin m) := univ.filter fun k => ∃ b, L.S k b ∈ A

lemma GLayer.card_touched {L : GLayer m} {F v : ℕ} (hF : L.Fan F) {A : Finset (Fin m)} (hA : A.card ≤ v) : (L.touched A).card ≤ v * F := by
  classical
  have : L.touched A ⊆ A.biUnion fun j => univ.filter fun k => ∃ b, L.S k b = j := by
    intro k hk
    obtain ⟨b, hb⟩ := (mem_filter.mp hk).2
    exact mem_biUnion.mpr ⟨_, hb, mem_filter.mpr ⟨mem_univ _, b, rfl⟩⟩
  calc _ ≤ _ := card_le_card this
    _ ≤ A.card * F := card_biUnion_le_card_mul _ _ _ fun j _ => hF j
    _ ≤ _ := Nat.mul_le_mul_right _ hA

lemma GLayer.run_sub (L : GLayer m) (A : Finset (Fin m)) : L.run A ⊆ L.touched A := by
  intro k hk
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hc
  push Not at hc
  have h := (mem_filter.mp hk).2
  simp only [hc false, hc true, decide_false, L.h0] at h
  exact absurd h (by simp)

/-- Truth tables. -/
abbrev Tab := Bool → Bool → Bool

/-- The value of a table when `n` = first input + 2 · second input. -/
def tv (τ : Tab) (n : ℕ) : ℝ := if τ (n = 1 ∨ 3 ≤ n) (2 ≤ n) then 1 else 0

lemma tv_mem (τ : Tab) (n : ℕ) : 0 ≤ tv τ n ∧ tv τ n ≤ 1 := by unfold tv; split_ifs <;> norm_num

section Gate
variable (K : Fin C → Fin m → Fin P)

/-- Units of the gate step: a coordinate, a truth table, a level, and one of two ReLUs. -/
abbrev UG (C P : ℕ) := (Fin C × Fin P) × Tab × Fin 3 × Bool

/-- The fixed linear map. -/
def RG (p : Fin C × Fin P) (u : UG C P) : ℝ := if p = u.1 then (tv u.2.1 (u.2.2.1 + 1) - tv u.2.1 u.2.2.1) * sg u.2.2.2 else 0

lemma RG_abs (p : Fin C × Fin P) (u : UG C P) : |RG p u| ≤ 2 := by
  unfold RG
  split_ifs
  · have h1 := tv_mem u.2.1 (u.2.2.1 + 1)
    have h2 := tv_mem u.2.1 u.2.2.1
    rw [abs_mul]
    have h3 : |sg u.2.2.2| = 2 := by unfold sg; split_ifs <;> norm_num
    have h4 : |tv u.2.1 (u.2.2.1 + 1) - tv u.2.1 u.2.2.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h3]; linarith
  · simp

/-- The `b`-th inputs of the gates with table `τ` and key `p`. -/
def srcG (L : GLayer m) (τ : Tab) (p : Fin C × Fin P) (b : Bool) : Finset (Fin m) :=
  (univ.filter fun k => K p.1 k = p.2 ∧ L.h k = τ).image fun k => L.S k b

lemma card_srcG (L : GLayer m) (τ : Tab) (p : Fin C × Fin P) (b : Bool) : (srcG K L τ p b).card ≤ deg K univ p := by
  refine card_image_le.trans (card_le_card fun k hk => ?_)
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.1⟩

/-- First input + 2 · second input, as counted by the units. -/
def cnt (L : GLayer m) (A : Finset (Fin m)) (τ : Tab) (p : Fin C × Fin P) : ℕ := (A ∩ srcG K L τ p false).card + 2 * (A ∩ srcG K L τ p true).card

/-- What the step puts out. It depends on the set `A` only. -/
def outG (L : GLayer m) (A : Finset (Fin m)) (p : Fin C × Fin P) : ℝ := ∑ τ, (tv τ (min (cnt K L A τ p) 3) - tv τ 0)

lemma gate_step {t q v : ℕ} (hdeg : ∀ p, deg K univ p ≤ t) (L : GLayer m) (w : Tab → Fin C × Fin P → Bool → Fin C × Fin P → ℝ)
    (hw : ∀ τ p b, Cert K q (srcG K L τ p b) (w τ p b)) {A : Finset (Fin m)} (hA : A.card ≤ v) {a β : ℝ} {x : Fin C × Fin P → ℝ}
    (hx : Near K A a t β x) (hs : 3 * (v * (2 / q) + 2 / C * a + β) ≤ 1 / 4) :
    layerOut RG (fun u : UG C P => fun q => w u.2.1 u.1 false q + 2 * w u.2.1 u.1 true q) (fun u => -((u.2.2.1 : ℕ) + 1 : ℝ) + bias u.2.2.2) x = outG K L A := by
  funext p
  have key : ∀ τ, |∑ r, (w τ p false r + 2 * w τ p true r) * x r - (cnt K L A τ p : ℝ)| ≤ 1 / 4 := by
    intro τ
    have h0 := (hw τ p false).count hA ((card_srcG K L τ p false).trans (hdeg p)) hx
    have h1 := (hw τ p true).count hA ((card_srcG K L τ p true).trans (hdeg p)) hx
    have e : ∑ r, (w τ p false r + 2 * w τ p true r) * x r - (cnt K L A τ p : ℝ) =
        (∑ r, w τ p false r * x r - ((A ∩ srcG K L τ p false).card : ℝ)) + 2 * (∑ r, w τ p true r * x r - ((A ∩ srcG K L τ p true).card : ℝ)) := by
      simp only [add_mul, sum_add_distrib, cnt, mul_assoc, ← mul_sum]; push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  rw [layerOut, Fintype.sum_prod_type, sum_eq_single p]
  · rw [Fintype.sum_prod_type, outG]
    refine sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_prod_type]
    calc _ = ∑ i : Fin 3, (tv τ ((i : ℕ) + 1) - tv τ i) * ramp (∑ r, (w τ p false r + 2 * w τ p true r) * x r - ((i : ℕ) + 1)) := by
          refine sum_congr rfl fun i _ => ?_
          rw [ramp_eq, mul_sum]
          refine sum_congr rfl fun b _ => ?_
          simp only [RG, if_true]
          rw [mul_assoc]; congr 3; ring
      _ = ∑ i : Fin 3, (tv τ ((i : ℕ) + 1) - tv τ i) * (if (i : ℕ) < cnt K L A τ p then 1 else 0) := sum_congr rfl fun i _ => by rw [ramp_count (key τ) i]
      _ = _ := by
          rw [Fin.sum_univ_three]
          generalize cnt K L A τ p = N
          rcases N with _ | _ | _ | N
          · simp
          · simp
          · simp
          · have h3 : min (N + 1 + 1 + 1) 3 = 3 := by omega
            rw [h3]; simp
  · intro p' _ hp'; exact sum_eq_zero fun u _ => by simp [RG, Ne.symm hp']
  · intro h; exact absurd (mem_univ _) h

lemma mem_inter_srcG {L : GLayer m} {A : Finset (Fin m)} {τ : Tab} {p : Fin C × Fin P} {b : Bool} {j : Fin m} :
    j ∈ A ∩ srcG K L τ p b ↔ ∃ k ∈ (L.touched A).filter fun k => K p.1 k = p.2, L.h k = τ ∧ L.S k b = j ∧ j ∈ A := by
  rw [mem_inter, srcG, mem_image]
  constructor
  · rintro ⟨hj, k, hk, rfl⟩
    exact ⟨k, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, b, hj⟩, (mem_filter.mp hk).2.1⟩, (mem_filter.mp hk).2.2, rfl, hj⟩
  · rintro ⟨k, hk, h1, h2, h3⟩
    exact ⟨h3, k, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2, h1⟩, h2⟩

/-- Where at most one touched gate has key `p`, the output is right. -/
lemma outG_right (L : GLayer m) (A : Finset (Fin m)) (p : Fin C × Fin P) (h : deg K (L.touched A) p ≤ 1) : outG K L A p = st K (L.run A) p := by
  rw [st_eq]
  rcases Nat.lt_or_ge (deg K (L.touched A) p) 1 with h0 | h1
  · have hz : (L.touched A).filter (fun k => K p.1 k = p.2) = ∅ := card_eq_zero.mp (by unfold deg at h0; omega)
    have hc : ∀ τ, cnt K L A τ p = 0 := by
      intro τ
      have : ∀ b, A ∩ srcG K L τ p b = ∅ := fun b => eq_empty_of_forall_notMem fun j hj => by
        obtain ⟨k, hk, -⟩ := (mem_inter_srcG K).mp hj; rw [hz] at hk; exact absurd hk (notMem_empty _)
      simp [cnt, this]
    have hr : deg K (L.run A) p = 0 := by
      have : deg K (L.run A) p ≤ deg K (L.touched A) p := card_le_card (filter_subset_filter _ (L.run_sub A))
      omega
    simp [outG, hc, hr]
  · obtain ⟨k, hk⟩ := card_eq_one.mp (show ((L.touched A).filter fun k => K p.1 k = p.2).card = 1 by unfold deg at h h1; omega)
    have hkm : k ∈ (L.touched A).filter fun k => K p.1 k = p.2 := by rw [hk]; exact mem_singleton_self _
    have hi : ∀ τ b, A ∩ srcG K L τ p b = if L.h k = τ ∧ L.S k b ∈ A then {L.S k b} else ∅ := by
      intro τ b
      ext j
      rw [mem_inter_srcG, hk]
      simp only [mem_singleton, exists_eq_left]
      split_ifs with hc
      · rw [mem_singleton]; exact ⟨fun h => h.2.1.symm, fun h => ⟨hc.1, h.symm, h ▸ hc.2⟩⟩
      · simp only [notMem_empty, iff_false]; rintro ⟨h1, h2, h3⟩; exact hc ⟨h1, h2 ▸ h3⟩
    have hz : ∀ τ, τ ≠ L.h k → cnt K L A τ p = 0 := by
      intro τ hτ
      have : ∀ b, A ∩ srcG K L τ p b = ∅ := fun b => by rw [hi, if_neg]; rintro ⟨h', -⟩; exact hτ h'.symm
      simp [cnt, this]
    rw [outG, sum_eq_single (L.h k)]
    · have hr : (deg K (L.run A) p : ℝ) = if L.h k (decide (L.S k false ∈ A)) (decide (L.S k true ∈ A)) = true then 1 else 0 := by
        have : (L.run A).filter (fun k => K p.1 k = p.2) = if L.h k (decide (L.S k false ∈ A)) (decide (L.S k true ∈ A)) = true then {k} else ∅ := by
          ext k'
          have h2 : k' ∈ (L.run A).filter (fun k => K p.1 k = p.2) → k' = k := fun h' => by
            have : k' ∈ (L.touched A).filter fun k => K p.1 k = p.2 := filter_subset_filter _ (L.run_sub A) h'
            rw [hk] at this; exact mem_singleton.mp this
          split_ifs with hc
          · rw [mem_singleton]
            exact ⟨h2, fun h' => h' ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc⟩, (mem_filter.mp hkm).2⟩⟩
          · simp only [notMem_empty, iff_false]
            intro h'; have := h2 h'; subst this
            exact hc (mem_filter.mp (mem_filter.mp h').1).2
        rw [deg, this]; split_ifs <;> simp
      rw [hr]
      have h00 := L.h0 k
      have hcnt : cnt K L A (L.h k) p = (if L.S k false ∈ A then 1 else 0) + 2 * (if L.S k true ∈ A then 1 else 0) := by
        rw [cnt, hi, hi]; simp only [true_and]; split_ifs <;> simp
      rw [hcnt]
      by_cases ha : L.S k false ∈ A <;> by_cases hb : L.S k true ∈ A <;> simp [ha, hb, tv, h00]
    · intro τ _ hτ; rw [hz τ hτ]; simp
    · intro h'; exact absurd (mem_univ _) h'

lemma outG_abs (L : GLayer m) (A : Finset (Fin m)) (p : Fin C × Fin P) : |outG K L A p| ≤ 16 := by
  rw [outG]
  calc _ ≤ ∑ τ : Tab, |tv τ (min (cnt K L A τ p) 3) - tv τ 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _τ : Tab, (1 : ℝ) := sum_le_sum fun τ _ => by
        have h1 := tv_mem τ (min (cnt K L A τ p) 3)
        have h2 := tv_mem τ 0
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = 16 := by simp [Tab]

/-- The errors of a gate step sit in few coordinates. -/
lemma outG_err {s D F v : ℕ} (hE : Expands K s D) (hD : 0 < D) (L : GLayer m) (hF : L.Fan F) {A : Finset (Fin m)} (hA : A.card ≤ v) (hs : v * F ≤ s) :
    ∑ p, |outG K L A p - st K (L.run A) p| ≤ (16 + v * F) * (C * (v * F) / D) := by
  have hg := L.card_touched hF hA
  have h1 := card_shared hE (hg.trans hs)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : ((univ.filter fun p => 2 ≤ deg K (L.touched A) p).card : ℝ) ≤ C * (v * F) / D := by
    rw [le_div_iff₀ hDr, mul_comm]
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ hg)
  calc _ = ∑ p ∈ univ.filter fun p => 2 ≤ deg K (L.touched A) p, |outG K L A p - st K (L.run A) p| := by
        symm; refine sum_subset (subset_univ _) fun p _ hp => ?_
        rw [outG_right K L A p, sub_self, abs_zero]
        have : ¬ 2 ≤ deg K (L.touched A) p := fun h => hp (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
    _ ≤ ∑ _p ∈ univ.filter fun p => 2 ≤ deg K (L.touched A) p, (16 + v * F : ℝ) := by
        refine sum_le_sum fun p _ => (abs_sub _ _).trans (add_le_add (outG_abs K L A p) ?_)
        rw [st_eq, abs_of_nonneg (Nat.cast_nonneg _)]
        have : deg K (L.run A) p ≤ v * F := (card_filter_le _ _).trans ((card_le_card (L.run_sub A)).trans hg)
        exact_mod_cast this
    _ = (univ.filter fun p => 2 ≤ deg K (L.touched A) p).card * (16 + v * F : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (C * (v * F) / D) * (16 + v * F : ℝ) := by gcongr
    _ = _ := mul_comm _ _

end Gate
end SuperGap.One
