import SuperGap.SignedThreshold
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# ±1 output codes: the failure probability of the actual network

Random nonzero pattern `c` (Bernoulli `p`), random signs `g` (Bernoulli `1/2`), random input
code `h` (Bernoulli `q`), all independent. Feature `k` chooses the first `s` `+1` entries of its
target column (the column `c (π k) ∧ g (π k)`) in the cyclic order from its offset.

* `sum_pair_prod`, `meet_code_law`: the columns `c k ∧ g k` form a Bernoulli(`p/2`) code.
* `thresholdCS_main`: the probability that the network decodes some active set wrongly is at
  most an explicit sum of six terms.
-/

section Meet
open Classical

lemma sum_pair_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (φ : ι → α → α → ℝ) :
    ∑ x : ι → α, ∑ y : ι → α, ∏ i, φ i (x i) (y i) = ∏ i, ∑ a, ∑ b, φ i a b := by
  refine (Fintype.sum_prod_type' (fun (x y : ι → α) => ∏ i, φ i (x i) (y i))).symm.trans ?_
  refine (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α))
    (fun q => ∏ i, φ i (q.1 i) (q.2 i))).symm.trans ?_
  refine (sum_prod (fun i (ab : α × α) => φ i ab.1 ab.2)).trans ?_
  simp_rw [Fintype.sum_prod_type]

variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- Entrywise "and" of two codes. -/
def meet (c g : κ → δ → Bool) : κ → δ → Bool := fun k i => c k i && g k i

lemma meet_fiber_col (p q : ℝ) (z : δ → Bool) :
    ∑ x : δ → Bool, ∑ y : δ → Bool,
        wt p x * wt q y * (if (fun i => x i && y i) = z then 1 else 0) = wt (p * q) z := by
  have h : ∀ x y : δ → Bool, wt p x * wt q y * (if (fun i => x i && y i) = z then (1 : ℝ) else 0)
      = ∏ i, ((if x i then p else 1 - p) * (if y i then q else 1 - q) *
          (if (x i && y i) = z i then 1 else 0)) := by
    intro x y
    have hb : (if (fun i => x i && y i) = z then (1 : ℝ) else 0)
        = ∏ i, (if (x i && y i) = z i then (1 : ℝ) else 0) := by
      rw [Fintype.prod_boole]; congr 1; apply propext; exact funext_iff
    rw [hb, wt, wt, ← prod_mul_distrib, ← prod_mul_distrib]
  simp_rw [h]
  rw [sum_pair_prod (fun i a b => (if a then p else 1 - p) * (if b then q else 1 - q) *
    (if (a && b) = z i then (1 : ℝ) else 0))]
  unfold wt
  refine prod_congr rfl fun i _ => ?_
  cases hz : z i <;> simp [Fintype.sum_bool, hz] <;> ring

lemma meet_fiber_code (p q : ℝ) (d : κ → δ → Bool) :
    ∑ c : κ → δ → Bool, ∑ g : κ → δ → Bool,
        Wt p c * Wt q g * (if meet c g = d then 1 else 0) = Wt (p * q) d := by
  have h : ∀ c g : κ → δ → Bool, Wt p c * Wt q g * (if meet c g = d then (1 : ℝ) else 0)
      = ∏ k, (wt p (c k) * wt q (g k) *
          (if (fun i => c k i && g k i) = d k then 1 else 0)) := by
    intro c g
    have hb : (if meet c g = d then (1 : ℝ) else 0)
        = ∏ k, (if (fun i => c k i && g k i) = d k then (1 : ℝ) else 0) := by
      rw [Fintype.prod_boole]; congr 1; apply propext
      constructor
      · intro e k; rw [← e]; rfl
      · intro e; funext k; exact e k
    rw [hb, Wt, Wt, ← prod_mul_distrib, ← prod_mul_distrib]
  simp_rw [h]
  rw [sum_pair_prod (fun k x y => wt p x * wt q y *
    (if (fun i => x i && y i) = d k then (1 : ℝ) else 0))]
  unfold Wt
  exact prod_congr rfl fun k _ => meet_fiber_col p q (d k)

/-- The code `meet c g` has independent Bernoulli(`p q`) entries. -/
lemma meet_code_law (p q : ℝ) (F : (κ → δ → Bool) → ℝ) :
    ∑ c : κ → δ → Bool, ∑ g : κ → δ → Bool, Wt p c * Wt q g * F (meet c g)
      = ∑ d : κ → δ → Bool, Wt (p * q) d * F d := by
  have hF : ∀ c g : κ → δ → Bool, F (meet c g)
      = ∑ d : κ → δ → Bool, (if meet c g = d then 1 else 0) * F d := by
    intro c g
    rw [Finset.sum_eq_single (meet c g) (fun d _ hd => by rw [if_neg (Ne.symm hd), zero_mul])
      (by simp)]
    simp
  calc ∑ c : κ → δ → Bool, ∑ g : κ → δ → Bool, Wt p c * Wt q g * F (meet c g)
      = ∑ c : κ → δ → Bool, ∑ g : κ → δ → Bool, ∑ d : κ → δ → Bool,
          Wt p c * Wt q g * (if meet c g = d then 1 else 0) * F d := by
        refine sum_congr rfl fun c _ => sum_congr rfl fun g _ => ?_
        rw [hF, mul_sum]; refine sum_congr rfl fun d _ => by ring
    _ = ∑ c : κ → δ → Bool, ∑ d : κ → δ → Bool, ∑ g : κ → δ → Bool,
          Wt p c * Wt q g * (if meet c g = d then 1 else 0) * F d :=
        sum_congr rfl fun c _ => sum_comm
    _ = ∑ d : κ → δ → Bool, ∑ c : κ → δ → Bool, ∑ g : κ → δ → Bool,
          Wt p c * Wt q g * (if meet c g = d then 1 else 0) * F d := sum_comm
    _ = ∑ d : κ → δ → Bool, (∑ c : κ → δ → Bool, ∑ g : κ → δ → Bool,
          Wt p c * Wt q g * (if meet c g = d then 1 else 0)) * F d := by
        refine sum_congr rfl fun d _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun c _ => by rw [sum_mul]
    _ = ∑ d : κ → δ → Bool, Wt (p * q) d * F d := by
        simp_rw [meet_fiber_code]

end Meet

section MainS
variable {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ]
open Classical

lemma E1lo_union {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ℓ : ℕ) :
    ∑ c : κ → Fin n → Bool, Wt p c * (if ∃ j, ones (c j) < ℓ then 1 else 0)
      ≤ Fintype.card κ * ∑ x : Fin n → Bool, wt p x * (if ones x < ℓ then 1 else 0) := by
  have hWt : ∀ c : κ → Fin n → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  have hpt : ∀ c : κ → Fin n → Bool, (if ∃ j, ones (c j) < ℓ then (1 : ℝ) else 0)
      ≤ ∑ j, (if ones (c j) < ℓ then (1 : ℝ) else 0) := by
    intro c
    by_cases h : ∃ j, ones (c j) < ℓ
    · rw [if_pos h]; obtain ⟨j, hj⟩ := h
      have := single_le_sum (f := fun j => if ones (c j) < ℓ then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (mem_univ j)
      simpa [hj] using this
    · rw [if_neg h]; exact sum_nonneg fun j _ => by split_ifs <;> norm_num
  calc _ ≤ ∑ c : κ → Fin n → Bool, Wt p c * ∑ j, (if ones (c j) < ℓ then (1 : ℝ) else 0) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt c) (hWt c)
    _ = ∑ j, ∑ c : κ → Fin n → Bool, Wt p c * (if ones (c j) < ℓ then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ = ∑ _j : κ, ∑ x : Fin n → Bool, wt p x * (if ones x < ℓ then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun j _ => ?_
        exact Wt_marginal p j (fun x => if ones x < ℓ then (1 : ℝ) else 0)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The network decodes the active set `A` correctly, for the ±1 code `(c, g)`. -/
def CorrectS (s θ : ℕ) (w : ℤ) (off : κ → Fin n) (π : Equiv.Perm κ)
    (c g h : κ → Fin n → Bool) (A : Finset κ) : Prop :=
  ∀ j, thrS (yout (Uc s off π (meet c g)) (fun k => supp (h k)) θ w A) (c j) (g j) ↔ j ∈ A.image π

set_option maxHeartbeats 2000000 in
/-- **Theorem C for ±1 output codes, assembled.** -/
theorem thresholdCS_main {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s θ hmax ℓ u r₀ t v F : ℕ} {w : ℤ} (off : κ → Fin n)
    (hF : ∀ o, (univ.filter fun k => off k = o).card ≤ F) (π : Equiv.Perm κ)
    (𝒜 : Finset (Finset κ)) (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ v)
    (hw1 : (u : ℤ) ≤ 2 * ((s : ℤ) - r₀) * w) (hw2 : (2 * r₀ : ℤ) * w < ℓ) (hw0 : 0 < w)
    (hℓ : 0 < ℓ) :
    ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool,
        Wt p c * Wt (1 / 2) g * Wt q h *
        (if ∃ A ∈ 𝒜, ¬ CorrectS s θ w off π c g h A then 1 else 0)
      ≤ Fintype.card κ * (∑ x : Fin n → Bool, wt p x * (if ones x < ℓ then 1 else 0)
            + ∑ x : Fin n → Bool, wt p x * (if u < ones x then 1 else 0))
        + Fintype.card κ * ∑ x : Fin n → Bool, wt (p * (1 / 2)) x * (if ones x < s then 1 else 0)
        + Fintype.card κ * (∑ x : Fin n → Bool, wt q x * (if ones x < θ then 1 else 0)
            + ∑ x : Fin n → Bool, wt q x * (if hmax < ones x then 1 else 0))
        + n * (Real.exp (F * s) / 2 ^ t)
        + 𝒜.card * Fintype.card κ * (((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1))
        + 𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ) := by
  set m := Fintype.card κ
  set Uf : (κ → Fin n → Bool) → (κ → Fin n → Bool) → κ → Finset (Fin n) :=
    fun c g => Uc s off π (meet c g)
  have hp2 : 0 ≤ p * (1 / 2) := by positivity
  have hp2' : p * (1 / 2) ≤ 1 := by linarith
  set B1 : (κ → Fin n → Bool) → Prop := fun c => ∃ j, ones (c j) < ℓ ∨ u < ones (c j)
  set Bp : (κ → Fin n → Bool) → Prop := fun d => ∃ j, ones (d j) < s
  set B1' : (κ → Fin n → Bool) → Prop := fun h => ∃ k, ones (h k) < θ ∨ hmax < ones (h k)
  set B4 : (κ → Fin n → Bool) → Prop := fun d => ∃ j : Fin n, t ≤ load s off π d j
  set B3 : (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop := fun c g => ∃ A ∈ 𝒜, ∃ j,
    r₀ + 1 ≤ ((univ.filter fun i => c j i = true) ∩
      (A.filter fun k => π k ≠ j).biUnion fun k => firstS s (off k) (meet c g (π k))).card
  set Q2 : (κ → Fin n → Bool) → (κ → Fin n → Bool) → Finset κ → Fin n → (κ → Fin n → Bool) → Prop :=
    fun c g A j h =>
    θ ≤ ∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩ row (Uf c g) (fun k => supp (h k)) j).card ∧
      (row (Uf c g) (fun k => supp (h k)) j).card ≤ t * hmax
  set B2 : (κ → Fin n → Bool) → (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop := fun c g h =>
    ∃ A ∈ 𝒜, ∃ j, j ∉ A.biUnion (Uf c g) ∧ Q2 c g A j h
  have hW : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ c : κ → Fin n → Bool, 0 ≤ Wt r c :=
    fun r h0 h1 c => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  have hWp := hW p hp0 hp1
  have hWg := hW (1 / 2) (by norm_num) (by norm_num)
  have hWq := hW q hq0 hq1
  have ind01 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by
    split_ifs <;> norm_num
  -- good events give correctness
  have hgood : ∀ c g h, ¬ B1 c → ¬ Bp (meet c g) → ¬ B1' h → ¬ B4 (meet c g) → ¬ B3 c g →
      ¬ B2 c g h → ∀ A ∈ 𝒜, CorrectS s θ w off π c g h A := by
    intro c g h n1 np n1' n4 n3 n2 A hA j
    simp only [B1, not_exists, not_or, not_lt] at n1
    simp only [Bp, not_exists, not_lt] at np
    simp only [B1', not_exists, not_or, not_lt] at n1'
    simp only [B4, not_exists, not_le] at n4
    have hE2 : ∀ j', j' ∉ A.biUnion (Uf c g) →
        aval (Uf c g) (fun k => supp (h k)) A j' < θ := by
      intro j' hj'
      by_contra hge; push_neg at hge
      apply n2
      refine ⟨A, hA, j', hj', ?_, ?_⟩
      · rw [aval_eq] at hge
        have : (θ : ℤ) ≤ ((∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩
            row (Uf c g) (fun k => supp (h k)) j').card : ℕ) : ℤ) := by push_cast; exact hge
        exact_mod_cast this
      · refine (row_card_le (Uf c g) h j' hmax fun k => (n1' k).2).trans ?_
        exact Nat.mul_le_mul_right hmax (le_of_lt (n4 j'))
    exact decodeS_correct c g π (Uf c g) (fun k => supp (h k))
      (K := θ) (s := s) (r₀ := r₀) (ℓ := ℓ) (u := u) (w := w)
      (fun k => (n1' k).1) (fun k => firstS_sub s (off k) (meet c g (π k)))
      (fun k => card_firstS_ge s (off k) (meet c g (π k)) (np (π k))) A
      (fun j => (n1 j).1) (fun j => (n1 j).2) hE2
      (fun j => by
        by_contra hc; push_neg at hc
        exact n3 ⟨A, hA, j, hc⟩)
      hw1 hw2 hw0 hℓ j
  have hpt : ∀ c g h, (if ∃ A ∈ 𝒜, ¬ CorrectS s θ w off π c g h A then (1 : ℝ) else 0)
      ≤ (if B1 c then 1 else 0) + (if Bp (meet c g) then 1 else 0) + (if B1' h then 1 else 0)
        + (if B4 (meet c g) then 1 else 0) + (if B3 c g then 1 else 0)
        + (if B2 c g h then 1 else 0) := by
    intro c g h
    by_cases hf : ∃ A ∈ 𝒜, ¬ CorrectS s θ w off π c g h A
    · rw [if_pos hf]
      obtain ⟨A, hA, hnc⟩ := hf
      by_cases g1 : B1 c
      · rw [if_pos g1]; split_ifs <;> norm_num
      by_cases gp : Bp (meet c g)
      · rw [if_pos gp]; split_ifs <;> norm_num
      by_cases g1' : B1' h
      · rw [if_pos g1']; split_ifs <;> norm_num
      by_cases g4 : B4 (meet c g)
      · rw [if_pos g4]; split_ifs <;> norm_num
      by_cases g3 : B3 c g
      · rw [if_pos g3]; split_ifs <;> norm_num
      by_cases g2 : B2 c g h
      · rw [if_pos g2]; split_ifs <;> norm_num
      exact absurd (hgood c g h g1 gp g1' g4 g3 g2 A hA) hnc
    · rw [if_neg hf]; split_ifs <;> norm_num
  -- the six bounds
  have T1 : ∑ c : κ → Fin n → Bool, Wt p c * (if B1 c then 1 else 0)
      ≤ m * (∑ x : Fin n → Bool, wt p x * (if ones x < ℓ then 1 else 0)
            + ∑ x : Fin n → Bool, wt p x * (if u < ones x then 1 else 0)) := by
    convert E1_union (κ := κ) hp0 hp1 ℓ u using 1
  have Tp : ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g *
      (if Bp (meet c g) then 1 else 0)
        ≤ m * ∑ x : Fin n → Bool, wt (p * (1 / 2)) x * (if ones x < s then 1 else 0) := by
    rw [meet_code_law p (1 / 2) (fun d => if Bp d then (1 : ℝ) else 0)]
    refine le_trans (le_of_eq (sum_congr rfl fun d _ => ?_)) (E1lo_union (κ := κ) hp2 hp2' s)
    congr 1
  have T1' : ∑ h : κ → Fin n → Bool, Wt q h * (if B1' h then 1 else 0)
      ≤ m * (∑ x : Fin n → Bool, wt q x * (if ones x < θ then 1 else 0)
            + ∑ x : Fin n → Bool, wt q x * (if hmax < ones x then 1 else 0)) := by
    convert E1_union (κ := κ) hq0 hq1 θ hmax using 1
  have T4 : ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g *
      (if B4 (meet c g) then 1 else 0) ≤ n * (Real.exp (F * s) / 2 ^ t) := by
    rw [meet_code_law p (1 / 2) (fun d => if B4 d then (1 : ℝ) else 0)]
    have hWd := hW (p * (1 / 2)) hp2 hp2'
    calc _ ≤ ∑ d : κ → Fin n → Bool, Wt (p * (1 / 2)) d *
            ∑ j : Fin n, (if t ≤ load s off π d j then (1 : ℝ) else 0) := by
          refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hWd d)
          by_cases hb : B4 d
          · rw [if_pos hb]; obtain ⟨j, hj⟩ := hb
            have := single_le_sum (f := fun j => if t ≤ load s off π d j then (1 : ℝ) else 0)
              (fun j _ => ind01 _) (mem_univ j)
            simpa [hj] using this
          · rw [if_neg hb]; exact sum_nonneg fun j _ => ind01 _
      _ = ∑ j : Fin n, ∑ d : κ → Fin n → Bool, Wt (p * (1 / 2)) d *
            (if t ≤ load s off π d j then 1 else 0) := by
          simp_rw [mul_sum]; rw [sum_comm]
      _ ≤ ∑ _j : Fin n, Real.exp (F * s) / 2 ^ t :=
          sum_le_sum fun j _ => load_tail hp2 hp2' s off F hF π j t
      _ = n * (Real.exp (F * s) / 2 ^ t) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have T3 : ∀ g : κ → Fin n → Bool, ∑ c : κ → Fin n → Bool, Wt p c * (if B3 c g then 1 else 0)
      ≤ 𝒜.card * m * (((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1)) := by
    intro g
    set Qg : Finset κ → κ → (κ → Fin n → Bool) → Prop := fun A j c => r₀ + 1 ≤
      ((univ.filter fun i => c j i = true) ∩
        (A.filter fun k => π k ≠ j).biUnion fun k => firstS s (off k) (meet c g (π k))).card
    have hterm : ∀ A ∈ 𝒜, ∀ j, ∑ c : κ → Fin n → Bool, Wt p c * (if Qg A j c then 1 else 0)
        ≤ ((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1) := by
      intro A hA j
      have hM : ∀ c : κ → Fin n → Bool,
          ((A.filter fun k => π k ≠ j).biUnion fun k => firstS s (off k) (meet c g (π k))).card
            ≤ v * s := by
        intro c
        refine card_biUnion_le.trans ?_
        calc ∑ k ∈ A.filter (fun k => π k ≠ j), (firstS s (off k) (meet c g (π k))).card
            ≤ ∑ _k ∈ A.filter (fun k => π k ≠ j), s :=
              sum_le_sum fun k _ => card_firstS_le s (off k) _
          _ = (A.filter fun k => π k ≠ j).card * s := by rw [sum_const, smul_eq_mul]
          _ ≤ v * s := Nat.mul_le_mul_right s ((card_filter_le _ _).trans (h𝒜 A hA))
      have hdep : ∀ c c' : κ → Fin n → Bool, (∀ k, k ≠ j → c k = c' k) →
          ((A.filter fun k => π k ≠ j).biUnion fun k => firstS s (off k) (meet c g (π k)))
            = ((A.filter fun k => π k ≠ j).biUnion fun k => firstS s (off k) (meet c' g (π k))) := by
        intro c c' e
        refine biUnion_congr rfl fun k hk => ?_
        have : c (π k) = c' (π k) := e (π k) (mem_filter.mp hk).2
        rw [show meet c g (π k) = meet c' g (π k) by funext i; simp [meet, this]]
      exact share_bound hp0 hp1 j
        (fun c => (A.filter fun k => π k ≠ j).biUnion fun k => firstS s (off k) (meet c g (π k)))
        hdep (v * s) (r₀ + 1) hM
    have hpt3 : ∀ c : κ → Fin n → Bool, (if B3 c g then (1 : ℝ) else 0)
        ≤ ∑ A ∈ 𝒜, ∑ j, if Qg A j c then (1 : ℝ) else 0 := by
      intro c
      by_cases hb : B3 c g
      · rw [if_pos hb]; obtain ⟨A, hA, j, hj⟩ := hb
        have h1 : (1 : ℝ) ≤ ∑ j', if Qg A j' c then 1 else 0 := by
          have := single_le_sum (f := fun j' => if Qg A j' c then (1 : ℝ) else 0)
            (fun j' _ => ind01 _) (mem_univ j)
          rw [if_pos hj] at this; exact this
        exact h1.trans (single_le_sum (f := fun A => ∑ j', if Qg A j' c then (1 : ℝ) else 0)
          (fun A _ => sum_nonneg fun j _ => ind01 _) hA)
      · rw [if_neg hb]; exact sum_nonneg fun A _ => sum_nonneg fun j _ => ind01 _
    calc _ ≤ ∑ c : κ → Fin n → Bool, Wt p c * ∑ A ∈ 𝒜, ∑ j, (if Qg A j c then (1 : ℝ) else 0) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt3 c) (hWp c)
      _ = ∑ A ∈ 𝒜, ∑ j, ∑ c : κ → Fin n → Bool, Wt p c * (if Qg A j c then 1 else 0) := by
          simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun A _ => ?_; rw [sum_comm]
      _ ≤ ∑ _A ∈ 𝒜, ∑ _j : κ, ((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1) :=
          sum_le_sum fun A hA => sum_le_sum fun j _ => hterm A hA j
      _ = _ := by rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]; ring
  have T2 : ∀ c g : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool, Wt q h * (if B2 c g h then 1 else 0)
      ≤ 𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ) := by
    intro c g
    have hterm : ∀ A ∈ 𝒜, ∀ j : Fin n, ∑ h : κ → Fin n → Bool, Wt q h *
        (if j ∉ A.biUnion (Uf c g) ∧ Q2 c g A j h then 1 else 0)
          ≤ ((v * (t * hmax)).choose θ : ℝ) * q ^ θ := by
      intro A hA j
      by_cases hj : j ∈ A.biUnion (Uf c g)
      · have : ∀ h : κ → Fin n → Bool,
            Wt q h * (if j ∉ A.biUnion (Uf c g) ∧ Q2 c g A j h then (1 : ℝ) else 0) = 0 :=
          fun h => by rw [if_neg (fun hh => hh.1 hj), mul_zero]
        simp_rw [this]; rw [sum_const_zero]; positivity
      · have hdep : ∀ h h' : κ → Fin n → Bool, (∀ k, k ∉ A → h k = h' k) →
            row (Uf c g) (fun k => supp (h k)) j = row (Uf c g) (fun k => supp (h' k)) j := by
          intro h h' e
          unfold row
          refine biUnion_congr rfl fun k hk => ?_
          have hkA : k ∉ A := fun hkA => hj (mem_biUnion.mpr ⟨k, hkA, (mem_filter.mp hk).2⟩)
          simp only [e k hkA]
        have := E2_bound hq0 hq1 A (fun h => row (Uf c g) (fun k => supp (h k)) j) hdep θ (t * hmax)
        refine le_trans (le_of_eq ?_) (this.trans ?_)
        · refine sum_congr rfl fun h _ => ?_
          congr 1
          exact if_congr ⟨fun hh => hh.2, fun hh => ⟨hj, hh⟩⟩ rfl rfl
        · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 θ)
          exact_mod_cast Nat.choose_le_choose θ (Nat.mul_le_mul_right _ (h𝒜 A hA))
    calc _ ≤ ∑ h : κ → Fin n → Bool, Wt q h * ∑ A ∈ 𝒜, ∑ j : Fin n,
            (if j ∉ A.biUnion (Uf c g) ∧ Q2 c g A j h then (1 : ℝ) else 0) := by
          refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hWq h)
          by_cases hb : B2 c g h
          · rw [if_pos hb]; obtain ⟨A, hA, j, hj⟩ := hb
            have h1 : (1 : ℝ) ≤ ∑ j' : Fin n,
                (if j' ∉ A.biUnion (Uf c g) ∧ Q2 c g A j' h then 1 else 0) := by
              have := single_le_sum
                (f := fun j' => if j' ∉ A.biUnion (Uf c g) ∧ Q2 c g A j' h then (1 : ℝ) else 0)
                (fun j' _ => ind01 _) (mem_univ j)
              simpa [hj] using this
            exact h1.trans (single_le_sum (f := fun A => ∑ j' : Fin n,
              (if j' ∉ A.biUnion (Uf c g) ∧ Q2 c g A j' h then (1 : ℝ) else 0))
              (fun A _ => sum_nonneg fun j _ => ind01 _) hA)
          · rw [if_neg hb]; exact sum_nonneg fun A _ => sum_nonneg fun j _ => ind01 _
      _ = ∑ A ∈ 𝒜, ∑ j : Fin n, ∑ h : κ → Fin n → Bool, Wt q h *
            (if j ∉ A.biUnion (Uf c g) ∧ Q2 c g A j h then 1 else 0) := by
          simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun A _ => ?_; rw [sum_comm]
      _ ≤ ∑ _A ∈ 𝒜, ∑ _j : Fin n, ((v * (t * hmax)).choose θ : ℝ) * q ^ θ :=
          sum_le_sum fun A hA => sum_le_sum fun j _ => hterm A hA j
      _ = _ := by
          rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring
  -- integrating out
  have sp : ∑ c : κ → Fin n → Bool, Wt p c = 1 := Wt_sum p
  have sg : ∑ g : κ → Fin n → Bool, Wt (1 / 2) g = 1 := Wt_sum (1 / 2)
  have sq : ∑ h : κ → Fin n → Bool, Wt q h = 1 := Wt_sum q
  have I_cg : ∀ f : (κ → Fin n → Bool) → (κ → Fin n → Bool) → ℝ,
      ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool,
        Wt p c * Wt (1 / 2) g * Wt q h * f c g
        = ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g * f c g := by
    intro f
    refine sum_congr rfl fun c _ => sum_congr rfl fun g _ => ?_
    rw [show (∑ h : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g * Wt q h * f c g)
        = Wt p c * Wt (1 / 2) g * f c g * ∑ h, Wt q h by
      rw [mul_sum]; exact sum_congr rfl fun h _ => by ring, sq, mul_one]
  have I_c : ∀ f : (κ → Fin n → Bool) → ℝ,
      ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g * f c
        = ∑ c : κ → Fin n → Bool, Wt p c * f c := by
    intro f
    refine sum_congr rfl fun c _ => ?_
    rw [show (∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g * f c) = Wt p c * f c * ∑ g, Wt (1 / 2) g by
      rw [mul_sum]; exact sum_congr rfl fun g _ => by ring, sg, mul_one]
  have I_h : ∀ f : (κ → Fin n → Bool) → ℝ,
      ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool,
        Wt p c * Wt (1 / 2) g * Wt q h * f h = ∑ h : κ → Fin n → Bool, Wt q h * f h := by
    intro f
    have : ∀ c g : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g * Wt q h * f h
        = Wt p c * Wt (1 / 2) g * ∑ h, Wt q h * f h := fun c g => by
      rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
    simp_rw [this, ← sum_mul]
    have h1 : ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g = 1 := by
      simp_rw [← mul_sum, sg, mul_one]; exact sp
    rw [h1, one_mul]
  have T3' : ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g *
      (if B3 c g then 1 else 0) ≤ 𝒜.card * m * (((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1)) := by
    rw [sum_comm]
    calc _ = ∑ g : κ → Fin n → Bool, Wt (1 / 2) g * ∑ c : κ → Fin n → Bool,
            Wt p c * (if B3 c g then 1 else 0) := by
          refine sum_congr rfl fun g _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
      _ ≤ ∑ g : κ → Fin n → Bool, Wt (1 / 2) g *
            (𝒜.card * m * (((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1))) :=
          sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (T3 g) (hWg g)
      _ = _ := by rw [← sum_mul, sg, one_mul]
  have T2' : ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool,
      Wt p c * Wt (1 / 2) g * Wt q h * (if B2 c g h then 1 else 0)
        ≤ 𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ) := by
    calc _ = ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g *
            ∑ h : κ → Fin n → Bool, Wt q h * (if B2 c g h then 1 else 0) := by
          refine sum_congr rfl fun c _ => sum_congr rfl fun g _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
      _ ≤ ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g *
            (𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ)) :=
          sum_le_sum fun c _ => sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (T2 c g) (mul_nonneg (hWp c) (hWg g))
      _ = _ := by
          rw [I_c (fun _ => 𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ)), ← sum_mul, sp,
            one_mul]
  -- assemble
  calc _ ≤ ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool,
          Wt p c * Wt (1 / 2) g * Wt q h *
          ((if B1 c then 1 else 0) + (if Bp (meet c g) then 1 else 0) + (if B1' h then 1 else 0)
            + (if B4 (meet c g) then 1 else 0) + (if B3 c g then 1 else 0)
            + (if B2 c g h then 1 else 0)) :=
        sum_le_sum fun c _ => sum_le_sum fun g _ => sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (hpt c g h) (mul_nonneg (mul_nonneg (hWp c) (hWg g)) (hWq h))
    _ = ∑ c : κ → Fin n → Bool, Wt p c * (if B1 c then 1 else 0)
        + ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g *
            (if Bp (meet c g) then 1 else 0)
        + ∑ h : κ → Fin n → Bool, Wt q h * (if B1' h then 1 else 0)
        + ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g *
            (if B4 (meet c g) then 1 else 0)
        + ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, Wt p c * Wt (1 / 2) g *
            (if B3 c g then 1 else 0)
        + ∑ c : κ → Fin n → Bool, ∑ g : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool,
            Wt p c * Wt (1 / 2) g * Wt q h * (if B2 c g h then 1 else 0) := by
        simp only [mul_add, sum_add_distrib]
        rw [I_cg (fun c _ => if B1 c then 1 else 0), I_c (fun c => if B1 c then 1 else 0),
          I_cg (fun c g => if Bp (meet c g) then 1 else 0), I_h (fun h => if B1' h then 1 else 0),
          I_cg (fun c g => if B4 (meet c g) then 1 else 0), I_cg (fun c g => if B3 c g then 1 else 0)]
    _ ≤ _ := by linarith [T1, Tp, T1', T4, T3', T2']

end MainS
end SuperGap
