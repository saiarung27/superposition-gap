import SuperGap.ThresholdCLoad
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Theorem C, assembled: the failure probability of the actual network

Random output code `c` (Bernoulli `p`) and random input code `h` (Bernoulli `q`), independent.
Chosen positions: the cyclic rule `firstS s (off k)` applied to the target column `c (π k)`.
The network is `yout` from `ThresholdC.lean` with hidden threshold `θ` and output weight `w`.

`thresholdC_main` bounds the probability that the network decodes some active set `A ∈ 𝒜`
wrongly by the sum of the five error terms of the paper proof. Showing that this sum tends to 0
for the asymptotic choice of parameters is elementary arithmetic, done on paper.
-/

section Main
variable {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ]
open Classical

/-- Support of a column. -/
def supp (x : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => x i = true

lemma ind_supp (x : Fin n → Bool) : ind (supp x) = x := by
  funext i; simp [ind, supp]

lemma card_supp (x : Fin n → Bool) : (supp x).card = ones x := rfl

/-- Chosen positions of feature `k`. -/
def Uc (s : ℕ) (off : κ → Fin n) (π : Equiv.Perm κ) (c : κ → Fin n → Bool) (k : κ) :
    Finset (Fin n) := firstS s (off k) (c (π k))

/-- The network decodes the active set `A` correctly. -/
def Correct (s θ : ℕ) (w : ℤ) (off : κ → Fin n) (π : Equiv.Perm κ) (c h : κ → Fin n → Bool)
    (A : Finset κ) : Prop :=
  ∀ j, thr (yout (Uc s off π c) (fun k => supp (h k)) θ w A) (c j) ↔ j ∈ A.image π

lemma row_card_le (U : κ → Finset (Fin n)) (h : κ → Fin n → Bool) (j : Fin n) (hmax : ℕ)
    (hh : ∀ k, ones (h k) ≤ hmax) :
    (row U (fun k => supp (h k)) j).card ≤ (univ.filter fun k => j ∈ U k).card * hmax := by
  unfold row
  refine card_biUnion_le.trans ?_
  calc ∑ k ∈ univ.filter (fun k => j ∈ U k), (supp (h k)).card
      ≤ ∑ _k ∈ univ.filter (fun k => j ∈ U k), hmax := sum_le_sum fun k _ => hh k
    _ = _ := by rw [sum_const, smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- **Theorem C, assembled.** -/
theorem thresholdC_main {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {s θ hmax ℓ u r₀ t v F : ℕ} {w : ℤ} (off : κ → Fin n)
    (hF : ∀ o, (univ.filter fun k => off k = o).card ≤ F) (π : Equiv.Perm κ)
    (𝒜 : Finset (Finset κ)) (h𝒜 : ∀ A ∈ 𝒜, A.card ≤ v)
    (hw1 : (u : ℤ) ≤ 2 * s * w) (hw2 : (2 * r₀ : ℤ) * w < ℓ) (hw0 : 0 < w)
    (hℓ : 0 < ℓ) (hsℓ : s ≤ ℓ) :
    ∑ c : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool, Wt p c * Wt q h *
        (if ∃ A ∈ 𝒜, ¬ Correct s θ w off π c h A then 1 else 0)
      ≤ Fintype.card κ * (∑ x : Fin n → Bool, wt p x * (if ones x < ℓ then 1 else 0)
            + ∑ x : Fin n → Bool, wt p x * (if u < ones x then 1 else 0))
        + Fintype.card κ * (∑ x : Fin n → Bool, wt q x * (if ones x < θ then 1 else 0)
            + ∑ x : Fin n → Bool, wt q x * (if hmax < ones x then 1 else 0))
        + n * (Real.exp (F * s) / 2 ^ t)
        + 𝒜.card * Fintype.card κ * (((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1))
        + 𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ) := by
  set m := Fintype.card κ
  set U := Uc s off π
  set B1 : (κ → Fin n → Bool) → Prop := fun c => ∃ j, ones (c j) < ℓ ∨ u < ones (c j)
  set B1' : (κ → Fin n → Bool) → Prop := fun h => ∃ k, ones (h k) < θ ∨ hmax < ones (h k)
  set B4 : (κ → Fin n → Bool) → Prop := fun c => ∃ j : Fin n, t ≤ load s off π c j
  set B3 : (κ → Fin n → Bool) → Prop := fun c => ∃ A ∈ 𝒜, ∃ j, j ∉ A.image π ∧
    r₀ + 1 ≤ ((univ.filter fun i => c j i = true) ∩ A.biUnion fun k => firstS s (off k) (c (π k))).card
  set Q2 : (κ → Fin n → Bool) → Finset κ → Fin n → (κ → Fin n → Bool) → Prop := fun c A j h =>
    θ ≤ ∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩ row (U c) (fun k => supp (h k)) j).card ∧
      (row (U c) (fun k => supp (h k)) j).card ≤ t * hmax
  set B2 : (κ → Fin n → Bool) → (κ → Fin n → Bool) → Prop := fun c h =>
    ∃ A ∈ 𝒜, ∃ j, j ∉ A.biUnion (U c) ∧ Q2 c A j h
  have hWp : ∀ c : κ → Fin n → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg hp0 hp1 _
  have hWq : ∀ h : κ → Fin n → Bool, 0 ≤ Wt q h := fun h => prod_nonneg fun k _ => wt_nonneg hq0 hq1 _
  have ind01 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by
    split_ifs <;> norm_num
  -- Step A: on the good events every active set decodes correctly
  have hgood : ∀ c h, ¬ B1 c → ¬ B1' h → ¬ B4 c → ¬ B3 c → ¬ B2 c h →
      ∀ A ∈ 𝒜, Correct s θ w off π c h A := by
    intro c h n1 n1' n4 n3 n2 A hA j
    simp only [B1, not_exists, not_or, not_lt] at n1
    simp only [B1', not_exists, not_or, not_lt] at n1'
    simp only [B4, not_exists, not_le] at n4
    have hE2 : ∀ j', j' ∉ A.biUnion (U c) →
        aval (U c) (fun k => supp (h k)) A j' < θ := by
      intro j' hj'
      by_contra hge; push_neg at hge
      apply n2
      refine ⟨A, hA, j', hj', ?_, ?_⟩
      · rw [aval_eq] at hge
        have : (θ : ℤ) ≤ ((∑ k ∈ A, ((univ.filter fun i => h k i = true) ∩
            row (U c) (fun k => supp (h k)) j').card : ℕ) : ℤ) := by push_cast; exact hge
        exact_mod_cast this
      · refine (row_card_le (U c) h j' hmax fun k => (n1' k).2).trans ?_
        exact Nat.mul_le_mul_right hmax (le_of_lt (n4 j'))
    have hdec := decode_correct (fun j => supp (c j)) π (U c) (fun k => supp (h k))
      (K := θ) (s := s) (r₀ := r₀) (ℓ := ℓ) (u := u) (w := w)
      (fun k => (n1' k).1) (fun k => firstS_sub s (off k) (c (π k)))
      (fun k => card_firstS_ge s (off k) (c (π k)) (hsℓ.trans (n1 (π k)).1)) A
      (fun j => (n1 j).1) (fun j => (n1 j).2) hE2
      (fun j hj => by
        by_contra hc; push_neg at hc
        exact n3 ⟨A, hA, j, hj, hc⟩)
      hw1 hw2 hw0 hℓ j
    rw [ind_supp] at hdec
    exact hdec
  -- pointwise bound on the failure indicator
  have hpt : ∀ c h, (if ∃ A ∈ 𝒜, ¬ Correct s θ w off π c h A then (1 : ℝ) else 0)
      ≤ (if B1 c then 1 else 0) + (if B1' h then 1 else 0) + (if B4 c then 1 else 0)
        + (if B3 c then 1 else 0) + (if B2 c h then 1 else 0) := by
    intro c h
    by_cases hf : ∃ A ∈ 𝒜, ¬ Correct s θ w off π c h A
    · rw [if_pos hf]
      obtain ⟨A, hA, hnc⟩ := hf
      by_cases g1 : B1 c
      · rw [if_pos g1]; split_ifs <;> norm_num
      by_cases g1' : B1' h
      · rw [if_pos g1']; split_ifs <;> norm_num
      by_cases g4 : B4 c
      · rw [if_pos g4]; split_ifs <;> norm_num
      by_cases g3 : B3 c
      · rw [if_pos g3]; split_ifs <;> norm_num
      by_cases g2 : B2 c h
      · rw [if_pos g2]; split_ifs <;> norm_num
      exact absurd (hgood c h g1 g1' g4 g3 g2 A hA) hnc
    · rw [if_neg hf]; split_ifs <;> norm_num
  -- the five terms
  have hsumq : ∑ h : κ → Fin n → Bool, Wt q h = 1 := Wt_sum q
  have hsump : ∑ c : κ → Fin n → Bool, Wt p c = 1 := Wt_sum p
  have T1 : ∑ c : κ → Fin n → Bool, Wt p c * (if B1 c then 1 else 0)
      ≤ m * (∑ x : Fin n → Bool, wt p x * (if ones x < ℓ then 1 else 0)
            + ∑ x : Fin n → Bool, wt p x * (if u < ones x then 1 else 0)) := by
    convert E1_union (κ := κ) hp0 hp1 ℓ u using 1
  have T1' : ∑ h : κ → Fin n → Bool, Wt q h * (if B1' h then 1 else 0)
      ≤ m * (∑ x : Fin n → Bool, wt q x * (if ones x < θ then 1 else 0)
            + ∑ x : Fin n → Bool, wt q x * (if hmax < ones x then 1 else 0)) := by
    convert E1_union (κ := κ) hq0 hq1 θ hmax using 1
  have T4 : ∑ c : κ → Fin n → Bool, Wt p c * (if B4 c then 1 else 0)
      ≤ n * (Real.exp (F * s) / 2 ^ t) := by
    calc _ ≤ ∑ c : κ → Fin n → Bool, Wt p c * ∑ j : Fin n, (if t ≤ load s off π c j then (1 : ℝ) else 0) := by
          refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hWp c)
          by_cases hb : B4 c
          · rw [if_pos hb]; obtain ⟨j, hj⟩ := hb
            have := single_le_sum (f := fun j => if t ≤ load s off π c j then (1 : ℝ) else 0)
              (fun j _ => ind01 _) (mem_univ j)
            simpa [hj] using this
          · rw [if_neg hb]; exact sum_nonneg fun j _ => ind01 _
      _ = ∑ j : Fin n, ∑ c : κ → Fin n → Bool, Wt p c * (if t ≤ load s off π c j then 1 else 0) := by
          simp_rw [mul_sum]; rw [sum_comm]
      _ ≤ ∑ _j : Fin n, Real.exp (F * s) / 2 ^ t :=
          sum_le_sum fun j _ => load_tail hp0 hp1 s off F hF π j t
      _ = n * (Real.exp (F * s) / 2 ^ t) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have T3 : ∑ c : κ → Fin n → Bool, Wt p c * (if B3 c then 1 else 0)
      ≤ 𝒜.card * m * (((v * s).choose (r₀ + 1) : ℝ) * p ^ (r₀ + 1)) := by
    convert E3_union (κ := κ) hp0 hp1 π (fun k x => firstS s (off k) x)
      (s := s) (v := v) (r := r₀ + 1) (fun k x => card_firstS_le s (off k) x) 𝒜 h𝒜 using 1
  have T2 : ∀ c : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool, Wt q h * (if B2 c h then 1 else 0)
      ≤ 𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ) := by
    intro c
    have hterm : ∀ A ∈ 𝒜, ∀ j : Fin n, ∑ h : κ → Fin n → Bool, Wt q h *
        (if j ∉ A.biUnion (U c) ∧ Q2 c A j h then 1 else 0)
          ≤ ((v * (t * hmax)).choose θ : ℝ) * q ^ θ := by
      intro A hA j
      by_cases hj : j ∈ A.biUnion (U c)
      · have : ∀ h : κ → Fin n → Bool, Wt q h * (if j ∉ A.biUnion (U c) ∧ Q2 c A j h then (1 : ℝ) else 0) = 0 :=
          fun h => by rw [if_neg (fun hh => hh.1 hj), mul_zero]
        simp_rw [this]; rw [sum_const_zero]; positivity
      · have hdep : ∀ h h' : κ → Fin n → Bool, (∀ k, k ∉ A → h k = h' k) →
            row (U c) (fun k => supp (h k)) j = row (U c) (fun k => supp (h' k)) j := by
          intro h h' e
          unfold row
          refine biUnion_congr rfl fun k hk => ?_
          have hkA : k ∉ A := fun hkA => hj (mem_biUnion.mpr ⟨k, hkA, (mem_filter.mp hk).2⟩)
          simp only [e k hkA]
        have := E2_bound hq0 hq1 A (fun h => row (U c) (fun k => supp (h k)) j) hdep θ (t * hmax)
        refine le_trans (le_of_eq ?_) (this.trans ?_)
        · refine sum_congr rfl fun h _ => ?_
          congr 1
          exact if_congr ⟨fun hh => hh.2, fun hh => ⟨hj, hh⟩⟩ rfl rfl
        · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 θ)
          exact_mod_cast Nat.choose_le_choose θ (Nat.mul_le_mul_right _ (h𝒜 A hA))
    calc _ ≤ ∑ h : κ → Fin n → Bool, Wt q h * ∑ A ∈ 𝒜, ∑ j : Fin n,
            (if j ∉ A.biUnion (U c) ∧ Q2 c A j h then (1 : ℝ) else 0) := by
          refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hWq h)
          by_cases hb : B2 c h
          · rw [if_pos hb]; obtain ⟨A, hA, j, hj⟩ := hb
            have h1 : (1 : ℝ) ≤ ∑ j' : Fin n, (if j' ∉ A.biUnion (U c) ∧ Q2 c A j' h then 1 else 0) := by
              have := single_le_sum (f := fun j' => if j' ∉ A.biUnion (U c) ∧ Q2 c A j' h then (1 : ℝ) else 0)
                (fun j' _ => ind01 _) (mem_univ j)
              simpa [hj] using this
            exact h1.trans (single_le_sum (f := fun A => ∑ j' : Fin n,
              (if j' ∉ A.biUnion (U c) ∧ Q2 c A j' h then (1 : ℝ) else 0))
              (fun A _ => sum_nonneg fun j _ => ind01 _) hA)
          · rw [if_neg hb]; exact sum_nonneg fun A _ => sum_nonneg fun j _ => ind01 _
      _ = ∑ A ∈ 𝒜, ∑ j : Fin n, ∑ h : κ → Fin n → Bool, Wt q h *
            (if j ∉ A.biUnion (U c) ∧ Q2 c A j h then 1 else 0) := by
          simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun A _ => ?_; rw [sum_comm]
      _ ≤ ∑ _A ∈ 𝒜, ∑ _j : Fin n, ((v * (t * hmax)).choose θ : ℝ) * q ^ θ :=
          sum_le_sum fun A hA => sum_le_sum fun j _ => hterm A hA j
      _ = _ := by rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring
  -- assemble
  calc _ ≤ ∑ c : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool, Wt p c * Wt q h *
          ((if B1 c then 1 else 0) + (if B1' h then 1 else 0) + (if B4 c then 1 else 0)
            + (if B3 c then 1 else 0) + (if B2 c h then 1 else 0)) :=
        sum_le_sum fun c _ => sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (hpt c h) (mul_nonneg (hWp c) (hWq h))
    _ = ∑ c : κ → Fin n → Bool, Wt p c * (if B1 c then 1 else 0)
        + ∑ h : κ → Fin n → Bool, Wt q h * (if B1' h then 1 else 0)
        + ∑ c : κ → Fin n → Bool, Wt p c * (if B4 c then 1 else 0)
        + ∑ c : κ → Fin n → Bool, Wt p c * (if B3 c then 1 else 0)
        + ∑ c : κ → Fin n → Bool, Wt p c * ∑ h : κ → Fin n → Bool, Wt q h * (if B2 c h then 1 else 0) := by
        simp only [mul_add, sum_add_distrib]
        have e1 : ∀ (f : (κ → Fin n → Bool) → ℝ),
            ∑ c : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool, Wt p c * Wt q h * f c
              = ∑ c : κ → Fin n → Bool, Wt p c * f c := by
          intro f; refine sum_congr rfl fun c _ => ?_
          rw [show (∑ h : κ → Fin n → Bool, Wt p c * Wt q h * f c) = Wt p c * f c * ∑ h, Wt q h by
            rw [mul_sum]; refine sum_congr rfl fun h _ => by ring, hsumq, mul_one]
        have e2 : ∀ (f : (κ → Fin n → Bool) → ℝ),
            ∑ c : κ → Fin n → Bool, ∑ h : κ → Fin n → Bool, Wt p c * Wt q h * f h
              = ∑ h : κ → Fin n → Bool, Wt q h * f h := by
          intro f
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [show (∑ c : κ → Fin n → Bool, Wt p c * Wt q h * f h) = Wt q h * f h * ∑ c, Wt p c by
            rw [mul_sum]; refine sum_congr rfl fun c _ => by ring, hsump, mul_one]
        rw [e1 (fun c => if B1 c then 1 else 0), e2 (fun h => if B1' h then 1 else 0),
          e1 (fun c => if B4 c then 1 else 0), e1 (fun c => if B3 c then 1 else 0)]
        congr 1
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun h _ => by ring
    _ ≤ _ := by
        have T2' : ∑ c : κ → Fin n → Bool, Wt p c * ∑ h : κ → Fin n → Bool, Wt q h * (if B2 c h then 1 else 0)
            ≤ 𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ) := by
          calc _ ≤ ∑ c : κ → Fin n → Bool, Wt p c * (𝒜.card * n * (((v * (t * hmax)).choose θ : ℝ) * q ^ θ)) :=
                sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (T2 c) (hWp c)
            _ = _ := by rw [← sum_mul, hsump, one_mul]
        linarith [T1, T1', T4, T3, T2']

end Main
end SuperGap
