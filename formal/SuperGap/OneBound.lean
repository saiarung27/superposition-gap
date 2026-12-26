import SuperGap.OneLimit
/-!
# Counting for Theorem N

A unit with a margin has one of few sign patterns, and for given signs the output depends on `n` real numbers only.
-/
open Finset
noncomputable section
namespace SuperGap.One
variable {d n m : ℕ}

/-- One draw from the weights: a coordinate and a sign. -/
def draw (φ : Fin m → Fin d → ℝ) (a : Fin d × Bool) (j : Fin m) : ℝ := (if a.2 then 1 else -1) * φ j a.1

lemma exp_quad {u : ℝ} (h : |u| ≤ 1) : Real.exp u ≤ 1 + u + u ^ 2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2; linarith

/-- The mean of `exp (l (z - μ))` for one draw. -/
lemma mean_exp {w : Fin d → ℝ} (hw : ∑ q, |w q| = 1) {z : Fin d → ℝ} (hz : ∀ q, |z q| ≤ 1) {l : ℝ} (hl : |l| ≤ 1 / 2) :
    ∑ q, |w q| * Real.exp (l * (z q - ∑ r, |w r| * z r)) ≤ Real.exp (l ^ 2) := by
  set μ := ∑ r, |w r| * z r with hμ
  have hμ1 : |μ| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun q _ => ?_) hw.le)
    rw [abs_mul, abs_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (hz q)
  have h1 : ∀ q, |l * (z q - μ)| ≤ 1 := by
    intro q
    rw [abs_mul]
    have : |z q - μ| ≤ 2 := (abs_sub _ _).trans (by linarith [hz q])
    nlinarith [abs_nonneg l, abs_nonneg (z q - μ)]
  calc _ ≤ ∑ q, |w q| * (1 + l * (z q - μ) + (l * (z q - μ)) ^ 2) := sum_le_sum fun q _ => by gcongr; exact exp_quad (h1 q)
    _ = ∑ q, |w q| + l * (∑ q, |w q| * z q - μ * ∑ q, |w q|) + l ^ 2 * (∑ q, |w q| * z q ^ 2 - 2 * μ * ∑ q, |w q| * z q + μ ^ 2 * ∑ q, |w q|) := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ 1 + l ^ 2 := by
        have h2 : ∑ q, |w q| * z q ^ 2 ≤ 1 := by
          refine le_trans (sum_le_sum fun q _ => ?_) hw.le
          exact mul_le_of_le_one_right (abs_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hz q))
        rw [hw, ← hμ]
        nlinarith [sq_nonneg l, sq_nonneg μ, mul_nonneg (sq_nonneg l) (sq_nonneg μ), mul_le_mul_of_nonneg_left h2 (sq_nonneg l)]
    _ ≤ _ := by linarith [Real.add_one_le_exp (l ^ 2)]

/-- `k` draws whose mean is close to the true value for all features at once. -/
lemma exists_draws {φ : Fin m → Fin d → ℝ} (hφ : ∀ j p, |φ j p| ≤ 1) {w : Fin d → ℝ} (hw : ∑ q, |w q| = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k : ℕ) (hk : 4 * Real.log (2 * m) < k * ε ^ 2) (hm : 0 < m) :
    ∃ a : Fin k → Fin d × Bool, ∀ j, |∑ i, draw φ (a i) j - k * ∑ q, w q * φ j q| < k * ε := by
  set l := ε / 2 with hl
  set z : Fin m → Fin d → ℝ := fun j q => SignType.sign (w q) * φ j q with hz
  have hwz : ∀ j, ∑ q, |w q| * z j q = ∑ q, w q * φ j q := fun j => sum_congr rfl fun q _ => by
    rw [hz]; dsimp only; rw [← mul_assoc, mul_comm |w q|, sign_mul_abs]
  have hs1 : ∀ q, |((SignType.sign (w q) : SignType) : ℝ)| ≤ 1 := by
    intro q; rcases lt_trichotomy (w q) 0 with h' | h' | h' <;> simp [h']
  have hz1 : ∀ j q, |z j q| ≤ 1 := fun j q => by
    rw [hz]; dsimp only; rw [abs_mul]; exact mul_le_one₀ (hs1 q) (abs_nonneg _) (hφ j q)
  set μ : Fin m → ℝ := fun j => ∑ q, |w q| * z j q with hμ
  let Φ : ℕ → (Fin m → ℝ) → ℝ := fun k s => ∑ j, (Real.exp (l * (s j - k * μ j)) + Real.exp (-l * (s j - k * μ j)))
  have hl0 : 0 < l := by rw [hl]; linarith
  have hla : |l| ≤ 1 / 2 := by rw [abs_of_pos hl0, hl]; linarith
  have hstep : ∀ k : ℕ, ∃ a : Fin k → Fin d, (∀ i, w (a i) ≠ 0) ∧ Φ k (fun j => ∑ i, z j (a i)) ≤ 2 * m * Real.exp (l ^ 2) ^ k := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, le_of_eq (by simp [Φ]; ring)⟩
    | succ k ih =>
      obtain ⟨a, ha0, ha⟩ := ih
      by_contra hno
      push Not at hno
      have hall : ∀ q, w q ≠ 0 → 2 * m * Real.exp (l ^ 2) ^ (k + 1) < Φ (k + 1) (fun j => ∑ i, z j (a i) + z j q) := by
        intro q hq
        have := hno (Fin.snoc a q) (fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using hq
          · simpa using ha0 i)
        simpa [Fin.sum_univ_castSucc] using this
      have hsum : ∑ q, |w q| * Φ (k + 1) (fun j => ∑ i, z j (a i) + z j q) ≤ Real.exp (l ^ 2) * Φ k (fun j => ∑ i, z j (a i)) := by
        have e : ∀ l' : ℝ, |l'| ≤ 1 / 2 → l' ^ 2 = l ^ 2 → ∀ j, ∑ q, |w q| * Real.exp (l' * (∑ i, z j (a i) + z j q - ((k + 1 : ℕ) : ℝ) * μ j)) ≤
            Real.exp (l ^ 2) * Real.exp (l' * (∑ i, z j (a i) - k * μ j)) := by
          intro l' hl' hl2 j
          have h1 := mean_exp hw (hz1 j) hl'
          rw [hl2] at h1
          calc _ = (∑ q, |w q| * Real.exp (l' * (z j q - ∑ r, |w r| * z j r))) * Real.exp (l' * (∑ i, z j (a i) - k * μ j)) := by
                rw [sum_mul]; refine sum_congr rfl fun q _ => ?_
                rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
            _ ≤ _ := by gcongr
        calc _ = ∑ j, (∑ q, |w q| * Real.exp (l * (∑ i, z j (a i) + z j q - ((k + 1 : ℕ) : ℝ) * μ j)) +
              ∑ q, |w q| * Real.exp (-l * (∑ i, z j (a i) + z j q - ((k + 1 : ℕ) : ℝ) * μ j))) := by
              simp only [Φ, mul_sum]; rw [sum_comm]
              refine sum_congr rfl fun j _ => ?_
              rw [← sum_add_distrib]; exact sum_congr rfl fun q _ => by ring
          _ ≤ ∑ j, (Real.exp (l ^ 2) * Real.exp (l * (∑ i, z j (a i) - k * μ j)) + Real.exp (l ^ 2) * Real.exp (-l * (∑ i, z j (a i) - k * μ j))) :=
              sum_le_sum fun j _ => add_le_add (e l hla rfl j) (e (-l) (by rwa [abs_neg]) (by ring) j)
          _ = _ := by simp only [Φ, mul_sum]; exact sum_congr rfl fun j _ => by ring
      have hB : Real.exp (l ^ 2) * Φ k (fun j => ∑ i, z j (a i)) ≤ 2 * m * Real.exp (l ^ 2) ^ (k + 1) := by
        calc _ ≤ Real.exp (l ^ 2) * (2 * m * Real.exp (l ^ 2) ^ k) := mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
          _ = _ := by ring
      have hne : ∃ q, w q ≠ 0 := by
        by_contra h'; push Not at h'; simp [h'] at hw
      obtain ⟨q₀, hq₀⟩ := hne
      have hlt : ∑ q, |w q| * (2 * m * Real.exp (l ^ 2) ^ (k + 1)) < ∑ q, |w q| * Φ (k + 1) (fun j => ∑ i, z j (a i) + z j q) := by
        refine sum_lt_sum (fun q _ => ?_) ⟨q₀, mem_univ _, mul_lt_mul_of_pos_left (hall q₀ hq₀) (abs_pos.mpr hq₀)⟩
        by_cases hq : w q = 0
        · simp [hq]
        · exact mul_le_mul_of_nonneg_left (hall q hq).le (abs_nonneg _)
      rw [← sum_mul, hw, one_mul] at hlt
      linarith
  obtain ⟨a, ha0, ha⟩ := hstep k
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i => (a i, decide (0 < w (a i))), fun j => ?_⟩
  have hd : ∀ i, draw φ (a i, decide (0 < w (a i))) j = z j (a i) := by
    intro i
    simp only [draw, hz, decide_eq_true_eq]
    rcases lt_trichotomy (w (a i)) 0 with h' | h' | h'
    · simp [h', not_lt.mpr h'.le]
    · exact absurd h' (ha0 i)
    · simp [h']
  simp only [hd]
  rw [← hwz]
  change |∑ i, z j (a i) - k * μ j| < k * ε
  by_contra hc
  push Not at hc
  have h1 : Real.exp (l * (k * ε)) ≤ Φ k (fun j => ∑ i, z j (a i)) := by
    have h2 : Real.exp (l * (k * ε)) ≤ Real.exp (l * (∑ i, z j (a i) - k * μ j)) + Real.exp (-l * (∑ i, z j (a i) - k * μ j)) := by
      rcases le_abs.mp hc with h' | h'
      · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' hl0.le); linarith [Real.exp_pos (-l * (∑ i, z j (a i) - k * μ j))]
      · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' hl0.le)
        rw [mul_neg, ← neg_mul] at this; linarith [Real.exp_pos (l * (∑ i, z j (a i) - k * μ j))]
    exact h2.trans (single_le_sum (f := fun j => Real.exp (l * (∑ i, z j (a i) - k * μ j)) + Real.exp (-l * (∑ i, z j (a i) - k * μ j)))
      (fun j _ => by positivity) (mem_univ j))
  have h3 := h1.trans ha
  rw [← Real.exp_nat_mul] at h3
  have h4 : Real.exp (l * (k * ε)) ≤ Real.exp (Real.log (2 * m) + k * l ^ 2) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]; exact h3
  have h5 := Real.exp_le_exp.mp h4
  rw [hl] at h5; nlinarith

/-- A sign pattern from `k` draws and one feature that serves as the threshold. -/
def pat (φ : Fin m → Fin d → ℝ) {k : ℕ} (x : (Fin k → Fin d × Bool) × Option (Fin m)) (j : Fin m) : SignType :=
  match x.2 with
  | none => -1
  | some j₀ => if ∑ i, draw φ (x.1 i) j₀ ≤ ∑ i, draw φ (x.1 i) j then 1 else -1

/-- Every unit with a margin has such a pattern. -/
lemma exists_pat {φ : Fin m → Fin d → ℝ} (hφ : ∀ j p, |φ j p| ≤ 1) (hd : 0 < d) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k : ℕ) (hk : 4 * Real.log (2 * m) < k * ε ^ 2) {W : Fin n → Fin d → ℝ} {c : Fin n → ℝ} {i : Fin n}
    (h1 : ∀ j, ε * ∑ q, |W i q| ≤ |lin W c i (φ j)|) (h2 : ∀ j, lin W c i (φ j) ≠ 0) :
    ∃ x : (Fin k → Fin d × Bool) × Option (Fin m), ∀ j, SignType.sign (lin W c i (φ j)) = pat φ x j := by
  classical
  set N := ∑ q, |W i q| with hN
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ => abs_nonneg _
  -- draws that separate the two sides
  have hsep : ∃ a : Fin k → Fin d × Bool, ∀ j j', 0 < lin W c i (φ j) → lin W c i (φ j') < 0 → ∑ t, draw φ (a t) j' < ∑ t, draw φ (a t) j := by
    rcases hN0.lt_or_eq with hN1 | hN1
    · obtain ⟨a, ha⟩ := exists_draws hφ (w := fun q => W i q / N) (by simp only [abs_div, abs_of_pos hN1]; rw [← sum_div, ← hN, div_self hN1.ne']) hε hε1 k hk hm
      refine ⟨a, fun j j' hj hj' => ?_⟩
      have e : ∀ j, ∑ q, W i q / N * φ j q = (lin W c i (φ j) - c i) / N := by
        intro j; rw [lin, add_sub_cancel_right, sum_div]; exact sum_congr rfl fun q _ => by ring
      have a1 := (abs_lt.mp (ha j)).1
      have a2 := (abs_lt.mp (ha j')).2
      rw [e] at a1 a2
      have b1 := h1 j
      have b2 := h1 j'
      rw [abs_of_pos hj] at b1
      rw [abs_of_neg hj'] at b2
      have b3 : 2 * ε ≤ (lin W c i (φ j) - c i) / N - (lin W c i (φ j') - c i) / N := by
        rw [← sub_div, le_div_iff₀ hN1]; linarith
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left b3 hk0]
    · refine ⟨fun _ => (⟨0, hd⟩, true), fun j j' hj hj' => ?_⟩
      have hw : ∀ q, W i q = 0 := fun q => abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hN1.symm q (mem_univ _))
      simp only [lin, hw, zero_mul, sum_const_zero, zero_add] at hj hj'
      linarith
  obtain ⟨a, ha⟩ := hsep
  by_cases hp : ∃ j, 0 < lin W c i (φ j)
  · obtain ⟨j₀, hj₀, hmin⟩ := exists_min_image (univ.filter fun j => 0 < lin W c i (φ j)) (fun j => ∑ t, draw φ (a t) j) (by
      obtain ⟨j, hj⟩ := hp; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
    refine ⟨(a, some j₀), fun j => ?_⟩
    rcases lt_or_gt_of_ne (h2 j) with hj | hj
    · rw [sign_neg hj]
      have := ha j₀ j (mem_filter.mp hj₀).2 hj
      simp [pat, not_le.mpr this]
    · rw [sign_pos hj]
      have := hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩)
      simp [pat, this]
  · push Not at hp
    exact ⟨(a, none), fun j => by rw [sign_neg (lt_of_le_of_ne (hp j) (h2 j))]; rfl⟩

/-- For given signs, at most `m ^ n` permutations can be reached, because only the `n` biases are free. -/
lemma card_linear {φ : Fin m → Fin d → ℝ} (hφ : Function.Injective φ) (g : Fin m × Fin d → Fin n → ℝ) (hm : 0 < m)
    (A : Finset (Equiv.Perm (Fin m))) (hA : ∀ π ∈ A, ∃ c : Fin n → ℝ, ∀ j p, φ (π j) p = ∑ i, g (j, p) i * c i) : A.card ≤ m ^ n := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range g)
  have hfin : b.Finite := (Set.finite_range g).subset hb
  haveI := hfin.fintype
  have hcard : Fintype.card b ≤ n := by
    have := hli.fintype_card_le_finrank
    simpa using this
  have hch : ∀ r : b, ∃ y, g y = r := fun r => hb r.2
  choose y hy using hch
  let code : Equiv.Perm (Fin m) → b → Fin m := fun π r => π (y r).1
  have hinj : Set.InjOn code A := by
    intro π hπ π' hπ' he
    obtain ⟨c, hc⟩ := hA π hπ
    obtain ⟨c', hc'⟩ := hA π' hπ'
    let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, (c i - c' i) • LinearMap.proj i
    have hf : ∀ v, f v = ∑ i, v i * c i - ∑ i, v i * c' i := by
      intro v; simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have h1 : ∀ v ∈ b, f v = 0 := by
      intro v hv
      have h2 := hy ⟨v, hv⟩
      have h3 : π (y ⟨v, hv⟩).1 = π' (y ⟨v, hv⟩).1 := congrFun he ⟨v, hv⟩
      have h4 := hc (y ⟨v, hv⟩).1 (y ⟨v, hv⟩).2
      have h5 := hc' (y ⟨v, hv⟩).1 (y ⟨v, hv⟩).2
      rw [Prod.mk.eta, h2] at h4 h5
      rw [hf]; change ∑ i, v i * c i - ∑ i, v i * c' i = 0
      rw [← h4, ← h5, h3, sub_self]
    have h2 : Submodule.span ℝ (Set.range g) ≤ LinearMap.ker f := by
      rw [← hspan, Submodule.span_le]; exact fun v hv => LinearMap.mem_ker.mpr (h1 v hv)
    refine Equiv.ext fun j => hφ (funext fun p => ?_)
    have h3 := LinearMap.mem_ker.mp (h2 (Submodule.subset_span ⟨(j, p), rfl⟩))
    rw [hf] at h3
    rw [hc j p, hc' j p]; linarith
  calc A.card = (A.image code).card := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (b → Fin m) := card_le_univ _
    _ = m ^ Fintype.card b := by simp
    _ ≤ m ^ n := Nat.pow_le_pow_right hm hcard

open Classical in
/-- **Theorem N, counting form.** At most `(((2 d)^k (m + 1) + 1) m)^n` permutations have a layer of `n` units that computes them and removes all errors of
size at most `ε`, if `k > 4 log (2 m) / ε²`. The map `R` after the activation is the same for all of them. -/
theorem exact_removal_count {φ : Fin m → Fin d → ℝ} (hφi : Function.Injective φ) (hφ : ∀ j p, |φ j p| ≤ 1) (hd : 0 < d) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ) (hk : 4 * Real.log (2 * m) < k * ε ^ 2) (R : Fin d → Fin n → ℝ) :
    (univ.filter fun π : Equiv.Perm (Fin m) => ∃ W c, Solves φ R ε W c π).card ≤ (((2 * d) ^ k * (m + 1) + 1) * m) ^ n := by
  let Code := Option ((Fin k → Fin d × Bool) × Option (Fin m))
  let sg' : Code → Fin m → SignType := fun x j => match x with | none => 0 | some x => pat φ x j
  let g : (Fin n → Code) → Fin m × Fin d → Fin n → ℝ := fun s y i => R y.2 i * (1 + ((sg' (s i) y.1 : SignType) : ℝ)) / 2
  let G : (Fin n → Code) → Finset (Equiv.Perm (Fin m)) := fun s => univ.filter fun π => ∃ c : Fin n → ℝ, ∀ j p, φ (π j) p = ∑ i, g s (j, p) i * c i
  have hsub : (univ.filter fun π : Equiv.Perm (Fin m) => ∃ W c, Solves φ R ε W c π) ⊆ univ.biUnion G := by
    intro π hπ
    obtain ⟨W, c, h⟩ := (mem_filter.mp hπ).2
    obtain ⟨S, hS, hS2⟩ := exists_core h
    have hp : ∀ i, ∃ x : Code, ∀ j, sgn S W c φ i j = sg' x j := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨x, hx⟩ := exists_pat hφ hd hm hε hε1 k hk (fun j => margin hε (hS2 i hi j)) (fun j => hS2 i hi j _ (fun _ => by simpa using hε))
        exact ⟨some x, fun j => by rw [sgn, if_pos hi]; exact hx j⟩
      · exact ⟨none, fun j => by rw [sgn, if_neg hi]⟩
    choose s hs using hp
    refine mem_biUnion.mpr ⟨s, mem_univ _, mem_filter.mpr ⟨mem_univ _, c, fun j p => ?_⟩⟩
    rw [output_eq hε h hS hS2 j p]
    exact sum_congr rfl fun i _ => by rw [hs i j]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (univ : Finset (Fin n → Code)).card * m ^ n := card_biUnion_le_card_mul _ _ _ fun s _ =>
        card_linear hφi (g s) hm _ fun π hπ => (mem_filter.mp hπ).2
    _ = _ := by
        rw [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_prod]
        simp only [Fintype.card_fin, Fintype.card_bool]
        rw [mul_comm d 2, ← mul_pow]

/-- **Theorem N.** If one layer of `n` units with a fixed linear map can compute every permutation of `m ≥ 8` features and remove all errors of size at most `ε`,
in a format with at most `m` numbers of size at most one, then `n ≥ ε² m / (28 log (2 m))`. -/
theorem exact_removal_bound {φ : Fin m → Fin d → ℝ} (hφi : Function.Injective φ) (hφ : ∀ j p, |φ j p| ≤ 1) (hd : 0 < d) (hdm : d ≤ m) (hm : 8 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (R : Fin d → Fin n → ℝ) (h : ∀ π : Equiv.Perm (Fin m), ∃ W c, Solves φ R ε W c π) :
    ε ^ 2 * m ≤ 28 * Real.log (2 * m) * n := by
  classical
  have hmr : (8 : ℝ) ≤ m := by exact_mod_cast hm
  set Λ := Real.log (2 * m) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε3 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  set k := ⌊4 * Λ / ε ^ 2⌋₊ + 1 with hk
  have hk1 : 4 * Λ < k * ε ^ 2 := by
    rw [← div_lt_iff₀ hε2, hk]; push_cast; exact Nat.lt_floor_add_one _
  have hk2 : (k : ℝ) + 2 ≤ 7 * Λ / ε ^ 2 := by
    have h1 : (⌊4 * Λ / ε ^ 2⌋₊ : ℝ) ≤ 4 * Λ / ε ^ 2 := Nat.floor_le (by positivity)
    have h2 : 3 ≤ 3 * Λ / ε ^ 2 := by rw [le_div_iff₀ hε2]; nlinarith
    have h3 : 7 * Λ / ε ^ 2 = 4 * Λ / ε ^ 2 + 3 * Λ / ε ^ 2 := by ring
    rw [hk]; push_cast; linarith
  have h1 := exact_removal_count hφi hφ hd (by omega) hε hε1 k hk1 R
  rw [filter_true_of_mem fun π _ => h π, card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  have h2 : (((2 * d) ^ k * (m + 1) + 1) * m) ^ n ≤ ((2 * m) ^ (k + 2)) ^ n := by
    refine Nat.pow_le_pow_left ?_ n
    have h3 : (2 * d) ^ k ≤ (2 * m) ^ k := Nat.pow_le_pow_left (by omega) k
    have h4 : 1 ≤ (2 * m) ^ k := Nat.one_le_pow _ _ (by omega)
    calc ((2 * d) ^ k * (m + 1) + 1) * m ≤ ((2 * m) ^ k * (m + 1) + (2 * m) ^ k) * m := by gcongr
      _ = (2 * m) ^ k * ((m + 2) * m) := by ring
      _ ≤ (2 * m) ^ k * ((2 * m) * (2 * m)) := by gcongr <;> omega
      _ = _ := by ring
  have h3 : (m.factorial : ℝ) ≤ ((2 * m : ℝ) ^ (k + 2)) ^ n := by exact_mod_cast h1.trans h2
  have h4 : Real.log m.factorial ≤ n * ((k + 2) * Λ) := by
    calc _ ≤ Real.log (((2 * m : ℝ) ^ (k + 2)) ^ n) := Real.log_le_log (by positivity) h3
      _ = _ := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have h5 : (m : ℝ) / 4 * Λ ≤ Real.log m.factorial := by
    have h6 : (m : ℝ) * Real.log m - m ≤ Real.log m.factorial := by
      have : (m : ℝ) ^ m / m.factorial ≤ Real.exp m := by
        have := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m; exact this
      have h7 := Real.log_le_log (by positivity) this
      rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at h7
      linarith
    have h8 : 2 ≤ Real.log m := by
      have : Real.log 8 ≤ Real.log m := Real.log_le_log (by norm_num) hmr
      have h9 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    have h9 : Λ = Real.log 2 + Real.log m := by rw [hΛ, Real.log_mul (by norm_num) (by positivity)]
    have h10 := Real.log_two_lt_d9
    rw [h9]; nlinarith
  have h6 : (m : ℝ) / 4 * Λ ≤ n * (7 * Λ / ε ^ 2 * Λ) := (h5.trans h4).trans (by gcongr)
  have h7 : (m : ℝ) / 4 ≤ n * (7 * Λ / ε ^ 2) := by
    refine le_of_mul_le_mul_right (h6.trans (le_of_eq ?_)) (show 0 < Λ by linarith); ring
  have h8 : ε ^ 2 * ((m : ℝ) / 4) ≤ ε ^ 2 * (n * (7 * Λ / ε ^ 2)) := by gcongr
  have h9 : ε ^ 2 * (n * (7 * Λ / ε ^ 2)) = 7 * Λ * n := by field_simp
  rw [h9] at h8; linarith

end SuperGap.One
