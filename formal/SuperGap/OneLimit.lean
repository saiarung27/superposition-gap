import SuperGap.OneStep
/-!
# Theorem N: one layer cannot remove large errors completely

Suppose one layer of `n` ReLU units and a fixed linear map take every state `φ j`, with an arbitrary error of size at most `ε` in every number, to
exactly `φ (π j)`. If this is possible for every permutation `π` of `m` features then `n` is at least about `ε² m / log m`. The weights may be any
real numbers.
-/
open Finset
noncomputable section
namespace SuperGap.One
variable {d n m : ℕ}

/-- The input of unit `i`. -/
def lin (W : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (i : Fin n) (x : Fin d → ℝ) : ℝ := ∑ q, W i q * x q + c i

/-- One layer that computes `π` and removes all errors of size at most `ε`. -/
def Solves (φ : Fin m → Fin d → ℝ) (R : Fin d → Fin n → ℝ) (ε : ℝ) (W : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ j (x : Fin d → ℝ), (∀ p, |x p - φ j p| ≤ ε) → layerOut R W c x = φ (π j)

lemma lin_add (W : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (i : Fin n) (x u : Fin d → ℝ) (δ : ℝ) :
    lin W c i (fun q => x q + δ * u q) = lin W c i x + δ * ∑ q, W i q * u q := by
  simp only [lin, mul_add, sum_add_distrib, mul_sum]
  have : ∑ q, W i q * (δ * u q) = ∑ q, δ * (W i q * u q) := sum_congr rfl fun q _ => by ring
  rw [this]; ring

lemma layer_abs (R : Fin d → Fin n → ℝ) (W : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (x : Fin d → ℝ) (p : Fin d) :
    layerOut R W c x p = (∑ i, R p i * lin W c i x + ∑ i, R p i * |lin W c i x|) / 2 := by
  rw [layerOut, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  change R p i * relu (lin W c i x) = _
  have : relu (lin W c i x) = (lin W c i x + |lin W c i x|) / 2 := by
    unfold relu; rcases le_total 0 (lin W c i x) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [this]; ring

/-- The units that matter: after removing units that cancel each other, no unit switches inside a box. -/
lemma exists_core {φ : Fin m → Fin d → ℝ} {R : Fin d → Fin n → ℝ} {ε : ℝ} {W : Fin n → Fin d → ℝ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin m)}
    (h : Solves φ R ε W c π) :
    ∃ S : Finset (Fin n), (∀ p x, ∑ i, R p i * |lin W c i x| = ∑ i ∈ S, R p i * |lin W c i x|) ∧
      ∀ i ∈ S, ∀ j x, (∀ p, |x p - φ j p| < ε) → lin W c i x ≠ 0 := by
  classical
  let fam := (univ : Finset (Finset (Fin n))).filter fun S => ∀ p x, ∑ i, R p i * |lin W c i x| = ∑ i ∈ S, R p i * |lin W c i x|
  obtain ⟨S, hS, hmin⟩ := exists_min_image fam card ⟨univ, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩
  have hS' := (mem_filter.mp hS).2
  refine ⟨S, hS', fun i₀ hi₀ j z hz h0 => ?_⟩
  -- the units of `S` that vanish at `z` cancel each other everywhere
  have key : ∀ p x, ∑ i ∈ S.filter (fun i => lin W c i z = 0), R p i * |lin W c i x| = 0 := by
    intro p x
    set u : Fin d → ℝ := fun q => x q - z q with hu
    -- a small step size
    have hev : ∃ δ : ℝ, 0 < δ ∧ (∀ q, |z q - φ j q| + δ * |u q| ≤ ε) ∧ ∀ i ∈ S.filter (fun i => ¬ lin W c i z = 0), δ * |∑ q, W i q * u q| ≤ |lin W c i z| := by
      have h1 : ∀ q : Fin d, ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), |z q - φ j q| + δ * |u q| ≤ ε := by
        intro q
        have : Filter.Tendsto (fun δ : ℝ => |z q - φ j q| + δ * |u q|) (nhdsWithin 0 (Set.Ioi 0)) (nhds (|z q - φ j q| + 0 * |u q|)) :=
          (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        rw [zero_mul, add_zero] at this
        exact (this.eventually (gt_mem_nhds (hz q))).mono fun _ h => le_of_lt h
      have h2 : ∀ i ∈ S.filter (fun i => ¬ lin W c i z = 0), ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ * |∑ q, W i q * u q| ≤ |lin W c i z| := by
        intro i hi
        have : Filter.Tendsto (fun δ : ℝ => δ * |∑ q, W i q * u q|) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * |∑ q, W i q * u q|)) :=
          (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        rw [zero_mul] at this
        exact (this.eventually (gt_mem_nhds (abs_pos.mpr (mem_filter.mp hi).2))).mono fun _ h => le_of_lt h
      have h3 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ := eventually_mem_nhdsWithin
      obtain ⟨δ, h4, h5, h6⟩ := (h3.and ((Filter.eventually_all.mpr h1).and ((Finset.eventually_all _).mpr h2))).exists
      exact ⟨δ, h4, h5, h6⟩
    obtain ⟨δ, hδ, hb1, hb2⟩ := hev
    have hin : ∀ s : ℝ, |s| ≤ δ → ∀ q, |z q + s * u q - φ j q| ≤ ε := by
      intro s hs q
      have e : z q + s * u q - φ j q = (z q - φ j q) + s * u q := by ring
      rw [e]
      refine (abs_add_le _ _).trans (le_trans ?_ (hb1 q))
      rw [abs_mul]; gcongr
    have hval : ∀ s : ℝ, |s| ≤ δ → (∑ i, R p i * lin W c i (fun q => z q + s * u q) + ∑ i ∈ S, R p i * |lin W c i (fun q => z q + s * u q)|) / 2 = φ (π j) p := by
      intro s hs
      rw [← hS', ← layer_abs, h j _ (hin s hs)]
    have v0 := hval 0 (by simpa using hδ.le)
    have v1 := hval δ (by rw [abs_of_pos hδ])
    have v2 := hval (-δ) (by rw [abs_neg, abs_of_pos hδ])
    simp only [lin_add] at v0 v1 v2
    simp only [zero_mul, add_zero] at v0
    have hsum : ∑ i ∈ S, R p i * (|lin W c i z + δ * ∑ q, W i q * u q| + |lin W c i z + -δ * ∑ q, W i q * u q| - 2 * |lin W c i z|) = 0 := by
      have e1 : ∑ i, R p i * (lin W c i z + δ * ∑ q, W i q * u q) + ∑ i, R p i * (lin W c i z + -δ * ∑ q, W i q * u q) = 2 * ∑ i, R p i * lin W c i z := by
        rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
      have e2 : ∑ i ∈ S, R p i * (|lin W c i z + δ * ∑ q, W i q * u q| + |lin W c i z + -δ * ∑ q, W i q * u q| - 2 * |lin W c i z|) =
          ∑ i ∈ S, R p i * |lin W c i z + δ * ∑ q, W i q * u q| + ∑ i ∈ S, R p i * |lin W c i z + -δ * ∑ q, W i q * u q| - 2 * ∑ i ∈ S, R p i * |lin W c i z| := by
        rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [e2]; linarith
    rw [← sum_filter_add_sum_filter_not S (fun i => lin W c i z = 0)] at hsum
    have hz2 : ∑ i ∈ S.filter (fun i => ¬ lin W c i z = 0), R p i * (|lin W c i z + δ * ∑ q, W i q * u q| + |lin W c i z + -δ * ∑ q, W i q * u q| - 2 * |lin W c i z|) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hle := hb2 i hi
      rw [← abs_of_pos hδ, ← abs_mul] at hle
      set a := lin W c i z
      set b := δ * ∑ q, W i q * u q
      have hb := abs_le.mp hle
      have : |a + b| + |a + -δ * ∑ q, W i q * u q| = 2 * |a| := by
        have e : -δ * ∑ q, W i q * u q = -b := by simp [b]
        rw [e]
        rcases le_total 0 a with ha | ha
        · rw [abs_of_nonneg ha] at hb ⊢
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
        · rw [abs_of_nonpos ha] at hb ⊢
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      rw [this]; ring
    rw [hz2, add_zero] at hsum
    have hfin : ∑ i ∈ S.filter (fun i => lin W c i z = 0), R p i * (|lin W c i z + δ * ∑ q, W i q * u q| + |lin W c i z + -δ * ∑ q, W i q * u q| - 2 * |lin W c i z|) =
        (2 * δ) * ∑ i ∈ S.filter (fun i => lin W c i z = 0), R p i * |lin W c i x| := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have h0 := (mem_filter.mp hi).2
      have hx : lin W c i x = ∑ q, W i q * u q := by
        have := lin_add W c i z u 1
        rw [h0, zero_add, one_mul] at this
        rw [← this]; congr 1; funext q; simp [hu]
      rw [h0, hx, zero_add, zero_add, neg_mul, abs_neg, abs_mul, abs_of_pos hδ]; simp; ring
    rw [hfin] at hsum
    rcases mul_eq_zero.mp hsum with h' | h'
    · linarith
    · exact h'
  have hsub : S.filter (fun i => ¬ lin W c i z = 0) ∈ fam := by
    refine mem_filter.mpr ⟨mem_univ _, fun p x => ?_⟩
    rw [hS' p x, ← sum_filter_add_sum_filter_not S (fun i => lin W c i z = 0), key p x, zero_add]
  have h1 := hmin _ hsub
  have h2 : (S.filter (fun i => ¬ lin W c i z = 0)).card < S.card :=
    card_lt_card (filter_ssubset.mpr ⟨i₀, hi₀, by simpa using h0⟩)
  omega

/-- A unit that never switches inside a box has a margin. -/
lemma margin {φ : Fin m → Fin d → ℝ} {ε : ℝ} (hε : 0 < ε) {W : Fin n → Fin d → ℝ} {c : Fin n → ℝ} {i : Fin n} {j : Fin m}
    (h : ∀ x : Fin d → ℝ, (∀ p, |x p - φ j p| < ε) → lin W c i x ≠ 0) : ε * ∑ q, |W i q| ≤ |lin W c i (φ j)| := by
  by_contra hc
  push Not at hc
  set N := ∑ q, |W i q| with hN
  set a := lin W c i (φ j) with ha
  have hN0 : 0 < N := by
    have : 0 ≤ N := sum_nonneg fun _ _ => abs_nonneg _
    rcases this.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hc; exact absurd hc (not_lt.mpr (abs_nonneg _))
  refine h (fun q => φ j q + (-(a / N)) * SignType.sign (W i q)) (fun q => ?_) ?_
  · have h1 : |((SignType.sign (W i q) : SignType) : ℝ)| ≤ 1 := by
      rcases lt_trichotomy (W i q) 0 with h' | h' | h'
      · simp [h']
      · simp [h']
      · simp [h']
    have h2 : |a / N| < ε := by rw [abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]; exact hc
    rw [add_sub_cancel_left, abs_mul, abs_neg]
    calc _ ≤ |a / N| * 1 := by gcongr
      _ < ε := by rwa [mul_one]
  · rw [lin_add]
    have : ∑ q, W i q * ((SignType.sign (W i q) : SignType) : ℝ) = N := sum_congr rfl fun q _ => by rw [mul_comm]; exact sign_mul_self _
    rw [this]; field_simp; ring

/-- The sign of unit `i` on feature `j`; `0` for units that do not matter. -/
def sgn (S : Finset (Fin n)) (W : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (φ : Fin m → Fin d → ℝ) (i : Fin n) (j : Fin m) : SignType :=
  if i ∈ S then SignType.sign (lin W c i (φ j)) else 0

/-- The output depends only on the signs and, linearly, on the biases. -/
lemma output_eq {φ : Fin m → Fin d → ℝ} {R : Fin d → Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) {W : Fin n → Fin d → ℝ} {c : Fin n → ℝ} {π : Equiv.Perm (Fin m)}
    (h : Solves φ R ε W c π) {S : Finset (Fin n)} (hS : ∀ p x, ∑ i, R p i * |lin W c i x| = ∑ i ∈ S, R p i * |lin W c i x|)
    (hS2 : ∀ i ∈ S, ∀ j x, (∀ p, |x p - φ j p| < ε) → lin W c i x ≠ 0) (j : Fin m) (p : Fin d) :
    φ (π j) p = ∑ i, (R p i * (1 + ((sgn S W c φ i j : SignType) : ℝ)) / 2) * c i := by
  -- inside the box every unit is linear
  have hbox : ∀ x : Fin d → ℝ, (∀ q, |x q - φ j q| < ε) → φ (π j) p = ∑ i, (R p i * (1 + ((sgn S W c φ i j : SignType) : ℝ)) / 2) * lin W c i x := by
    intro x hx
    have hSu : ∑ i ∈ S, R p i * |lin W c i x| = ∑ i, if i ∈ S then R p i * |lin W c i x| else 0 := by rw [sum_ite_mem, univ_inter]
    rw [← h j x fun q => (hx q).le, layer_abs, hS, hSu, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold sgn
    split_ifs with hi
    · have hm := margin hε (hS2 i hi j)
      have hd : |lin W c i x - lin W c i (φ j)| ≤ ε * ∑ q, |W i q| := by
        have e : lin W c i x - lin W c i (φ j) = ∑ q, W i q * (x q - φ j q) := by
          simp only [lin, mul_sub, sum_sub_distrib]; ring
        rw [e, mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
        rw [abs_mul, mul_comm]; gcongr; exact (hx q).le
      have hne := hS2 i hi j x hx
      have hd' := abs_le.mp (hd.trans hm)
      rcases lt_trichotomy (lin W c i (φ j)) 0 with h' | h' | h'
      · rw [abs_of_neg h'] at hd'
        have : lin W c i x < 0 := lt_of_le_of_ne (by linarith) hne
        rw [sign_neg h', abs_of_neg this]; simp
      · exact absurd h' (hS2 i hi j _ (fun _ => by simpa using hε))
      · rw [abs_of_pos h'] at hd'
        have : 0 < lin W c i x := lt_of_le_of_ne (by linarith) hne.symm
        rw [sign_pos h', abs_of_pos this, SignType.coe_one]; ring
    · simp; ring
  set g : Fin n → ℝ := fun i => R p i * (1 + ((sgn S W c φ i j : SignType) : ℝ)) / 2 with hg
  -- a linear function that is constant on a box has no linear part
  have hcoef : ∀ q, ∑ i, g i * W i q = 0 := by
    intro q
    have h0 := hbox (φ j) (fun _ => by simpa using hε)
    have h1 := hbox (fun q' => φ j q' + ε / 2 * (if q' = q then 1 else 0)) (fun q' => by
      rw [add_sub_cancel_left]; split_ifs
      · rw [mul_one, abs_of_pos (by linarith)]; linarith
      · simpa using hε)
    rw [h0] at h1
    have h4 : ∀ i, lin W c i (fun q' => φ j q' + ε / 2 * (if q' = q then 1 else 0)) = lin W c i (φ j) + ε / 2 * W i q := by
      intro i; rw [lin_add]; simp
    have h5 : ∑ i, g i * lin W c i (φ j) = ∑ i, g i * lin W c i (fun q' => φ j q' + ε / 2 * (if q' = q then 1 else 0)) := h1
    simp only [h4, mul_add, sum_add_distrib] at h5
    have h2 : ∑ i, g i * (ε / 2 * W i q) = ε / 2 * ∑ i, g i * W i q := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h2] at h5
    have h3 : ε / 2 * ∑ i, g i * W i q = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (by linarith)
  rw [hbox (φ j) (fun _ => by simpa using hε)]
  change ∑ i, g i * lin W c i (φ j) = ∑ i, g i * c i
  have : ∑ i, g i * lin W c i (φ j) = ∑ q, (∑ i, g i * W i q) * φ j q + ∑ i, g i * c i := by
    simp only [lin, mul_add, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm]; simp only [mul_assoc]
  rw [this, sum_eq_zero fun q _ => by rw [hcoef q, zero_mul], zero_add]

end SuperGap.One
