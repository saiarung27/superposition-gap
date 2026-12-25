import SuperGap.TypicalStep
/-!
# Theorem I: one layer fails for most permutations, also with noise and with changing formats

States are integers in a window of width `K` at every neuron (`b` bits: `K = 2^b`). Weights are arbitrary reals.
-/
open Finset MeasureTheory
namespace SuperGap.Typ
variable {m n : ℕ}

/-! ## What counts as a one-layer step -/

/-- An exact step: one layer with monotone activations and real weights maps `φ j` to `ψ (π j)` for every `j`. -/
def Exact (φ ψ : Fin m → Fin n → ℤ) (π : Equiv.Perm (Fin m)) : Prop :=
  ∃ (σ : Fin n → ℝ → ℝ) (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ), (∀ i, Monotone (σ i)) ∧
    ∀ j i, (ψ (π j) i : ℝ) = σ i (∑ p, W i p * φ j p + b i)

/-- A noisy step: random noise `η` of any distribution, the same for all features, is added to the state; for every feature every
output neuron is within `1/2` of its target with probability more than `1/2`. -/
def Noisy (φ ψ : Fin m → Fin n → ℤ) (π : Equiv.Perm (Fin m)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (η : Ω → Fin n → ℝ)
    (σ : Fin n → ℝ → ℝ) (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ), (∀ p, Measurable fun ω => η ω p) ∧ (∀ i, Monotone (σ i)) ∧
    ∀ j i, 1 / 2 < μ.real {ω | |σ i (∑ p, W i p * (φ j p + η ω p) + b i) - ψ (π j) i| < 1 / 2}

lemma Exact.ord {φ ψ : Fin m → Fin n → ℤ} {π : Equiv.Perm (Fin m)} (h : Exact φ ψ π) : Ord φ ψ π := by
  obtain ⟨σ, W, b, hσ, hW⟩ := h
  refine ⟨W, fun i j k hjk => ?_⟩
  have h1 : (ψ (π j) i : ℝ) < ψ (π k) i := by exact_mod_cast hjk
  rw [hW, hW] at h1
  have := (hσ i).reflect_lt h1; linarith

lemma Exact.noisy {φ ψ : Fin m → Fin n → ℤ} {π : Equiv.Perm (Fin m)} (h : Exact φ ψ π) : Noisy φ ψ π := by
  obtain ⟨σ, W, b, hσ, hW⟩ := h
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ _ => 0, σ, W, b, fun _ => measurable_const, hσ, fun j i => ?_⟩
  have : {ω : Unit | |σ i (∑ p, W i p * (φ j p + 0) + b i) - ψ (π j) i| < 1 / 2} = Set.univ := by
    ext; simp [hW j i]
  rw [this]; simp; norm_num

lemma Noisy.ord {φ ψ : Fin m → Fin n → ℤ} {π : Equiv.Perm (Fin m)} (h : Noisy φ ψ π) : Ord φ ψ π := by
  obtain ⟨Ω, _, μ, _, η, σ, W, b, hη, hσ, hW⟩ := h
  refine ⟨W, fun i j k hjk => ?_⟩
  by_contra hcon
  push Not at hcon
  have hz : (ψ (π j) i : ℝ) + 1 ≤ ψ (π k) i := by exact_mod_cast hjk
  set A : Fin m → Set Ω := fun j => {ω | |σ i (∑ p, W i p * (φ j p + η ω p) + b i) - ψ (π j) i| < 1 / 2}
  have hmeas : ∀ j, MeasurableSet (A j) := by
    intro j
    have h1 : Measurable fun ω => ∑ p, W i p * (φ j p + η ω p) + b i :=
      (Finset.measurable_fun_sum _ fun p _ => ((hη p).const_add _).const_mul _).add_const _
    have h2 := ((hσ i).measurable.comp h1).sub_const (ψ (π j) i : ℝ)
    exact measurableSet_lt (measurable_norm.comp h2) measurable_const
  have hd : Disjoint (A j) (A k) := by
    rw [Set.disjoint_left]; intro ω h1 h2
    simp only [A, Set.mem_ofPred_eq] at h1 h2
    have h1' := (abs_lt.mp h1).2; have h2' := (abs_lt.mp h2).1
    have h3 : σ i (∑ p, W i p * (φ k p + η ω p) + b i) ≤ σ i (∑ p, W i p * (φ j p + η ω p) + b i) := by
      apply hσ i; simp only [mul_add, sum_add_distrib]; linarith
    linarith
  have h1 := measureReal_union hd (hmeas k) (μ := μ)
  have h2 : μ.real (A j ∪ A k) ≤ 1 := measureReal_le_one
  have h3 := hW j i; have h4 := hW k i
  change 1 / 2 < μ.real (A j) at h3
  change 1 / 2 < μ.real (A k) at h4
  linarith

/-! ## The regime -/

/-- `c` is a median at every unit. -/
def Med (φ : Fin m → Fin n → ℤ) (c : Fin n → ℤ) : Prop := ∀ i, (∃ j, φ j i = c i) ∧
  2 * (univ.filter fun j => c i < φ j i).card ≤ m ∧ 2 * (univ.filter fun j => φ j i < c i).card ≤ m

lemma exists_med (hm : 0 < m) (φ : Fin m → Fin n → ℤ) : ∃ c, Med φ c := by
  choose c hc using fun i => exists_median hm fun j => φ j i
  refine ⟨c, fun i => ⟨?_, (hc i).2⟩⟩
  simpa using (hc i).1

/-- Entries of `φ` lie in a window of width `K` at every unit. -/
def Range (φ : Fin m → Fin n → ℤ) (K : ℕ) : Prop := ∀ j k i, |φ j i - φ k i| ≤ K

lemma Range.med {φ : Fin m → Fin n → ℤ} {K : ℕ} (h : Range φ K) {c : Fin n → ℤ} (hc : Med φ c) (j : Fin m) (i : Fin n) :
    |φ j i - c i| ≤ K := by
  obtain ⟨k, hk⟩ := (hc i).1; rw [← hk]; exact h j k i

lemma small_sets {x : ℝ} (hx : 1 ≤ x) (h120 : 120 ≤ x ^ (1 / 10 : ℝ)) {d nn : ℝ} (hd : 0 ≤ d) (hnn : 0 ≤ nn)
    (hn : nn ≤ x ^ (3 / 5 : ℝ)) (h : d * Real.log 2 ≤ nn * (4 * Real.log x) + Real.log x / 8) : d ≤ x ^ (3 / 4 : ℝ) := by
  have h0 : 0 < x := by linarith
  have hl := Real.log_le_rpow_div h0.le (ε := 1 / 20) (by norm_num)
  have hl' : Real.log x ≤ 20 * x ^ (1 / 20 : ℝ) := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 := Real.log_two_gt_d9
  have a1 : nn * (4 * Real.log x) ≤ 80 * x ^ (13 / 20 : ℝ) := by
    calc _ ≤ x ^ (3 / 5 : ℝ) * (4 * (20 * x ^ (1 / 20 : ℝ))) := by gcongr
      _ = 80 * (x ^ (3 / 5 : ℝ) * x ^ (1 / 20 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add h0]; norm_num
  have a2 : x ^ (1 / 20 : ℝ) ≤ x ^ (13 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have a3 : x ^ (3 / 4 : ℝ) = x ^ (13 / 20 : ℝ) * x ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add h0]; norm_num
  have a4 : 0 < x ^ (13 / 20 : ℝ) := by positivity
  have a5 : 120 * x ^ (13 / 20 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by rw [a3]; nlinarith
  nlinarith

/-- Threshold sets are so small that each costs `(log m)/4` per member. -/
lemma price {m n K : ℕ} (h120 : 120 ≤ (m : ℝ) ^ (1 / 10 : ℝ)) (hm : 2 ≤ m) (hKm : K ≤ m) (hn : (n : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ))
    {δ : ℝ} (hδ : 2 * (m : ℝ) ^ (-(1 / 8) : ℝ) ≤ δ) {d : ℕ} (hd : 2 * d ≤ m)
    (h : δ * m.choose d ≤ (2 * (K * m) + 1) ^ n) : d * (Real.log m / 4) ≤ Real.log (m.choose d) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < m := by linarith
  have hKm' : (K : ℝ) ≤ m := by exact_mod_cast hKm
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd' : 2 * (d : ℝ) ≤ m := by exact_mod_cast hd
  have hC := pow_le_choose' d m hd0 (by omega)
  have hC0 : (0 : ℝ) < m.choose d := lt_of_lt_of_le (by positivity) hC
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hlog : d * Real.log (m / d) ≤ Real.log (m.choose d) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hC
  have h2 : Real.log 2 ≤ Real.log (m / d) := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hd0']; exact hd')
  have h3 : -(Real.log m / 8) ≤ Real.log δ := by
    have : Real.log ((m : ℝ) ^ (-(1 / 8) : ℝ)) ≤ Real.log δ :=
      Real.log_le_log (by positivity) (le_trans (by have : 0 < (m : ℝ) ^ (-(1 / 8) : ℝ) := by positivity
                                                    linarith) hδ)
    rw [Real.log_rpow h0] at this; linarith
  have h4 : Real.log δ + Real.log (m.choose d) ≤ n * (4 * Real.log m) := by
    rw [← Real.log_mul hδ0.ne' hC0.ne']
    calc _ ≤ Real.log ((2 * (K * m) + 1) ^ n) := Real.log_le_log (by positivity) h
      _ = n * Real.log (2 * (K * m) + 1) := by rw [Real.log_pow]
      _ ≤ n * Real.log ((m : ℝ) ^ 4) := by
          gcongr
          have : (K : ℝ) * m ≤ m * m := by gcongr
          have b : (4 : ℝ) ≤ m * m := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right b (mul_self_nonneg (m : ℝ))]
      _ = _ := by rw [Real.log_pow]; norm_num
  have h5 : d ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    refine small_sets (by linarith) h120 hd0'.le (Nat.cast_nonneg n) hn ?_
    have := mul_le_mul_of_nonneg_left h2 hd0'.le
    linarith
  have h6 : Real.log m / 4 ≤ Real.log (m / d) := by
    have e : (m : ℝ) ^ (1 / 4 : ℝ) ≤ m / d := by
      rw [le_div_iff₀ hd0']
      calc _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by gcongr
        _ = m := by rw [← Real.rpow_add h0]; norm_num
    have := Real.log_le_log (by positivity) e
    rw [Real.log_rpow h0] at this; linarith
  calc _ ≤ d * Real.log (m / d) := by gcongr
    _ ≤ _ := hlog

/-- The set of permutations that have a one-layer step (in the weak sense `Ord`). -/
noncomputable def good (φ ψ : Fin m → Fin n → ℤ) : Finset (Equiv.Perm (Fin m)) := by
  classical exact univ.filter fun π => Ord φ ψ π

lemma mem_good {φ ψ : Fin m → Fin n → ℤ} {π : Equiv.Perm (Fin m)} : π ∈ good φ ψ ↔ Ord φ ψ π := by simp [good]

/-- **One layer divides the mass by about `m log² m / (L² n²)`.** -/
theorem mass_decay {K : ℕ} (h120 : 120 ≤ (m : ℝ) ^ (1 / 10 : ℝ)) (hm : 2 ≤ m) (hKm : K ≤ m)
    (hn : (n : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ)) (hn0 : 0 < n) {φ ψ : Fin m → Fin n → ℤ} (hK : Range φ K) {c c' : Fin n → ℤ} (hc : Med φ c)
    (hc' : Med ψ c') {δ : ℝ} (hδ : 2 * (m : ℝ) ^ (-(1 / 8) : ℝ) ≤ δ) (hP : δ * m.factorial ≤ (good φ ψ).card) (hS : 0 < mass φ c) :
    δ * m * Real.log m ^ 2 * mass ψ c' ≤ 256 * (Real.log (2 * K + 1) + 3) ^ 2 * n ^ 2 * mass φ c := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < m := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hk := hK.med hc
  have hg : ∀ π ∈ good φ ψ, Ord φ ψ π := fun π h => mem_good.mp h
  have := mass_step (c := c) (c' := c') hn0 (by omega) hk _ hg (Λ := Real.log m / 4) hδ0 hP hS (by positivity) (by
      have a : Real.log (2 / δ) ≤ Real.log ((m : ℝ) ^ (1 / 8 : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ hδ0]
        calc (2 : ℝ) = (m : ℝ) ^ (1 / 8 : ℝ) * (2 * (m : ℝ) ^ (-(1 / 8) : ℝ)) := by
              rw [mul_left_comm, ← Real.rpow_add h0]; norm_num
          _ ≤ _ := by gcongr
      rw [Real.log_rpow h0] at a; linarith)
    (fun i => price h120 hm hKm hn hδ (hc' i).2.1 (unit_crude hk _ _ (fun π hπ => (hg π hπ).cut_up i _) hP))
    (fun i => price h120 hm hKm hn hδ (hc' i).2.2 (unit_crude hk _ _ (fun π hπ => (hg π hπ).cut_lo i _) hP))
  linarith

lemma le_mass {φ : Fin m → Fin n → ℤ} (hφ : Function.Injective φ) (c : Fin n → ℤ) : m ≤ mass φ c + 1 := by
  classical
  have h1 : (univ.filter fun j => dev φ c j = 0).card ≤ 1 := by
    rw [card_le_one]
    intro j hj k hk
    simp only [mem_filter, mem_univ, true_and, dev, card_eq_zero, filter_eq_empty_iff, not_not] at hj hk
    exact hφ (funext fun i => (hj trivial).trans (hk trivial).symm)
  have h2 : (univ.filter fun j => ¬ dev φ c j = 0).card ≤ mass φ c := by
    rw [card_filter, mass]
    exact sum_le_sum fun j _ => by split_ifs <;> omega
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => dev φ c j = 0)
  rw [card_univ, Fintype.card_fin] at h3
  omega

/-- A size from which everything above holds. -/
lemma large {m : ℕ} (h : (120 : ℝ) ^ (10 : ℕ) ≤ m) : 120 ≤ (m : ℝ) ^ (1 / 10 : ℝ) ∧ 2 ≤ m := by
  constructor
  · calc (120 : ℝ) = ((120 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  · have : (2 : ℝ) ≤ m := le_trans (by norm_num) h
    exact_mod_cast this

/-- **Theorem I, explicit form.** Let `δ` be the fraction of the permutations that one layer can do on the format `φ`, with
integer states in a window of width `K ≤ m`. For `m ≥ 120¹⁰` either `δ < 2 m^(-1/8)` or
`δ m (log m)² ≤ 256 (log (2K+1) + 3)² n²`. -/
theorem fraction_le {K : ℕ} (hm : (120 : ℝ) ^ (10 : ℕ) ≤ m) (hKm : K ≤ m) {φ : Fin m → Fin n → ℤ}
    (hK : Range φ K) (hφ : Function.Injective φ) {δ : ℝ} (hP : δ * m.factorial ≤ (good φ φ).card) :
    δ < 2 * (m : ℝ) ^ (-(1 / 8) : ℝ) ∨ δ * m * Real.log m ^ 2 ≤ 256 * (Real.log (2 * K + 1) + 3) ^ 2 * n ^ 2 := by
  obtain ⟨h120, hm2⟩ := large hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have h0 : (0 : ℝ) < m := by linarith
  rcases lt_or_ge δ (2 * (m : ℝ) ^ (-(1 / 8) : ℝ)) with h | hδ
  · exact Or.inl h
  right
  have hL : 3 ≤ Real.log (2 * (K : ℝ) + 1) + 3 := by
    have : 0 ≤ Real.log (2 * (K : ℝ) + 1) := Real.log_nonneg (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg _; linarith)
    linarith
  rcases le_or_gt (n : ℝ) ((m : ℝ) ^ (3 / 5 : ℝ)) with hn | hn
  · obtain ⟨c, hc⟩ := exists_med (by omega) φ
    have hS : 0 < mass φ c := by have := le_mass hφ c; omega
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd hS (by simp [mass, dev])
      · exact h
    have := mass_decay h120 hm2 hKm hn hn0 hK hc hc hδ hP hS
    exact le_of_mul_le_mul_right this (by exact_mod_cast hS)
  · have hδ1 : δ ≤ 1 := by
      have a : ((good φ φ).card : ℝ) ≤ m.factorial := by
        have := card_le_univ (good φ φ)
        rw [Fintype.card_perm, Fintype.card_fin] at this; exact_mod_cast this
      have b : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
      exact le_of_mul_le_mul_right (by linarith) b
    have hl := Real.log_le_rpow_div h0.le (ε := 1 / 10) (by norm_num)
    have hl0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    have e1 : (m : ℝ) ^ (3 / 5 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ) = m * ((m : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ)) := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]
      nth_rewrite 2 [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add h0]; norm_num
    have e2 : Real.log m ^ 2 ≤ 100 * ((m : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ)) := by
      have : Real.log m ≤ 10 * (m : ℝ) ^ (1 / 10 : ℝ) := by linarith
      nlinarith
    have e3 : (m : ℝ) ^ (3 / 5 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact mul_self_le_mul_self (by positivity) hn.le
    have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
    calc δ * m * Real.log m ^ 2 ≤ 1 * m * (100 * ((m : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ))) := by gcongr
      _ = 100 * ((m : ℝ) ^ (3 / 5 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ)) := by rw [e1]; ring
      _ ≤ 100 * (n : ℝ) ^ 2 := by gcongr
      _ ≤ 256 * 3 ^ 2 * (n : ℝ) ^ 2 := by gcongr; norm_num
      _ ≤ _ := by gcongr

/-- **Theorem I: one layer fails for most permutations.** For all constants `C`, `K`, `ε > 0` and all large `m`: on every format
with integer states in a window of width `K` on `n ≤ C √(m log₂ m)` neurons, fewer than a fraction `ε` of all permutations have a
one-layer step, whatever the real weights and the monotone activations. Noise is allowed. -/
theorem most_permutations_fail (C K : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ,
    (n : ℝ) ≤ C * √(m * Real.logb 2 m) → ∀ φ : Fin m → Fin n → ℤ, Range φ K → Function.Injective φ →
      ∀ P : Finset (Equiv.Perm (Fin m)), (∀ π ∈ P, Noisy φ φ π) → (P.card : ℝ) < ε * m.factorial := by
  set D : ℝ := 256 * (Real.log (2 * K + 1) + 3) ^ 2 * (2 * C ^ 2) with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨m₁, h₁⟩ := exists_nat_ge ((120 : ℝ) ^ (10 : ℕ))
  obtain ⟨m₂, h₂⟩ := exists_nat_ge (Real.exp (D / ε + 1))
  obtain ⟨m₃, h₃⟩ := exists_nat_ge ((2 / ε) ^ (8 : ℕ))
  refine ⟨max (max m₁ m₂) (max m₃ K), fun m hm n hn φ hK hφ P hP => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hm
  have g1' : (120 : ℝ) ^ (10 : ℕ) ≤ m := h₁.trans (by exact_mod_cast g1)
  have g2' : Real.exp (D / ε + 1) ≤ m := h₂.trans (by exact_mod_cast g2)
  have g3' : (2 / ε) ^ (8 : ℕ) ≤ m := h₃.trans (by exact_mod_cast g3)
  have h0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) g2'
  have hl : D / ε + 1 ≤ Real.log m := (Real.le_log_iff_exp_le h0).mpr g2'
  have hl0 : 0 < Real.log m := by have : 0 ≤ D / ε := by positivity
                                  linarith
  by_contra hcon
  push Not at hcon
  have hsub : P ⊆ good φ φ := fun π hπ => mem_good.mpr (hP π hπ).ord
  have hc : ε * m.factorial ≤ (good φ φ).card := hcon.trans (by exact_mod_cast card_le_card hsub)
  rcases fraction_le g1' g4 hK hφ hc with h | h
  · have a : 2 / ε ≤ (m : ℝ) ^ (1 / 8 : ℝ) := by
      calc 2 / ε = ((2 / ε) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ _ := by gcongr
    have b : 0 < (m : ℝ) ^ (1 / 8 : ℝ) := by positivity
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, lt_div_iff₀ b] at h
    rw [div_le_iff₀ hε] at a
    linarith
  · have hlb : Real.logb 2 m ≤ 2 * Real.log m := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9; nlinarith
    have hlb0 : 0 ≤ Real.logb 2 m := div_nonneg hl0.le (Real.log_nonneg (by norm_num))
    have a : (n : ℝ) ^ 2 ≤ 2 * C ^ 2 * (m * Real.log m) := by
      calc (n : ℝ) ^ 2 ≤ (C * √(m * Real.logb 2 m)) ^ 2 := by gcongr
        _ = C ^ 2 * (m * Real.logb 2 m) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ C ^ 2 * (m * (2 * Real.log m)) := by gcongr
        _ = _ := by ring
    have b : ε * m * Real.log m ^ 2 ≤ D * (m * Real.log m) := by
      calc _ ≤ 256 * (Real.log (2 * K + 1) + 3) ^ 2 * (n : ℝ) ^ 2 := h
        _ ≤ 256 * (Real.log (2 * K + 1) + 3) ^ 2 * (2 * C ^ 2 * (m * Real.log m)) := by gcongr
        _ = _ := by rw [hD]; ring
    have b' : (m * Real.log m) * (ε * Real.log m) ≤ (m * Real.log m) * D := by nlinarith
    have b2 := le_of_mul_le_mul_left b' (by positivity)
    have b3 : ε * (D / ε + 1) ≤ ε * Real.log m := by gcongr
    have b4 : ε * (D / ε + 1) = D + ε := by field_simp
    linarith

/-! ## Formats that change from step to step -/

/-- **Chains.** `T` one-layer steps in a row between fixed formats `Φ 0, …, Φ T`, each of which can do a fraction `δ` of the
permutations: then `m - 1 ≤ ρ^T · n m` with `ρ = 256 L² n² / (δ m log² m)`. -/
theorem chain {K : ℕ} (hm : (120 : ℝ) ^ (10 : ℕ) ≤ m) (hKm : K ≤ m) (hn : (n : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ))
    (Φ : ℕ → Fin m → Fin n → ℤ) (T : ℕ) (hK : ∀ t ≤ T, Range (Φ t) K) (hφ : ∀ t ≤ T, Function.Injective (Φ t)) {δ : ℝ}
    (hδ : 2 * (m : ℝ) ^ (-(1 / 8) : ℝ) ≤ δ) (hP : ∀ t < T, δ * m.factorial ≤ (good (Φ t) (Φ (t + 1))).card) :
    (m : ℝ) - 1 ≤ (256 * (Real.log (2 * K + 1) + 3) ^ 2 * n ^ 2 / (δ * m * Real.log m ^ 2)) ^ T * (n * m) := by
  obtain ⟨h120, hm2⟩ := large hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have h0 : (0 : ℝ) < m := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hl : 0 < Real.log m := Real.log_pos (by linarith)
  choose c hc using fun t => exists_med (by omega : 0 < m) (Φ t)
  have hS : ∀ t ≤ T, 0 < mass (Φ t) (c t) := fun t ht => by have := le_mass (hφ t ht) (c t); omega
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (hS 0 (Nat.zero_le _)) (by simp [mass, dev])
    · exact h
  set ρ := 256 * (Real.log (2 * K + 1) + 3) ^ 2 * n ^ 2 / (δ * m * Real.log m ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have h1 : ∀ t ≤ T, (mass (Φ t) (c t) : ℝ) ≤ ρ ^ t * (n * m) := by
    intro t
    induction t with
    | zero =>
      intro _
      have : mass (Φ 0) (c 0) ≤ m * n := by
        calc _ ≤ ∑ _j : Fin m, n := sum_le_sum fun j _ => (card_le_univ _).trans (by simp)
          _ = _ := by simp
      have : (mass (Φ 0) (c 0) : ℝ) ≤ m * n := by exact_mod_cast this
      rw [pow_zero]; linarith
    | succ t ih =>
      intro ht
      have a := mass_decay h120 hm2 hKm hn hn0 (hK t (by omega)) (hc t) (hc (t + 1)) hδ (hP t (by omega)) (hS t (by omega))
      have b : (mass (Φ (t + 1)) (c (t + 1)) : ℝ) ≤ ρ * mass (Φ t) (c t) := by
        rw [hρ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      calc _ ≤ ρ * mass (Φ t) (c t) := b
        _ ≤ ρ * (ρ ^ t * (n * m)) := by gcongr; exact ih (by omega)
        _ = _ := by ring
  have h2 : (m : ℝ) ≤ mass (Φ T) (c T) + 1 := by exact_mod_cast le_mass (hφ T le_rfl) (c T)
  linarith [h1 T le_rfl]

set_option maxHeartbeats 1000000 in
/-- **Changing formats do not help in long chains.** At width `C √(m log₂ m)`, with states in a window of width `K`, at most
`log m / log log m` steps in a row can have one layer each, whatever formats are fixed in advance for the stages, if each of these
steps is to work for a fraction `δ` of the permutations. -/
theorem changing_formats (C K : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ,
    (n : ℝ) ≤ C * √(m * Real.logb 2 m) → ∀ (Φ : ℕ → Fin m → Fin n → ℤ) (T : ℕ), (∀ t ≤ T, Range (Φ t) K) →
      (∀ t ≤ T, Function.Injective (Φ t)) →
      (∀ t < T, ∃ P : Finset (Equiv.Perm (Fin m)), δ * m.factorial ≤ P.card ∧ ∀ π ∈ P, Noisy (Φ t) (Φ (t + 1)) π) →
        T * Real.log (Real.log m) ≤ Real.log m := by
  set D : ℝ := 256 * (Real.log (2 * K + 1) + 3) ^ 2 * (2 * C ^ 2) / δ + 1 with hD
  have hD1 : 1 ≤ D := by have : 0 ≤ 256 * (Real.log (2 * K + 1) + 3) ^ 2 * (2 * (C : ℝ) ^ 2) / δ := by positivity
                         linarith
  have hD0 : 0 < D := by linarith
  -- how large `y = log log m` must be
  set Y : ℝ := max (4 * Real.log D) (max 1 (max (2 * C) 12)) with hY
  obtain ⟨m₁, h₁⟩ := exists_nat_ge ((120 : ℝ) ^ (10 : ℕ))
  obtain ⟨m₂, h₂⟩ := exists_nat_ge (Real.exp (Real.exp Y))
  obtain ⟨m₃, h₃⟩ := exists_nat_ge ((2 / δ) ^ (8 : ℕ))
  obtain ⟨m₄, h₄⟩ := exists_nat_ge ((20 * (C : ℝ) ^ 2 + 1) ^ (10 : ℕ))
  refine ⟨max (max m₁ m₂) (max (max m₃ m₄) K), fun m hm n hn Φ T hK hφ hP => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨⟨g1, g2⟩, ⟨g3, g5⟩, g4⟩ := hm
  have g1' : (120 : ℝ) ^ (10 : ℕ) ≤ m := h₁.trans (by exact_mod_cast g1)
  have g2' : Real.exp (Real.exp Y) ≤ m := h₂.trans (by exact_mod_cast g2)
  have g3' : (2 / δ) ^ (8 : ℕ) ≤ m := h₃.trans (by exact_mod_cast g3)
  have g5' : (20 * (C : ℝ) ^ 2 + 1) ^ (10 : ℕ) ≤ m := h₄.trans (by exact_mod_cast g5)
  have h0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) g2'
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) g1'
  have hl : Real.exp Y ≤ Real.log m := (Real.le_log_iff_exp_le h0).mpr g2'
  have hl0 : 0 < Real.log m := lt_of_lt_of_le (Real.exp_pos _) hl
  have hy : Y ≤ Real.log (Real.log m) := (Real.le_log_iff_exp_le hl0).mpr hl
  set x := Real.log m with hx
  set y := Real.log x with hydef
  have y1 : 4 * Real.log D ≤ y := (le_max_left _ _).trans hy
  have y2 : 1 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have y3 : 2 * (C : ℝ) ≤ y := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy
  have y4 : 12 ≤ y := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy
  have hxy : y ^ 2 / 2 + y + 1 ≤ x := by
    have := Real.quadratic_le_exp_of_nonneg (x := y) (by linarith)
    rw [hydef, Real.exp_log hl0] at this; linarith
  have hlb : Real.logb 2 m ≤ 2 * x := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have := Real.log_two_gt_d9; nlinarith
  have hlb0 : 0 ≤ Real.logb 2 m := div_nonneg hl0.le (Real.log_nonneg (by norm_num))
  have hnsq : (n : ℝ) ^ 2 ≤ 2 * C ^ 2 * (m * x) := by
    calc (n : ℝ) ^ 2 ≤ (C * √(m * Real.logb 2 m)) ^ 2 := by gcongr
      _ = C ^ 2 * (m * Real.logb 2 m) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ C ^ 2 * (m * (2 * x)) := by gcongr
      _ = _ := by ring
  have hδ' : 2 * (m : ℝ) ^ (-(1 / 8) : ℝ) ≤ δ := by
    have a : 2 / δ ≤ (m : ℝ) ^ (1 / 8 : ℝ) := by
      calc 2 / δ = ((2 / δ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ _ := by gcongr
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at a; linarith
  have hn35 : (n : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
    have a : 20 * (C : ℝ) ^ 2 + 1 ≤ (m : ℝ) ^ (1 / 10 : ℝ) := by
      have z : ∀ u : ℝ, 0 ≤ u → u = (u ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := fun u hu => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
      calc _ = ((20 * (C : ℝ) ^ 2 + 1) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := z _ (by positivity)
        _ ≤ _ := by gcongr
    have b := Real.log_le_rpow_div h0.le (ε := 1 / 10) (by norm_num)
    have b' : x ≤ 10 * (m : ℝ) ^ (1 / 10 : ℝ) := by rw [hx]; linarith
    have e : (m : ℝ) ^ (3 / 5 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ) = m * ((m : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ)) := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]
      nth_rewrite 2 [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add h0]; norm_num
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [sq ((m : ℝ) ^ (3 / 5 : ℝ)), e]
    have hp : 0 < (m : ℝ) ^ (1 / 10 : ℝ) := by positivity
    calc (n : ℝ) ^ 2 ≤ 2 * C ^ 2 * (m * x) := hnsq
      _ ≤ 2 * C ^ 2 * (m * (10 * (m : ℝ) ^ (1 / 10 : ℝ))) := by gcongr
      _ = m * ((20 * C ^ 2) * (m : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ ≤ m * ((m : ℝ) ^ (1 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ)) := by gcongr; linarith
  have hch := chain g1' g4 hn35 Φ T hK hφ hδ' (fun t ht => by
    obtain ⟨P, hP1, hP2⟩ := hP t ht
    exact hP1.trans (by exact_mod_cast card_le_card fun π hπ => mem_good.mpr (hP2 π hπ).ord))
  have hρ : 256 * (Real.log (2 * K + 1) + 3) ^ 2 * (n : ℝ) ^ 2 / (δ * m * x ^ 2) ≤ D / x := by
    rw [div_le_div_iff₀ (by positivity) hl0]
    calc _ ≤ 256 * (Real.log (2 * K + 1) + 3) ^ 2 * (2 * C ^ 2 * (m * x)) * x := by gcongr
      _ = (256 * (Real.log (2 * K + 1) + 3) ^ 2 * (2 * C ^ 2) / δ) * (δ * m * x ^ 2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  have hρ0 : 0 ≤ 256 * (Real.log (2 * K + 1) + 3) ^ 2 * (n : ℝ) ^ 2 / (δ * m * x ^ 2) := by positivity
  have hm2 : (2 : ℝ) ≤ m := le_trans (by norm_num) g1'
  have k1 : (m : ℝ) / 2 ≤ (D / x) ^ T * (n * m) := by
    calc (m : ℝ) / 2 ≤ m - 1 := by linarith
      _ ≤ _ := hch
      _ ≤ _ := by gcongr
  have k2 : 1 ≤ (D / x) ^ T * (2 * n) := by
    have : m * (1 : ℝ) ≤ m * ((D / x) ^ T * (2 * n)) := by nlinarith
    exact le_of_mul_le_mul_left this h0
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with h | h
    · rw [← h] at k2; norm_num at k2
    · exact h
  have k3 : 0 ≤ T * (Real.log D - y) + Real.log (2 * n) := by
    have := Real.log_le_log (by norm_num) k2
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_div (by positivity) (by positivity)] at this
    exact this
  have k4 : Real.log (2 * n) ≤ 3 / 4 * x := by
    have a : (2 * (n : ℝ)) ^ 2 ≤ y ^ 2 * 2 * (m * x) := by
      have : (2 * (C : ℝ)) ^ 2 ≤ y ^ 2 := by gcongr
      calc _ = 4 * (n : ℝ) ^ 2 := by ring
        _ ≤ 4 * (2 * C ^ 2 * (m * x)) := by gcongr
        _ = (2 * (C : ℝ)) ^ 2 * 2 * (m * x) := by ring
        _ ≤ _ := by gcongr
    have b := Real.log_le_log (by positivity) a
    have b0 : Real.log (y ^ 2 * 2 * (m * x)) = 2 * Real.log y + Real.log 2 + (x + y) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
    rw [Real.log_pow, b0] at b
    have b1 := Real.log_le_sub_one_of_pos (x := y) (by linarith)
    have b2 := Real.log_two_lt_d9
    push_cast at b
    nlinarith
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have k5 : T * Real.log D ≤ T * (y / 4) := by gcongr; linarith
  nlinarith

end SuperGap.Typ
