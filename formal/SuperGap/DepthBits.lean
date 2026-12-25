import SuperGap.Count
import SuperGap.DepthLower
/-!
# One layer per step with a bounded number of bits

If every permutation of `m ≥ 16 n` features has a one-layer integer network with at most `B n²` bits on the format
`φ`, then `3 m λ log(m/(2n)) < 32 B n² log(λ/(4B))` with `λ = log₂(m/n)`. So width `O(√(m log m))` is impossible.
-/
open Finset
namespace SuperGap.Depth
variable {m n : ℕ}

/-- Permutations with a prescribed preimage of `T`. -/
lemma card_fiber (X T : Finset (Fin m)) :
    (univ.filter fun π : Equiv.Perm (Fin m) => ∀ j, j ∈ X ↔ π j ∈ T).card ≤ T.card.factorial * (m - T.card).factorial := by
  classical
  by_cases hc : X.card = T.card
  · let F : {π : Equiv.Perm (Fin m) // ∀ j, j ∈ X ↔ π j ∈ T} →
        ({x // x ∈ X} ≃ {x // x ∈ T}) × ({x // x ∉ X} ≃ {x // x ∉ T}) :=
      fun π => (π.1.subtypeEquiv π.2, π.1.subtypeEquiv fun j => not_congr (π.2 j))
    have hF : Function.Injective F := by
      intro π ρ h
      apply Subtype.ext; apply Equiv.ext; intro j
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      by_cases hj : j ∈ X
      · exact congrArg Subtype.val (Equiv.congr_fun h1 ⟨j, hj⟩)
      · exact congrArg Subtype.val (Equiv.congr_fun h2 ⟨j, hj⟩)
    have h1 := Fintype.card_le_of_injective F hF
    rw [Fintype.card_subtype, Fintype.card_prod] at h1
    have c1 : Fintype.card {x // x ∈ X} = Fintype.card {x // x ∈ T} := by simpa using hc
    have c2 : Fintype.card {x // x ∉ X} = Fintype.card {x // x ∉ T} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c1]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq c1), Fintype.card_equiv (Fintype.equivOfCardEq c2), c1, c2] at h1
    rw [Fintype.card_subtype_compl] at h1
    simpa using h1
  · rw [filter_false_of_mem]
    · simp
    · intro π _ h
      apply hc
      exact card_bij (fun j _ => π j) (fun j hj => (h j).mp hj) (fun _ _ _ _ e => π.injective e)
        (fun k hk => ⟨π.symm k, (h _).mpr (by simpa using hk), by simp⟩)

/-- A row that determines the preimage of `T` costs `log₂ (m choose |T|)` bits, up to a factor 2, on average. -/
lemma row_avg {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset (Fin m)) (r : Equiv.Perm (Fin m) → ι → ℤ)
    (hr : ∀ π ρ, r π = r ρ → ∀ j, π j ∈ T ↔ ρ j ∈ T) {L : ℕ} (hL : 2 ^ L ≤ m.choose T.card) :
    m.factorial * L ≤ 2 * ∑ π, ∑ o, cost (r π o) := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · simp
  have hT : T.card ≤ m := (card_le_univ _).trans (by simp)
  set Bad := univ.filter fun π => ∑ o, cost (r π o) ≤ L - 1
  have h1 : (Bad.image r).card ≤ 2 ^ (L - 1) := by
    have := card_le_of_cost (L - 1) (Bad.image r) (by
      intro f hf; obtain ⟨π, hπ, rfl⟩ := mem_image.mp hf; exact (mem_filter.mp hπ).2)
    exact_mod_cast this
  have h2 : Bad.card ≤ (T.card.factorial * (m - T.card).factorial) * (Bad.image r).card := by
    refine card_le_mul_card_image Bad _ fun f hf => ?_
    obtain ⟨π, hπ, rfl⟩ := mem_image.mp hf
    refine (card_le_card ?_).trans (card_fiber (univ.filter fun j => π j ∈ T) T)
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and]
    exact fun j => (hr π ρ (mem_filter.mp hρ).2.symm j)
  have h3 : 2 * Bad.card ≤ m.factorial := by
    calc 2 * Bad.card ≤ 2 * ((T.card.factorial * (m - T.card).factorial) * 2 ^ (L - 1)) :=
          Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h1))
      _ = 2 ^ L * (T.card.factorial * (m - T.card).factorial) := by
          obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ]; ring
      _ ≤ m.choose T.card * (T.card.factorial * (m - T.card).factorial) := Nat.mul_le_mul_right _ hL
      _ = m.factorial := by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hT
  have h4 : (univ.filter fun π => ¬ ∑ o, cost (r π o) ≤ L - 1).card * L ≤ ∑ π, ∑ o, cost (r π o) := by
    rw [card_eq_sum_ones, sum_mul]
    calc _ ≤ ∑ π ∈ univ.filter (fun π => ¬ ∑ o, cost (r π o) ≤ L - 1), ∑ o, cost (r π o) :=
          sum_le_sum fun π hπ => by have := (mem_filter.mp hπ).2; omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have h5 := card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm (Fin m))))
    (fun π => ∑ o, cost (r π o) ≤ L - 1)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h5
  have h6 : m.factorial ≤ 2 * (univ.filter fun π => ¬ ∑ o, cost (r π o) ≤ L - 1).card := by
    change Bad.card + _ = _ at h5; omega
  calc m.factorial * L ≤ 2 * (univ.filter fun π => ¬ ∑ o, cost (r π o) ≤ L - 1).card * L := Nat.mul_le_mul_right _ h6
    _ = 2 * ((univ.filter fun π => ¬ ∑ o, cost (r π o) ≤ L - 1).card * L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h4

/-- Every permutation has a one-layer integer network with at most `B n²` bits on the format `φ`. -/
def OneLayerBits (φ : Fin m → Fin n → ℤ) (B : ℕ) : Prop :=
  ∀ π : Equiv.Perm (Fin m), ∃ N : Net 1 n, N.size ≤ B * n ^ 2 ∧ ∀ j, N.eval (φ j) = φ (π j)

lemma eval_one (N : Net 1 n) (z : Fin n → ℤ) (i : Fin n) :
    N.eval z i = relu (∑ p, N (0, i, some p) * z p + N (0, i, none)) := by
  simp [Net.eval, layer, List.finRange_succ]

lemma OneLayerBits.oneLayer {φ : Fin m → Fin n → ℤ} {B : ℕ} (H : OneLayerBits φ B) :
    OneLayer (fun j i => (φ j i : ℝ)) (fun _ x => max x 0) := by
  intro π
  obtain ⟨N, -, hN⟩ := H π
  refine ⟨fun i p => N (0, i, some p), fun i => N (0, i, none), fun j i => ?_⟩
  simp only
  rw [← hN, eval_one, relu]; push_cast; rfl

/-- All levels together: the separable sizes cost bits. -/
lemma sum_log_le {φ : Fin m → Fin n → ℤ} {B : ℕ} (H : OneLayerBits φ B) (D : Data fun j i => (φ j i : ℝ)) :
    ∑ i, Nat.log 2 (m.choose (max (D.up i) (D.lo i))) ≤ 2 * (B * n ^ 2) := by
  classical
  choose N hB hN using H
  have hT : ∀ i, ∃ T : Finset (Fin m), T.card = max (D.up i) (D.lo i) ∧
      ∀ j k, φ j i = φ k i → (j ∈ T ↔ k ∈ T) := by
    intro i
    rcases max_choice (D.up i) (D.lo i) with h | h <;> rw [h]
    · exact ⟨_, (D.hup i).symm, fun j k e => by simp [e]⟩
    · exact ⟨_, (D.hlo i).symm, fun j k e => by simp [e]⟩
  choose T hTc hT using hT
  have h1 : ∀ i, m.factorial * Nat.log 2 (m.choose (max (D.up i) (D.lo i))) ≤
      2 * ∑ π, ∑ o, cost (N π (0, i, o)) := by
    intro i
    refine row_avg (T i) (fun π o => N π (0, i, o)) (fun π ρ h j => hT i _ _ ?_) ?_
    · rw [← hN, ← hN, eval_one, eval_one]
      have h' : ∀ o, N π (0, i, o) = N ρ (0, i, o) := fun o => congrFun h o
      simp only [h']
    · rw [hTc]; refine Nat.pow_log_le_self 2 (Nat.choose_pos ?_).ne'
      rw [← hTc]; exact (card_le_univ _).trans (by simp)
  have h2 : ∀ π, ∑ i, ∑ o, cost (N π (0, i, o)) ≤ B * n ^ 2 := by
    intro π
    refine le_trans (le_of_eq ?_) (hB π)
    rw [Net.size, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos m)
  calc _ = ∑ i, m.factorial * Nat.log 2 (m.choose (max (D.up i) (D.lo i))) := by rw [mul_sum]
    _ ≤ ∑ i, 2 * ∑ π, ∑ o, cost (N π (0, i, o)) := sum_le_sum fun i _ => h1 i
    _ = 2 * ∑ π, ∑ i, ∑ o, cost (N π (0, i, o)) := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ _π : Equiv.Perm (Fin m), B * n ^ 2 := Nat.mul_le_mul_left _ (sum_le_sum fun π _ => h2 π)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]; ring

lemma log_choose_ge {d : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) (hd : 2 * d ≤ n + 1) :
    3 / 4 * (d * Real.logb 2 (m / n)) ≤ Nat.log 2 (m.choose d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmn : (16 : ℝ) ≤ m / n := by rw [le_div_iff₀ hn']; exact_mod_cast hm
  have hl : 4 ≤ Real.logb 2 (m / n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    calc (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      _ ≤ _ := hmn
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  have hdm : d ≤ m := by omega
  have h1 : d * m ≤ n * (m + 1 - d) := by
    rcases Nat.lt_or_ge d 2 with h | h
    · obtain rfl : d = 1 := by omega
      simp only [Nat.add_sub_cancel, one_mul]; exact Nat.le_mul_of_pos_left _ hn
    · obtain ⟨t, ht⟩ : ∃ t, m + 1 = d + t := ⟨m + 1 - d, by omega⟩
      have : m + 1 - d = t := by omega
      rw [this]; nlinarith
  have h2 : ((m : ℝ) / n) ^ d ≤ m.choose d := by
    have a1 : (m + 1 - d) ^ d ≤ d.factorial * m.choose d := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.pow_sub_le_descFactorial m d
    have a2 : (m + 1 - d) ^ d ≤ d ^ d * m.choose d := a1.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow d))
    have a3 : (d * m) ^ d ≤ n ^ d * (d ^ d * m.choose d) := by
      calc _ ≤ (n * (m + 1 - d)) ^ d := Nat.pow_le_pow_left h1 d
        _ = n ^ d * (m + 1 - d) ^ d := mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ a2
    have a4 : ((d : ℝ) * m) ^ d ≤ n ^ d * (d ^ d * m.choose d) := by exact_mod_cast a3
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
    rw [div_pow, div_le_iff₀ (by positivity)]
    rw [mul_pow] at a4
    have : (d : ℝ) ^ d * (m : ℝ) ^ d ≤ (d : ℝ) ^ d * (m.choose d * (n : ℝ) ^ d) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hC : 0 < m.choose d := Nat.choose_pos hdm
  have h3 : (d : ℝ) * Real.logb 2 (m / n) < Nat.log 2 (m.choose d) + 1 := by
    have b1 : (m.choose d : ℝ) < 2 ^ (Nat.log 2 (m.choose d) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _
    have b2 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) (h2.trans_lt b1)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at b2
    push_cast at b2; linarith
  have h4 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  nlinarith

/-- `x log(A/x)` is increasing up to `A/e`. -/
lemma mono_xlog {A x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hA : 0 < A) (hy : Real.exp 1 * y ≤ A) :
    x * Real.log (A / x) ≤ y * Real.log (A / y) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have h1 : 1 ≤ Real.log (A / y) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hy0]; exact hy
  have h2 : Real.log (A / x) = Real.log (A / y) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have h3 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h4 : x * Real.log (y / x) ≤ y - x := by
    calc _ ≤ x * (y / x - 1) := by gcongr
      _ = _ := by field_simp
  rw [h2]; nlinarith

/-- **One layer per step with at most `B n²` bits.** -/
theorem one_layer_bits {φ : Fin m → Fin n → ℤ} {B : ℕ} (hB : 1 ≤ B) (hφ : Function.Injective φ) (hn : 0 < n)
    (hm : 16 * n ≤ m) (hl : 4 * Real.exp 1 * B ≤ Real.logb 2 (m / n)) (H : OneLayerBits φ B) :
    3 * (m * Real.logb 2 (m / n) * Real.log (m / (2 * n))) <
      32 * (B * n ^ 2 * Real.log (Real.logb 2 (m / n) / (4 * B))) := by
  have hφ' : Function.Injective fun (j : Fin m) (i : Fin n) => (φ j i : ℝ) := by
    intro j k h; apply hφ; funext i
    have h' := congrFun h i
    simpa using h'
  have hσ : ∀ _ : Fin n, Monotone fun x : ℝ => max x 0 := fun _ => monotone_id.max monotone_const
  obtain ⟨D⟩ := exists_data (by omega) (fun i c => level_sep hσ H.oneLayer i c)
  obtain ⟨a, haS, ha, h⟩ := D.core_real hn hm hφ'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have he := Real.exp_pos 1
  set lam := Real.logb 2 (m / n)
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hl
  -- bits bound the support
  have h1 : 3 / 4 * (lam * D.S) ≤ 4 * (B * n ^ 2) := by
    have s1 : (∑ i, (Nat.log 2 (m.choose (max (D.up i) (D.lo i))) : ℝ)) ≤ 2 * (B * n ^ 2) := by
      exact_mod_cast sum_log_le H D
    have s2 : ∀ i, 3 / 4 * (((max (D.up i) (D.lo i) : ℕ) : ℝ) * lam) ≤
        (Nat.log 2 (m.choose (max (D.up i) (D.lo i))) : ℝ) := fun i =>
      log_choose_ge hn hm (by have := D.bup i; have := D.blo i; omega)
    have s3 : (D.S : ℝ) ≤ ∑ i, 2 * ((max (D.up i) (D.lo i) : ℕ) : ℝ) := by
      have : D.S ≤ ∑ i, 2 * max (D.up i) (D.lo i) := sum_le_sum fun i _ => by omega
      exact_mod_cast this
    have s4 := sum_le_sum fun i (_ : i ∈ univ) => s2 i
    have s5 : ∑ i, 3 / 4 * (((max (D.up i) (D.lo i) : ℕ) : ℝ) * lam)
        = 3 / 8 * lam * ∑ i, 2 * ((max (D.up i) (D.lo i) : ℕ) : ℝ) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [s5] at s4
    have s6 : 3 / 8 * lam * D.S ≤ 3 / 8 * lam * ∑ i, 2 * ((max (D.up i) (D.lo i) : ℕ) : ℝ) := by gcongr
    linarith
  have h2 : (a : ℝ) * m ≤ 2 * D.S := by
    rw [haS]; exact_mod_cast Nat.div_mul_le_self _ _
  set A : ℝ := 8 / 3 * ((n : ℝ) ^ 2 / m)
  have hA : 0 < A := by positivity
  have h3 : (a : ℝ) ≤ 4 * B * A / lam := by
    rw [le_div_iff₀ hlam]
    have : (a : ℝ) * lam * m ≤ 4 * B * A * m := by
      have e : 4 * B * A * m = 32 / 3 * (B * (n : ℝ) ^ 2) := by simp only [A]; field_simp; ring
      rw [e]; nlinarith
    exact le_of_mul_le_mul_right this hm'
  have hX : 0 < 4 * B * A / lam := by positivity
  have h4 : Real.log (m / (2 * n)) < a * Real.log (A / a) := by
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow] at this
  have h5 := mono_xlog ha' h3 hA (by
    rw [mul_div_assoc', div_le_iff₀ hlam]; nlinarith)
  have e1 : A / (4 * B * A / lam) = lam / (4 * B) := by field_simp
  rw [e1] at h5
  have h6 := h4.trans_le h5
  calc 3 * (m * lam * Real.log (m / (2 * n))) = 3 * m * lam * Real.log (m / (2 * n)) := by ring
    _ < 3 * m * lam * (4 * B * A / lam * Real.log (lam / (4 * B))) := by gcongr
    _ = _ := by simp only [A]; field_simp; ring
end SuperGap.Depth
