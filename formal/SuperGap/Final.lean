import SuperGap.And
import SuperGap.Cor
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

lemma cube_le {l : ℕ} (h : 2 ≤ l) : l ^ 3 ≤ 4 * 2 ^ l := by
  rcases Nat.lt_or_ge l 5 with h5 | h5
  · interval_cases l <;> norm_num
  · induction l, h5 using Nat.le_induction with
    | base => norm_num
    | succ l hl ih =>
      have ih := ih (by omega)
      have : (l + 1) ^ 3 ≤ 2 * l ^ 3 := by nlinarith [Nat.mul_le_mul hl hl, Nat.mul_le_mul (Nat.mul_le_mul hl hl) hl]
      calc _ ≤ 2 * l ^ 3 := this
        _ ≤ 2 * (4 * 2 ^ l) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

/-- The power of two `N` near `√(m log m)` that controls all widths, with `l = ⌈log₂ m⌉ + 1`. -/
lemma pickN {m : ℕ} (hm : 2 ≤ m) : ∃ h l N : ℕ, N = 2 ^ h ∧ l = Nat.clog 2 m + 1 ∧ 2 ≤ l ∧ l ≤ N ∧ l ^ 2 ≤ 4 * N ∧
    2 ^ l * l ≤ 4 * N ^ 2 ∧ 2 * m ≤ 2 ^ l ∧ (N : ℝ) ^ 2 ≤ 12 * (m * Real.logb 2 m) := by
  set k := Nat.clog 2 m with hk
  have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) hm
  have hlow : 2 ^ (k - 1) < m := Nat.pow_pred_clog_lt_self 2 hm
  have hup : m ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) m
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj, Nat.add_sub_cancel] at hlow
  set l := k + 1 with hl
  have h4 : 2 ^ l ≤ 4 * m := by rw [hl, hj, pow_succ, pow_succ]; omega
  have hlm : l ≤ m := by
    have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    omega
  have hex : ∃ h, m * l ≤ (2 ^ h) ^ 2 := ⟨m * l, (Nat.lt_two_pow_self).le.trans (Nat.le_self_pow (by norm_num) _)⟩
  classical
  have hs := Nat.find_spec hex
  set h := Nat.find hex with hh
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs; nlinarith
  have hub : (2 ^ h) ^ 2 ≤ 4 * (m * l) := by
    have := Nat.find_min hex (show h - 1 < h by omega)
    obtain ⟨i, hi⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
    rw [hi, Nat.add_sub_cancel, not_le] at this
    rw [hi]; have e : (2 ^ (i + 1)) ^ 2 = 4 * (2 ^ i) ^ 2 := by ring
    omega
  refine ⟨h, l, 2 ^ h, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have : l ^ 2 ≤ (2 ^ h) ^ 2 := by rw [sq]; exact (Nat.mul_le_mul_right _ hlm).trans hs
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
  · have h3 := cube_le (show 2 ≤ l by omega)
    have : (l ^ 2) ^ 2 ≤ (4 * 2 ^ h) ^ 2 := by
      calc (l ^ 2) ^ 2 = l ^ 3 * l := by ring
        _ ≤ (4 * (4 * m)) * l := Nat.mul_le_mul_right _ (h3.trans (Nat.mul_le_mul_left _ h4))
        _ = 16 * (m * l) := by ring
        _ ≤ 16 * (2 ^ h) ^ 2 := Nat.mul_le_mul_left _ hs
        _ = _ := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
  · calc _ ≤ 4 * m * l := Nat.mul_le_mul_right _ h4
      _ = 4 * (m * l) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  · rw [hl, pow_succ]; omega
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have g1 : (1 : ℝ) ≤ Real.logb 2 m := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hm0, Real.rpow_one]; exact_mod_cast hm
    have g2 : (j : ℝ) ≤ Real.logb 2 m := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hm0, Real.rpow_natCast]; exact_mod_cast hlow.le
    have hlr : (l : ℝ) ≤ 3 * Real.logb 2 m := by rw [hl, hj]; push_cast; linarith
    have : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ 4 * (m * l) := by exact_mod_cast hub
    calc _ ≤ 4 * ((m : ℝ) * l) := this
      _ ≤ 4 * (m * (3 * Real.logb 2 m)) := by gcongr
      _ = _ := by ring

lemma N_le_sqrt {N : ℕ} {X c : ℝ} (hX : 0 ≤ X) (h : (N : ℝ) ^ 2 ≤ 12 * X) (hc : 0 ≤ c) : c * N ≤ c * (3.5 * √X) := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt hX]; nlinarith

/-- Digits of `i < m`, with `⌈log₂ m⌉` places. -/
abbrev dg (m : ℕ) : Fin m → Fin (Nat.clog 2 m) → Bool := digits (Nat.clog 2 m)
lemma dg_inj (m : ℕ) : Function.Injective (dg m) := digits_inj (Nat.le_pow_clog (by norm_num) m)

/-- **Theorem 1, permutations.** For every `m ≥ 2` there is a width `n ≤ 700 √(m log₂ m)` such that every
permutation of `m` features is computed, with the designed code (of dimension `L² + L + 1 ≤ n`, `L = ⌈log₂ m⌉`) on
both sides, by a network of depth 10, width `n` and at most `120 n²` bits, on all inputs with at most two active features. -/
theorem theorem1_perm {m : ℕ} (hm : 2 ≤ m) : ∃ n : ℕ, (n : ℝ) ≤ 700 * √(m * Real.logb 2 m) ∧
    Fintype.card (CI (Nat.clog 2 m)) ≤ n ∧
    ∀ (π : Equiv.Perm (Fin m)) (e e' : CI (Nat.clog 2 m) ↪ Fin n),
      ∃ N : Net 10 n, N.size ≤ 120 * n ^ 2 ∧ ∀ S : Finset (Fin m), S.card ≤ 2 →
        N.eval (pad e fun z => cS (dg m) S z) = pad e' fun z => cS (dg m) (S.map π.toEmbedding) z := by
  obtain ⟨h, l, N, hN, hl, hl2, hlN, hll, h1, h2, hr⟩ := pickN hm
  have hX : 0 ≤ (m : ℝ) * Real.logb 2 m :=
    mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m)))
  refine ⟨200 * N, ?_, ?_, fun π e e' => ?_⟩
  · have := N_le_sqrt hX hr (c := 200) (by norm_num)
    push_cast; linarith
  · have hL : Nat.clog 2 m ≤ l := by omega
    have : Nat.clog 2 m * Nat.clog 2 m ≤ l ^ 2 := by rw [sq]; exact Nat.mul_le_mul hL hL
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
  · obtain ⟨M, hM, hev⟩ := designed_perm_core (dg m) (dg_inj m) π hN hl2 hlN hll h1 (by omega) rfl e e'
    exact ⟨M, (hM.size_le (by omega)).trans (by ring_nf; omega), fun S hS => hev ⟨S, hS⟩⟩

/-- **Theorem 1, 2-AND.** `m'` distinct pairs of `m ≤ 2m'` features. -/
theorem theorem1_and {m m' : ℕ} (hm' : 2 ≤ m') (hmm : m ≤ 2 * m') : ∃ n : ℕ, (n : ℝ) ≤ 700 * √(m' * Real.logb 2 m') ∧
    Fintype.card (CI (Nat.clog 2 m)) ≤ n ∧ Fintype.card (CI (Nat.clog 2 m')) ≤ n ∧
    ∀ (E : Fin m' → Finset (Fin m)) (_ : Function.Injective E) (_ : ∀ t, (E t).card = 2)
      (e : CI (Nat.clog 2 m) ↪ Fin n) (e' : CI (Nat.clog 2 m') ↪ Fin n),
      ∃ N : Net 20 n, N.size ≤ 240 * n ^ 2 ∧ ∀ S : Finset (Fin m), S.card ≤ 2 →
        N.eval (pad e fun z => cS (dg m) S z) = pad e' fun z => ∑ t, if E t = S then cw (dg m' t) true z else 0 := by
  obtain ⟨h, l, N, hN, hl, hl2, hlN, hll, h1, h2, hr⟩ := pickN hm'
  have hX : 0 ≤ (m' : ℝ) * Real.logb 2 m' :=
    mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m')))
  have hL : Nat.clog 2 m ≤ l := Nat.clog_le_of_le_pow (hmm.trans h2)
  have hL' : Nat.clog 2 m' ≤ l := by omega
  have cd : ∀ L, L ≤ l → Fintype.card (CI L) ≤ 200 * N := by
    intro L hL
    have : L * L ≤ l ^ 2 := by rw [sq]; exact Nat.mul_le_mul hL hL
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
  refine ⟨200 * N, ?_, cd _ hL, cd _ hL', fun E hE hE2 e e' => ?_⟩
  · have := N_le_sqrt hX hr (c := 200) (by norm_num)
    push_cast; linarith
  · obtain ⟨M, hM, hev⟩ := designed_and_core hN hl2 hlN hll h1 hL hL' h2 rfl (dg m) (dg_inj m) (dg m') E hE hE2 e e'
    exact ⟨M, (hM.size_le (by omega)).trans (by ring_nf; omega), fun S hS => hev ⟨S, hS⟩⟩

open Classical in
/-- **Theorem 2(b).** Block size `q = 2^l` with `m l ≤ q²`, `q ≤ m`, and `w = 6 + r` blocks. Outside a set of codes of
relative size `m³ (2/q)^w + 1/m²`: for all `m' ≥ 2` with `m ≤ 2m'`, all output block sizes `q' = 2^l' ≤ m'`, all output
codes with `w'` blocks and all choices of `m'` distinct pairs, a network of depth 27, width
`n ≤ 110 w q + w' q' + 175 (w' + 3) √(m' log₂ m')` and at most `324 n²` bits computes 2-AND on all inputs. -/
theorem theorem2_and {m l r : ℕ} (hl : 2 ≤ l) (hq : 2 ^ l ≤ m) (hm : m * l ≤ (2 ^ l) ^ 2) :
    ∃ Bad : Finset (Code (Fin m) (2 ^ l) r),
      (Bad.card : ℝ) ≤ ((m : ℝ) ^ 3 * (2 / (2 ^ l : ℕ)) ^ (6 + r) + 1 / (m : ℝ) ^ 2)
        * Fintype.card (Code (Fin m) (2 ^ l) r) ∧
      ∀ P ∉ Bad, ∀ (m' w' l' : ℕ), 2 ≤ m' → m ≤ 2 * m' → 2 ^ l' ≤ m' → ∃ n : ℕ,
        (n : ℝ) ≤ 110 * ((6 + r : ℕ) * (2 ^ l : ℕ)) + w' * (2 ^ l' : ℕ) + 175 * (w' + 3) * √(m' * Real.logb 2 m') ∧
        (6 + r) * 2 ^ l ≤ n ∧ w' * 2 ^ l' ≤ n ∧
        ∀ (P' : Fin m' → Fin w' → Fin (2 ^ l')) (E : Fin m' → Finset (Fin m)) (_ : Function.Injective E)
          (_ : ∀ t, (E t).card = 2) (e : Blk r × Fin (2 ^ l) ↪ Fin n) (e' : Fin w' × Fin (2 ^ l') ↪ Fin n),
          ∃ N : Net 27 n, N.size ≤ 324 * n ^ 2 ∧ ∀ S : Finset (Fin m), S.card ≤ 2 →
            N.eval (pad e fun z => inp P S z.1 z.2)
              = pad e' fun z => ∑ t, if E t = S then (if P' t z.1 = z.2 then 1 else 0) else 0 := by
  obtain ⟨g, hgl, hN, hGl⟩ := choose_G hl hq hm
  have hG : 0 < 2 ^ g := by positivity
  have hq0 : 0 < 2 ^ l := by positivity
  have hf : 2 ^ l = 2 ^ g * 2 ^ (l - g) := by rw [← pow_add]; congr 1; omega
  have hm2 : 2 ≤ m := by have : 2 ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl; omega
  let cls : Fin (2 ^ l) → Fin (2 ^ g) := clsMod hG
  refine ⟨(univ.filter fun P => ¬ GoodP1 P) ∪ univ.filter fun P => ¬ GoodP2 cls P, ?_, ?_⟩
  · have h1 := p1_fails (κ := Fin m) (q := 2 ^ l) (r := r) hq0
    have h2 := p2_fails (κ := Fin m) (r := r) cls (2 ^ (l - g)) hf hq0 (clsMod_card hG hf) (by simpa using hm2)
      (by simpa using hN)
    simp only [Fintype.card_fin] at h1 h2
    have h3 : (((univ.filter fun P : Code (Fin m) (2 ^ l) r => ¬ GoodP1 P)
          ∪ univ.filter fun P => ¬ GoodP2 cls P).card : ℝ)
        ≤ ((univ.filter fun P : Code (Fin m) (2 ^ l) r => ¬ GoodP1 P).card : ℝ)
          + ((univ.filter fun P : Code (Fin m) (2 ^ l) r => ¬ GoodP2 cls P).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    rw [add_mul]; linarith
  · intro P hP m' w' l' hm' hmm hq'
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hP
    obtain ⟨g1, θ, hθ⟩ := hP
    obtain ⟨h, k, N, hN', hk, hk2, hkN, hkk, hk1, h2, hr⟩ := pickN hm'
    have hX : 0 ≤ (m' : ℝ) * Real.logb 2 m' :=
      mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m')))
    have hu : 6 + r ≤ (6 + r) * 2 ^ l := Nat.le_mul_of_pos_right _ hq0
    refine ⟨110 * ((6 + r) * 2 ^ l) + w' * 2 ^ l' + 50 * (w' + 3) * N, ?_, by omega, by omega, fun P' E hE hE2 e e' => ?_⟩
    · have := N_le_sqrt hX hr (c := 50 * (w' + 3)) (by positivity)
      push_cast at this ⊢; linarith
    · have p2 : ∀ k k', θ k = θ k' → P k (.inl (θ k, false)) = P k' (.inl (θ k, false)) →
          cls (P k (.inl (θ k, true))) = cls (P k' (.inl (θ k, true))) → k = k' := by
        intro k k' h1 h2 h3
        apply hθ
        simp only [cell, Prod.mk.injEq]
        rw [← h1]; exact ⟨rfl, h2, h3⟩
      let C : Setup (Fin m) (Blk r) (Fin l) (Fin (Nat.clog 2 m)) (2 ^ l) (2 ^ g) 3 :=
        { P := P, b₁ := fun t => .inl (t, false), b₂ := fun t => .inl (t, true), ne := by simp
          b₀ := .inl (0, false), cls := cls, dig := digits l, dig_inj := digits_inj le_rfl, θ := θ
          Λ := dg m, p1 := g1, p2 := p2 }
      have hLw : Nat.clog 2 m ≤ (6 + r) * l := by
        have h5 : Nat.clog 2 m ≤ 2 * l := Nat.clog_le_of_le_pow (by
          calc m ≤ m * l := Nat.le_mul_of_pos_right _ (by omega)
            _ ≤ (2 ^ l) ^ 2 := hm
            _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm])
        exact h5.trans (Nat.mul_le_mul_right _ (by omega))
      have hl'k : l' ≤ k := by
        have h6 : 2 ^ l' ≤ 2 ^ k := hq'.trans (by omega)
        exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h6
      obtain ⟨M, hM, hev⟩ := random_and_core C (dg_inj m) (w := 6 + r) (lq := l) (by simp) (by simp) (by omega)
        Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hgl) hGl hLw hN' hk2 hkN hkk hk1
        (Nat.clog_le_of_le_pow (hmm.trans h2)) h2 (w' := w') (by simp) hl'k le_rfl (by omega) (by omega) P' E hE hE2 e e'
      exact ⟨M, (hM.size_le (by omega)).trans (by ring_nf; omega), fun S hS => hev ⟨S, hS⟩⟩
end SuperGap
