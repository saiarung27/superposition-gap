import SuperGap.Cor
open Finset Filter
namespace SuperGap
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Theorem 3(c) for any entry law, and signed codes

The lower bound of `SuperGap.Lower` is stated for codes whose entries are `0` or `1`. Here the
entries take values in any finite alphabet `A` with a zero symbol `z`. An entry is `z` with
probability `1 - q`, and every other symbol has probability at most `r`. The proof is the same
count: a fixed network writes one determined column, and a column with `s` nonzero entries has
probability at most `r ^ s`.

Signed codes are the case `A = Fin 3`, where `0` is zero, `1` stands for `+1` and `2` for `-1`,
with `q = p` and `r = p / 2`. The bound for them is at least as strong as for `0/1` codes of the
same density, so the width bound of Corollary 4 holds for signed codes, written in any fixed
injective format.
-/

section General
variable {κ δ A : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
  [Fintype A] [DecidableEq A]

/-- Probability of a column whose entries are independent with law `μ`. -/
def gwt (μ : A → ℝ) (x : δ → A) : ℝ := ∏ j, μ (x j)
/-- Number of entries of a column that are not the zero symbol `z`. -/
def nz (z : A) (x : δ → A) : ℕ := (univ.filter fun j => x j ≠ z).card
/-- Probability of a code (independent columns). -/
def GWt (μ : A → ℝ) (c : κ → δ → A) : ℝ := ∏ k, gwt μ (c k)
/-- Nonzero entries in the columns outside `R`. -/
def nzOff (z : A) (R : Finset κ) (c : κ → δ → A) : ℕ := ∑ k ∈ Rᶜ, nz z (c k)

/-- The entry law: nonnegative, total mass one, the zero symbol with probability `1 - q`, and
every other symbol with probability at most `r`. -/
structure Law (μ : A → ℝ) (z : A) (q r : ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ μ a
  sum_one : ∑ a, μ a = 1
  zero : μ z = 1 - q
  small : ∀ a, a ≠ z → μ a ≤ r

variable {μ : A → ℝ} {z : A} {q r : ℝ}

lemma Law.zero_le_one (hL : Law μ z q r) : μ z ≤ 1 :=
  hL.sum_one ▸ single_le_sum (fun a _ => hL.nonneg a) (mem_univ z)

lemma Law.q_nonneg (hL : Law μ z q r) : 0 ≤ q := by linarith [hL.zero_le_one, hL.zero]

lemma Law.q_le_one (hL : Law μ z q r) : q ≤ 1 := by linarith [hL.nonneg z, hL.zero]

lemma gwt_nonneg (hL : Law μ z q r) (x : δ → A) : 0 ≤ gwt μ x :=
  prod_nonneg fun j _ => hL.nonneg _

lemma GWt_nonneg (hL : Law μ z q r) (c : κ → δ → A) : 0 ≤ GWt μ c :=
  prod_nonneg fun k _ => gwt_nonneg hL _

lemma gwt_sum (hL : Law μ z q r) : ∑ x : δ → A, gwt μ x = 1 := by
  unfold gwt; rw [sum_prod (fun (_ : δ) (a : A) => μ a)]; simp [hL.sum_one]

lemma GWt_sum (hL : Law μ z q r) : ∑ c : κ → δ → A, GWt μ c = 1 := by
  unfold GWt; rw [sum_prod (fun (_ : κ) (x : δ → A) => gwt μ x)]; simp [gwt_sum hL]

lemma prod_ite_nz (a : ℝ) (x : δ → A) : (∏ j, if x j ≠ z then a else 1) = a ^ nz z x := by
  rw [nz, ← prod_filter, prod_const]

lemma gwt_le (hL : Law μ z q r) (x : δ → A) : gwt μ x ≤ r ^ nz z x := by
  rw [← prod_ite_nz (z := z)]
  refine prod_mono _ (fun j _ => hL.nonneg _) fun j _ => ?_
  by_cases h : x j = z
  · rw [if_neg (not_not.mpr h), h]; exact hL.zero_le_one
  · rw [if_pos h]; exact hL.small _ h

/-- One coordinate of the moment generating step. -/
lemma law_half (hL : Law μ z q r) : ∑ a, μ a * (if a ≠ z then (1 / 2 : ℝ) else 1) = 1 - q / 2 := by
  rw [← add_sum_erase _ _ (mem_univ z)]
  have h1 : ∑ a ∈ univ.erase z, μ a * (if a ≠ z then (1 / 2 : ℝ) else 1)
      = (∑ a ∈ univ.erase z, μ a) / 2 := by
    rw [sum_div]; refine sum_congr rfl fun a ha => ?_
    rw [if_pos (ne_of_mem_erase ha)]; ring
  have h2 : ∑ a ∈ univ.erase z, μ a = 1 - μ z := by
    have := add_sum_erase univ μ (mem_univ z); rw [hL.sum_one] at this; linarith
  have h3 : μ z * (if z ≠ z then (1 / 2 : ℝ) else 1) = μ z := by simp
  rw [h1, h2, h3, hL.zero]; ring

lemma gwt_half (hL : Law μ z q r) :
    ∑ x : δ → A, gwt μ x * (1 / 2) ^ nz z x = (1 - q / 2) ^ Fintype.card δ := by
  have e : ∀ x : δ → A, gwt μ x * (1 / 2) ^ nz z x
      = ∏ j, (fun a : A => μ a * if a ≠ z then (1 / 2 : ℝ) else 1) (x j) := by
    intro x; rw [← prod_ite_nz (z := z) (1 / 2 : ℝ) x, gwt, ← prod_mul_distrib]
  simp_rw [e]
  rw [sum_prod (fun (_ : δ) (a : A) => μ a * if a ≠ z then (1 / 2 : ℝ) else 1)]
  simp only [prod_const, card_univ, law_half hL]

lemma GWt_split (R : Finset κ) (c : κ → δ → A) :
    GWt μ c = (∏ k ∈ R, gwt μ (c k)) * ∏ k ∈ Rᶜ, gwt μ (c k) := (prod_mul_prod_compl R _).symm

/-- The heart of Theorem 3(c) for any entry law. -/
lemma heart_g (hL : Law μ z q r) (h0 : 0 < r) (h1 : r ≤ 1) (R : Finset κ) (K : ℝ)
    (G : Finset (κ → δ → A))
    (hG : ∀ c ∈ G, ∀ c' ∈ G, (∀ k ∈ R, c k = c' k) → c = c') (hK : ∀ c ∈ G, K ≤ nzOff z R c) :
    ∑ c ∈ G, GWt μ c ≤ r ^ K := by
  have step : ∀ c ∈ G, GWt μ c ≤ (∏ k ∈ R, gwt μ (c k)) * r ^ K := by
    intro c hc
    rw [GWt_split R]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ => gwt_nonneg hL _)
    calc _ ≤ ∏ k ∈ Rᶜ, r ^ nz z (c k) :=
          prod_mono _ (fun k _ => gwt_nonneg hL _) fun k _ => gwt_le hL _
      _ = r ^ nzOff z R c := by rw [prod_pow_eq_pow_sum, nzOff]
      _ = r ^ ((nzOff z R c : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ r ^ K := Real.rpow_le_rpow_of_exponent_ge h0 h1 (hK c hc)
  have mass : ∑ c ∈ G, ∏ k ∈ R, gwt μ (c k) ≤ 1 := by
    have hinj : Set.InjOn (fun (c : κ → δ → A) (k : R) => c k) G := by
      intro c hc c' hc' he
      exact hG c hc c' hc' fun k hk => congrFun he ⟨k, hk⟩
    have e : ∀ c : κ → δ → A, ∏ k ∈ R, gwt μ (c k) = GWt μ (fun k : R => c k) := by
      intro c; rw [GWt, ← prod_coe_sort]
    simp_rw [e]
    rw [← sum_image (f := fun a : R → δ → A => GWt μ a) hinj]
    calc _ ≤ ∑ a : R → δ → A, GWt μ a :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => GWt_nonneg hL a
      _ = 1 := GWt_sum hL
  calc _ ≤ ∑ c ∈ G, (∏ k ∈ R, gwt μ (c k)) * r ^ K := sum_le_sum step
    _ = (∑ c ∈ G, ∏ k ∈ R, gwt μ (c k)) * r ^ K := by rw [sum_mul]
    _ ≤ 1 * r ^ K := mul_le_mul_of_nonneg_right mass (Real.rpow_nonneg h0.le _)
    _ = _ := one_mul _

/-- The tail bound: few nonzero entries outside `R` is unlikely. -/
lemma tail_g (hL : Law μ z q r) (R : Finset κ) :
    ∑ c ∈ univ.filter (fun c : κ → δ → A => (nzOff z R c : ℝ) < q * Fintype.card δ * (Rᶜ).card / 2),
      GWt μ c ≤ Real.exp (-(q * Fintype.card δ * (Rᶜ).card / 8)) := by
  have hq0 := hL.q_nonneg
  have hq1 := hL.q_le_one
  set K : ℝ := q * Fintype.card δ * (Rᶜ).card / 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hW : ∀ c : κ → δ → A, 0 ≤ GWt μ c := GWt_nonneg hL
  have markov : ∀ c ∈ univ.filter (fun c : κ → δ → A => (nzOff z R c : ℝ) < K),
      GWt μ c ≤ (2 : ℝ) ^ K * (GWt μ c * (1 / 2) ^ nzOff z R c) := by
    intro c hc
    have hc := (mem_filter.mp hc).2
    have : (1 : ℝ) ≤ (2 : ℝ) ^ K * (1 / 2) ^ nzOff z R c := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith [hW c]
  have total : ∑ c : κ → δ → A, GWt μ c * (1 / 2) ^ nzOff z R c
      = (1 - q / 2) ^ (Fintype.card δ * (Rᶜ).card) := by
    have e : ∀ c : κ → δ → A, GWt μ c * (1 / 2) ^ nzOff z R c
        = ∏ k, (fun k x => gwt μ x * if k ∈ Rᶜ then (1 / 2 : ℝ) ^ nz z x else 1) k (c k) := by
      intro c
      simp only [prod_mul_distrib, GWt]
      congr 1
      rw [nzOff, ← prod_pow_eq_pow_sum, prod_ite_mem, univ_inter]
    simp_rw [e]
    rw [sum_prod (fun k x => gwt μ x * if k ∈ Rᶜ then (1 / 2 : ℝ) ^ nz z x else 1)]
    have e2 : ∀ k, ∑ x : δ → A, (gwt μ x * if k ∈ Rᶜ then (1 / 2 : ℝ) ^ nz z x else 1)
        = if k ∈ Rᶜ then (1 - q / 2) ^ Fintype.card δ else 1 := by
      intro k; split_ifs
      · exact gwt_half hL
      · simp [gwt_sum hL]
    simp_rw [e2]
    rw [prod_ite_mem, univ_inter, prod_const, ← pow_mul]
  calc _ ≤ ∑ c ∈ univ.filter (fun c : κ → δ → A => (nzOff z R c : ℝ) < K),
          (2 : ℝ) ^ K * (GWt μ c * (1 / 2) ^ nzOff z R c) := sum_le_sum markov
    _ ≤ ∑ c : κ → δ → A, (2 : ℝ) ^ K * (GWt μ c * (1 / 2) ^ nzOff z R c) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => by have := hW c; positivity
    _ = (2 : ℝ) ^ K * (1 - q / 2) ^ (Fintype.card δ * (Rᶜ).card) := by rw [← mul_sum, total]
    _ ≤ Real.exp (Real.log 2 * K) * Real.exp (-K) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc _ ≤ Real.exp (-(q / 2)) ^ (Fintype.card δ * (Rᶜ).card) :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(q / 2))]) _
          _ = Real.exp (-K) := by
              rw [← Real.exp_natCast_mul]; congr 1; push_cast; rw [hKdef]; ring
    _ ≤ _ := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have := Real.log_two_lt_d9
        have : q * Fintype.card δ * (Rᶜ).card / 8 = K / 4 := by rw [hKdef]; ring
        rw [this]; nlinarith

open Classical in
/-- Union bound over all networks of size at most `B`, for any entry law. -/
lemma lower_core_g {D n : ℕ} (hL : Law μ z q r) (h0 : 0 < r) (h1 : r ≤ 1) (B : ℕ) (R : Finset κ)
    (Good : Net D n → (κ → δ → A) → Prop)
    (hdet : ∀ N c c', Good N c → Good N c' → (∀ k ∈ R, c k = c' k) → c = c') :
    ∑ c ∈ univ.filter (fun c => ∃ N ∈ nets D n B, Good N c), GWt μ c
      ≤ 2 ^ B * r ^ (q * Fintype.card δ * (Rᶜ).card / 2)
        + Real.exp (-(q * Fintype.card δ * (Rᶜ).card / 8)) := by
  set K : ℝ := q * Fintype.card δ * (Rᶜ).card / 2
  have hW : ∀ c : κ → δ → A, 0 ≤ GWt μ c := GWt_nonneg hL
  let G : Net D n → Finset (κ → δ → A) := fun N => univ.filter fun c => Good N c ∧ K ≤ nzOff z R c
  have hsub : univ.filter (fun c => ∃ N ∈ nets D n B, Good N c)
      ⊆ (nets D n B).biUnion G ∪ univ.filter (fun c : κ → δ → A => (nzOff z R c : ℝ) < K) := by
    intro c hc
    obtain ⟨N, hN, hg⟩ := (mem_filter.mp hc).2
    rcases le_or_gt K (nzOff z R c : ℝ) with h | h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨N, hN, mem_filter.mpr ⟨mem_univ _, hg, h⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hG : ∀ N, ∑ c ∈ G N, GWt μ c ≤ r ^ K := fun N =>
    heart_g hL h0 h1 R K (G N)
      (fun c hc c' hc' => hdet N c c' (mem_filter.mp hc).2.1 (mem_filter.mp hc').2.1)
      fun c hc => (mem_filter.mp hc).2.2
  have hb : ∑ c ∈ (nets D n B).biUnion G, GWt μ c ≤ 2 ^ B * r ^ K := by
    calc _ ≤ ∑ N ∈ nets D n B, ∑ c ∈ G N, GWt μ c := sum_biUnion_le hW _ _
      _ ≤ ∑ _N ∈ nets D n B, r ^ K := sum_le_sum fun N _ => hG N
      _ = (nets D n B).card * r ^ K := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_nets D n B) (Real.rpow_nonneg h0.le _)
  calc _ ≤ ∑ c ∈ (nets D n B).biUnion G ∪ univ.filter (fun c : κ → δ → A => (nzOff z R c : ℝ) < K),
          GWt μ c := sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hW c
    _ ≤ ∑ c ∈ (nets D n B).biUnion G, GWt μ c
        + ∑ c ∈ univ.filter (fun c : κ → δ → A => (nzOff z R c : ℝ) < K), GWt μ c := by
        rw [← sum_union_inter]
        linarith [sum_nonneg (s := (nets D n B).biUnion G ∩ univ.filter
          (fun c : κ → δ → A => (nzOff z R c : ℝ) < K)) fun c _ => hW c]
    _ ≤ _ := add_le_add hb (tail_g hL R)

open Classical in
/-- Theorem 3(c) for any entry law, input code independent of the output code (fixed here). -/
theorem lower_c_indep_g {D n : ℕ} (hL : Law μ z q r) (h0 : 0 < r) (h1 : r ≤ 1) (B : ℕ)
    (inp : κ → Fin n → ℤ) (out : (δ → A) → Fin n → ℤ) (hout : Function.Injective out)
    (π : Equiv.Perm κ) :
    ∑ c' ∈ univ.filter (fun c' : κ → δ → A => ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = out (c' (π k))),
      GWt μ c' ≤ 2 ^ B * r ^ (q * Fintype.card δ * Fintype.card κ / 2)
        + Real.exp (-(q * Fintype.card δ * Fintype.card κ / 8)) := by
  have := lower_core_g (D := D) (n := n) hL h0 h1 B (∅ : Finset κ)
    (fun N (c' : κ → δ → A) => ∀ k, N.eval (inp k) = out (c' (π k))) ?_
  · simp only [compl_empty, card_univ] at this
    convert this
  · intro N c c' hc hc' _
    funext k
    have a := hc (π.symm k); have b := hc' (π.symm k)
    rw [Equiv.apply_symm_apply] at a b
    exact hout (a.symm.trans b)

open Classical in
/-- Theorem 3(c) for any entry law, equal input and output code. -/
theorem lower_c_same_g {D n : ℕ} (hL : Law μ z q r) (h0 : 0 < r) (h1 : r ≤ 1) (B : ℕ)
    (emb : (δ → A) → Fin n → ℤ) (hemb : Function.Injective emb) (π : Equiv.Perm κ) :
    ∑ c ∈ univ.filter (fun c : κ → δ → A => ∃ N ∈ nets D n B, ∀ k, N.eval (emb (c k)) = emb (c (π k))),
      GWt μ c ≤ 2 ^ B * r ^ (q * Fintype.card δ * (Fintype.card κ - cycles π : ℕ) / 2)
        + Real.exp (-(q * Fintype.card δ * (Fintype.card κ - cycles π : ℕ) / 8)) := by
  have := lower_core_g (D := D) (n := n) hL h0 h1 B (reps π)
    (fun N (c : κ → δ → A) => ∀ k, N.eval (emb (c k)) = emb (c (π k))) ?_
  · rw [card_compl, card_reps] at this
    convert this
  · intro N c c' hc hc' he
    exact determined π (fun x y => N.eval (emb x) = emb y)
      (fun x y y' a b => hemb (a.symm.trans b)) hc hc' he
end General

section Signed
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- Signed entries: `0` with probability `1 - p`, and `1` (standing for `+1`) and `2`
(standing for `-1`) with probability `p / 2` each. -/
noncomputable def sgnLaw (p : ℝ) (a : Fin 3) : ℝ := if a = 0 then 1 - p else p / 2

lemma sgnLaw_law {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : Law (sgnLaw p) 0 p (p / 2) where
  nonneg a := by unfold sgnLaw; split_ifs <;> linarith
  sum_one := by rw [Fin.sum_univ_three]; simp [sgnLaw]; ring
  zero := by simp [sgnLaw]
  small a ha := by simp [sgnLaw, ha]

open Classical in
/-- **Theorem 3(c) for signed codes**, input code independent of the output code. The output
code may be written in any fixed injective format `out`. -/
theorem lower_c_indep_signed {D n : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (B : ℕ)
    (inp : κ → Fin n → ℤ) (out : (δ → Fin 3) → Fin n → ℤ) (hout : Function.Injective out)
    (π : Equiv.Perm κ) :
    ∑ c' ∈ univ.filter (fun c' : κ → δ → Fin 3 => ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = out (c' (π k))),
      GWt (sgnLaw p) c' ≤ 2 ^ B * (p / 2) ^ (p * Fintype.card δ * Fintype.card κ / 2)
        + Real.exp (-(p * Fintype.card δ * Fintype.card κ / 8)) :=
  lower_c_indep_g (sgnLaw_law h0.le h1) (by positivity) (by linarith) B inp out hout π

open Classical in
/-- **Theorem 3(c) for signed codes**, equal input and output code. -/
theorem lower_c_same_signed {D n : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (B : ℕ)
    (emb : (δ → Fin 3) → Fin n → ℤ) (hemb : Function.Injective emb) (π : Equiv.Perm κ) :
    ∑ c ∈ univ.filter (fun c : κ → δ → Fin 3 => ∃ N ∈ nets D n B, ∀ k, N.eval (emb (c k)) = emb (c (π k))),
      GWt (sgnLaw p) c ≤ 2 ^ B * (p / 2) ^ (p * Fintype.card δ * (Fintype.card κ - cycles π : ℕ) / 2)
        + Real.exp (-(p * Fintype.card δ * (Fintype.card κ - cycles π : ℕ) / 8)) :=
  lower_c_same_g (sgnLaw_law h0.le h1) (by positivity) (by linarith) B emb hemb π
end Signed

open Classical in
/-- Probability that some network of size at most `B` writes a signed output code, independent
of the input code, in the format `out`. -/
noncomputable def probIndepSigned (m n D B : ℕ) (p : ℝ) (inp : Fin m → Fin n → ℤ)
    (out : (Fin n → Fin 3) → Fin n → ℤ) (π : Equiv.Perm (Fin m)) : ℝ :=
  ∑ c' ∈ univ.filter (fun c' : Fin m → Fin n → Fin 3 =>
    ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = out (c' (π k))), GWt (sgnLaw p) c'

open Classical in
/-- The same with equal input and output code. -/
noncomputable def probSameSigned (m n D B : ℕ) (p : ℝ) (out : (Fin n → Fin 3) → Fin n → ℤ)
    (π : Equiv.Perm (Fin m)) : ℝ :=
  ∑ c ∈ univ.filter (fun c : Fin m → Fin n → Fin 3 =>
    ∃ N ∈ nets D n B, ∀ k, N.eval (out (c k)) = out (c (π k))), GWt (sgnLaw p) c

/-- **Corollary 4 for signed codes.** The entries are independent, nonzero with probability
`p = a log₂ m / n ≤ 1/2`, and then `+1` or `-1` with equal probability, so a feature has
`a log₂ m` nonzero entries in expectation. Networks have any depth `D`, width `n` and size at
most `β n²`, and the code is written in any fixed injective format. If a correct network exists
with probability at least `1/2`, then `n ≥ γ √m log₂ m` for all large `m`, with the same `γ` as
for `0/1` codes. The input code is independent of the output code and `π` is arbitrary, or the
codes are equal and `π` has at most `m/2` cycles. -/
theorem corollary4_signed {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) : ∃ γ : ℝ, 0 < γ ∧
    ∀ᶠ m : ℕ in atTop, ∀ (n D B : ℕ), 0 < n → a * Real.logb 2 m / n ≤ 1 / 2 →
      (B : ℝ) ≤ β * n ^ 2 → ∀ (π : Equiv.Perm (Fin m)) (out : (Fin n → Fin 3) → Fin n → ℤ),
      Function.Injective out →
      ((∃ inp, 1 / 2 ≤ probIndepSigned m n D B (a * Real.logb 2 m / n) inp out π) ∨
        (2 * cycles π ≤ m ∧ 1 / 2 ≤ probSameSigned m n D B (a * Real.logb 2 m / n) out π)) →
      γ * (√m * Real.logb 2 m) ≤ n := by
  refine ⟨√(a / (48 * β)), by positivity, ?_⟩
  filter_upwards [growth ha hβ] with m hg n D B hn hp hB π out hout h
  have hx : 0 < Real.logb 2 (m : ℝ) := by linarith [hg.1]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set p := a * Real.logb 2 m / n with hpdef
  have hp0 : 0 < p := by positivity
  -- signed codes satisfy the bound of `0/1` codes, since `p / 2 ≤ p`
  have weaken : ∀ K : ℝ, 0 ≤ K → (p / 2) ^ K ≤ p ^ K := fun K hK =>
    Real.rpow_le_rpow (by positivity) (by linarith) hK
  rcases h with ⟨inp, h⟩ | ⟨hc, h⟩
  · refine cor_real ha hβ (M := m) hn hg (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
      hp hB (h.trans ?_)
    have := lower_c_indep_signed (D := D) (n := n) hp0 (by linarith) B inp out hout π
    simp only [Fintype.card_fin] at this
    unfold probIndepSigned
    have h2 := this.trans (add_le_add (mul_le_mul_of_nonneg_left
      (weaken _ (by positivity)) (by positivity : (0 : ℝ) ≤ 2 ^ B)) le_rfl)
    convert h2
  · have hM : (m : ℝ) / 2 ≤ ((m - cycles π : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) * cycles π ≤ m := by exact_mod_cast hc
      linarith
    refine cor_real ha hβ (M := (m - cycles π : ℕ)) hn hg hM hp hB (h.trans ?_)
    have := lower_c_same_signed (D := D) (n := n) hp0 (by linarith) B out hout π
    simp only [Fintype.card_fin] at this
    unfold probSameSigned
    have h2 := this.trans (add_le_add (mul_le_mul_of_nonneg_left
      (weaken _ (by positivity)) (by positivity : (0 : ℝ) ≤ 2 ^ B)) le_rfl)
    convert h2

end SuperGap
