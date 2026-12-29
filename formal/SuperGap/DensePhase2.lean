import SuperGap.Dense
open Finset
namespace SuperGap
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Dense codes, phase 2: margin cap, product code, pair-code counting

Scope, stated exactly:

* `dense_cap_count` is the Hoeffding cap lemma behind the
  constant-normalized-margin threshold lower bound: for a fixed output
  vector `y ≠ 0`, the number of dense ±1 codewords whose inner product
  with `y` is at least `γ * sqrt(n) * ||y||` is at most
  `2^n * exp (-(γ^2 * n / 2))`.  This is the per-step exposure bound.
  The full cycle-exposure assembly (matching of cycle edges, union over
  networks) is in `notes/dense-phase2.md`; this file does not by itself
  formalize that assembly, and no headline should cite it as doing so.
* Separation is load-bearing: target margin alone is satisfied by
  `y = 0`.  `dense_margin_separation_nonzero` records that margin plus
  a strict separation gap against a non-target excludes `y = 0`.
* `dense_product` is the designed product pair code identity
  `|s_i + s_j| - 1 = s_i * s_j` for `s_i, s_j ∈ {±1}`, with the
  empty/singleton/complement edge cases stated as lemmas, not hidden.
  Product binding itself is prior art (VSA/HDC); only the pricing in
  this model is ours.  See `notes/dense-phase2.md`.
* `dense_pair_exact_count` is exact writing of an independent random
  dense pair codebook (2-AND output code), by `lower_a`: at most `2^B`
  of the `2^(m'*n)` pair codebooks are written by a size-`≤ B` network,
  for arbitrary input vectors.  Weak/argmax pair readout is a different
  task and is not claimed here.
-/

/-- Dense ±1 sign of a Boolean codeword entry, as a real. -/
def denseSign {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℝ :=
  if x i then 1 else -1

lemma denseSign_sq {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (denseSign x i) ^ 2 = 1 := by
  unfold denseSign; split_ifs <;> norm_num

/-- Inner product of a dense ±1 codeword with a real output vector. -/
def denseInner {n : ℕ} (x : Fin n → Bool) (y : Fin n → ℝ) : ℝ :=
  ∑ i, denseSign x i * y i

/-- Squared norm of a real output vector. -/
def normSq {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, (y i) ^ 2

lemma normSq_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ normSq y :=
  sum_nonneg fun i _ => sq_nonneg _

lemma normSq_pos {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < normSq y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩

set_option maxHeartbeats 1000000 in
/-- Exponential moment of a Rademacher inner product:
    `∑ x, exp (t * <s x, y>) ≤ 2^n * exp (t^2 * ||y||^2 / 2)`. -/
lemma dense_exp_moment {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    ∑ x : Fin n → Bool, Real.exp (t * denseInner x y)
      ≤ (2 : ℝ) ^ n * Real.exp (t ^ 2 * normSq y / 2) := by
  have hfactor : ∀ x : Fin n → Bool,
      Real.exp (t * denseInner x y)
        = ∏ i, Real.exp (t * ((if x i then (1 : ℝ) else -1) * y i)) := by
    intro x
    rw [denseInner, Finset.mul_sum, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    simp [denseSign]
  have hsumprod : (∑ x : Fin n → Bool, Real.exp (t * denseInner x y))
      = ∏ i, (∑ b : Bool, Real.exp (t * ((if b then (1 : ℝ) else -1) * y i))) := by
    rw [sum_congr rfl fun x _ => hfactor x]
    symm
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hsumprod]
  have hterm : ∀ i : Fin n,
      (∑ b : Bool, Real.exp (t * ((if b then (1 : ℝ) else -1) * y i)))
        ≤ 2 * Real.exp ((t * y i) ^ 2 / 2) := by
    intro i
    rw [Fintype.sum_bool]
    have hcosh : Real.exp (t * y i) + Real.exp (-(t * y i))
        = 2 * Real.cosh (t * y i) := by
      rw [Real.cosh_eq]; ring
    have e1 : t * ((if true then (1 : ℝ) else -1) * y i) = t * y i := by simp
    have e2 : t * ((if false then (1 : ℝ) else -1) * y i) = -(t * y i) := by simp
    rw [e1, e2, hcosh]
    have := Real.cosh_le_exp_half_sq (t * y i)
    linarith
  calc ∏ i, (∑ b : Bool, Real.exp (t * ((if b then (1 : ℝ) else -1) * y i)))
      ≤ ∏ i, (2 * Real.exp ((t * y i) ^ 2 / 2)) :=
        prod_mono univ (fun i _ => sum_nonneg fun b _ => (Real.exp_pos _).le)
          fun i _ => hterm i
    _ = (2 : ℝ) ^ n * Real.exp (t ^ 2 * normSq y / 2) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          ← Real.exp_sum]
        congr 1
        congr 1
        rw [normSq, Finset.mul_sum, Finset.sum_div]
        refine sum_congr rfl fun i _ => by ring

open Classical in
/-- Hoeffding cap count: at most `2^n * exp (-(a^2 / (2 ||y||^2)))`
    dense codewords have inner product at least `a` with `y ≠ 0`,
    for `a ≥ 0`. -/
theorem dense_cap_count {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0)
    {a : ℝ} (ha : 0 ≤ a) :
    ((univ.filter fun x : Fin n → Bool => a ≤ denseInner x y).card : ℝ)
      ≤ (2 : ℝ) ^ n * Real.exp (-(a ^ 2 / (2 * normSq y))) := by
  set q := normSq y with hq
  have hqpos : 0 < q := normSq_pos hy
  set t := a / q with ht
  have ht0 : 0 ≤ t := div_nonneg ha hqpos.le
  have hmarkov :
      ((univ.filter fun x : Fin n → Bool => a ≤ denseInner x y).card : ℝ)
          * Real.exp (t * a)
        ≤ ∑ x : Fin n → Bool, Real.exp (t * denseInner x y) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun x hx => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun x _ _ => (Real.exp_pos _).le)
    have hx' := (mem_filter.mp hx).2
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' ht0)
  have hmoment := dense_exp_moment y t
  have hexp : Real.exp (t * a) = Real.exp (a ^ 2 / q) := by
    congr 1; rw [ht]; field_simp
  have hmain :
      ((univ.filter fun x : Fin n → Bool => a ≤ denseInner x y).card : ℝ)
          * Real.exp (a ^ 2 / q)
        ≤ (2 : ℝ) ^ n * Real.exp (a ^ 2 / (2 * q)) := by
    rw [hexp] at hmarkov
    refine hmarkov.trans ?_
    refine hmoment.trans_eq ?_
    congr 1
    congr 1
    rw [ht, ← hq]
    field_simp
  have hpos : (0 : ℝ) < Real.exp (a ^ 2 / q) := Real.exp_pos _
  have hdiv : ((univ.filter fun x : Fin n → Bool => a ≤ denseInner x y).card : ℝ)
      ≤ ((2 : ℝ) ^ n * Real.exp (a ^ 2 / (2 * q))) / Real.exp (a ^ 2 / q) :=
    (le_div_iff₀ hpos).mpr hmain
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 1
  congr 1
  field_simp
  ring

open Classical in
/-- Constant-normalized-margin cap: at most
    `2^n * exp (-(γ^2 * n / 2))` dense codewords satisfy
    `γ * sqrt(n) * ||y|| ≤ <s x, y>`, for `y ≠ 0` and `γ ≥ 0`.
    This is the per-step bound; `γ = Ω(1)` makes the cap an
    `exp (-Ω(n))` fraction of all codewords.  Weak margin
    (`γ = sqrt(s/n)`, `s = O(log m)`) gives only a polynomially
    small fraction and is not ruled out by this lemma. -/
theorem dense_margin_cap_count {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((univ.filter fun x : Fin n → Bool =>
      γ * Real.sqrt n * Real.sqrt (normSq y) ≤ denseInner x y).card : ℝ)
      ≤ (2 : ℝ) ^ n * Real.exp (-(γ ^ 2 * n / 2)) := by
  have hqpos : 0 < normSq y := normSq_pos hy
  have ha : 0 ≤ γ * Real.sqrt n * Real.sqrt (normSq y) := by positivity
  refine (dense_cap_count hy ha).trans_eq ?_
  congr 1
  congr 1
  have h1 : (γ * Real.sqrt n * Real.sqrt (normSq y)) ^ 2
      = γ ^ 2 * n * normSq y := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n),
      Real.sq_sqrt hqpos.le]
  rw [h1]
  field_simp

/-- Margin alone does not exclude `y = 0`; margin plus a strict
    separation gap against one non-target does.  Formally: if the
    target inner product exceeds the non-target inner product, then
    `y ≠ 0`.  Any threshold headline must carry separation. -/
lemma dense_margin_separation_nonzero {n : ℕ} {y : Fin n → ℝ}
    {x z : Fin n → Bool} (hsep : denseInner z y < denseInner x y) :
    y ≠ 0 := by
  rintro rfl
  simp [denseInner] at hsep

/-- Designed product pair code, entrywise identity:
    `|s_i + s_j| - 1 = s_i * s_j` for signs `s_i, s_j ∈ {±1}`
    (integers).  Product binding is prior art (VSA/HDC). -/
lemma dense_product_entry {a b : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) : |a + b| - 1 = a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Empty-input edge of the product code: the zero sum maps to `-1`
    entrywise, not `0`.  An activity/count channel or an extra
    zero-detection layer is required; this is not automatic. -/
lemma dense_product_empty : |(0 : ℤ) + 0| - 1 = -1 := by norm_num

/-- Complement edge: `c_j = -c_i` gives the same zero sum as the
    empty input, so pair sum alone cannot distinguish them. -/
lemma dense_product_complement {a : ℤ} (ha : a = 1 ∨ a = -1) :
    |a + (-a)| - 1 = -1 := by simp

/-- Singleton edge: one active feature gives `0` entrywise in the
    product format (`|s_i| - 1 = 0`), i.e. no pair is reported. -/
lemma dense_product_singleton {a : ℤ} (ha : a = 1 ∨ a = -1) :
    |a| - 1 = 0 := by rcases ha with rfl | rfl <;> norm_num

open Classical in
/-- Exact writing of an independent dense pair codebook (2-AND output
    code): for arbitrary input vectors `inp` (one per pair feature)
    and any permutation `π` of pair features, at most `2^B` of the
    `2^(m'*n)` dense pair codebooks are written exactly by a network
    of size `≤ B` bits, in 0/1 format.  In particular success on at
    least half of pair codebooks forces `m' * n ≤ B + 1`.
    Weak/argmax pair readout is not claimed. -/
theorem dense_pair_exact_count {m' n D B : ℕ}
    (inp : Fin m' → Fin n → ℤ) (π : Equiv.Perm (Fin m')) :
    ((univ.filter fun c' : Fin m' → Fin n → Bool =>
      ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = denseEmb (c' (π k))).card : ℝ)
      ≤ 2 ^ B := by
  have h := lower_a (D := D) (n := n) B inp (denseEmb (n := n))
    denseEmb_injective π
  convert h using 2
  congr 1
  ext c'
  simp

open Classical in
/-- Bits form of `dense_pair_exact_count`. -/
theorem dense_pair_exact_bits {m' n D B : ℕ}
    (inp : Fin m' → Fin n → ℤ) (π : Equiv.Perm (Fin m'))
    (hprob : (1 / 2 : ℝ) * 2 ^ (m' * n) ≤
      ((univ.filter fun c' : Fin m' → Fin n → Bool =>
        ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = denseEmb (c' (π k))).card : ℝ)) :
    m' * n ≤ B + 1 := by
  by_contra hcon
  push Not at hcon
  have hlt : (2 : ℝ) ^ (B + 1) < 2 ^ (m' * n) :=
    pow_lt_pow_right₀ (by norm_num) hcon
  have hcount := dense_pair_exact_count (D := D) (B := B) inp π
  rw [pow_succ] at hlt
  linarith

end SuperGap
