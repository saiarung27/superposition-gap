import SuperGap.Lower
open Finset
namespace SuperGap
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Dense codes, exact permutation: the counting core

Scope, stated exactly (each qualifier is load-bearing):

* **Exact, same code in and out.** The network must output the very
  codeword `denseEmb (c (π k))` on input `denseEmb (c k)`, for every
  feature `k`. This file says nothing about weak-margin / argmax /
  fingerprint readout, and nothing about constant-normalized-margin
  threshold readout; those are different tasks, not corollaries here.
* **0/1 format, not literal ±1 output.** A dense ±1 codeword is written
  here in the 0/1 format (`true ↦ 1`, `false ↦ 0`). `Net.layer` applies
  `relu` at every layer including the last, so a `Net` never outputs
  `-1`; claiming literal ±1 output from this model would be false.
  The count is a description-cost statement and is invariant under
  this injective recoding.
* **Random = uniform codebook, network chosen after seeing it.**
  `dense_exact_count` bounds how many of the `2^(m*n)` codebooks admit
  any network of size `≤ B` at all. Designed / compressible codebooks
  are the exceptional few, not covered by any headline drawn from this.
* **`B` is description bits, not a parameter count.** `Net.size` is the
  total Kraft bit cost of the integer parameters. The width form
  therefore carries the explicit hypothesis `B ≤ β * n^2` (constant
  bits per parameter, square model). Unlimited-precision weights void
  that corollary; the count and bits forms do not need it.
* **Square model.** Width equals code length: both are `n`
  (`Net D n`). No rectangular `W ≠ n` statement is made here.
* **`π` must move most points.** The bound is governed by
  `cycles π`, fixed points included: identity (`cycles π = m`) is
  vacuous, a single cycle (`cycles π = 1`) is strongest. Any headline
  must carry a cycle condition such as `2 * cycles π ≤ m`.
* Depth `D` is unrestricted in the count (the bound is uniform in
  `D`); that only makes the exact statement stronger.
-/

/-- Dense codeword format: `true ↦ 1`, `false ↦ 0`. This is the dense
    ±1 code written in 0/1 format, the format a ReLU network can
    output; it is not a claim of literal `-1` outputs. -/
def denseEmb {n : ℕ} (x : Fin n → Bool) : Fin n → ℤ :=
  fun i => if x i then 1 else 0

lemma denseEmb_injective {n : ℕ} : Function.Injective (denseEmb (n := n)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  simp only [denseEmb] at hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

/-- A permutation of `Fin m` has at most `m` cycles, fixed points
    included. (Identity attains `m`, which is why it is vacuous.) -/
lemma cycles_le {m : ℕ} (π : Equiv.Perm (Fin m)) : cycles π ≤ m := by
  rw [← card_reps π]
  calc (reps π).card ≤ (univ : Finset (Fin m)).card := card_le_card (subset_univ _)
    _ = m := by simp

open Classical in
/-- Exact dense counting: of the `2^(m*n)` dense codebooks (same code
    in and out, written in 0/1 format), at most `2^(B + cycles π * n)`
    admit a network of description size `≤ B` bits, of any depth `D`,
    computing the permutation `π` exactly. The network may depend on
    the codebook. -/
theorem dense_exact_count {m n D B : ℕ} (π : Equiv.Perm (Fin m)) :
    ((univ.filter fun c : Fin m → Fin n → Bool =>
      ∃ N ∈ nets D n B, ∀ k, N.eval (denseEmb (c k)) = denseEmb (c (π k))).card : ℝ)
      ≤ 2 ^ (B + cycles π * n) := by
  have h := lower_b (D := D) (n := n) B (denseEmb (n := n)) denseEmb_injective π
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at h
  have heq : (2 : ℝ) ^ B * (2 ^ n) ^ cycles π = 2 ^ (B + cycles π * n) := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm n (cycles π)]
  rw [heq] at h
  convert h using 2
  congr 1
  ext c
  simp

open Classical in
/-- Bits form: if at least half of all uniform dense codebooks admit
    an exact network of size `≤ B` bits, then `(m - cycles π) * n ≤
    B + 1`. In particular a permutation with few cycles forces
    `B = Ω(m * n)` bits; identity forces nothing. -/
theorem dense_exact_bits {m n D B : ℕ} (π : Equiv.Perm (Fin m))
    (hprob : (1 / 2 : ℝ) * 2 ^ (m * n) ≤
      ((univ.filter fun c : Fin m → Fin n → Bool =>
        ∃ N ∈ nets D n B, ∀ k, N.eval (denseEmb (c k)) = denseEmb (c (π k))).card : ℝ)) :
    (m - cycles π) * n ≤ B + 1 := by
  by_contra hcon
  push Not at hcon
  have hr : cycles π ≤ m := cycles_le π
  have hmn : m * n = cycles π * n + (m - cycles π) * n := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hexp : B + cycles π * n + 1 < m * n := by omega
  have hlt : (2 : ℝ) ^ (B + cycles π * n + 1) < 2 ^ (m * n) :=
    pow_lt_pow_right₀ (by norm_num) hexp
  have hcount := dense_exact_count (m := m) (n := n) (D := D) (B := B) π
  rw [pow_succ] at hlt
  linarith

open Classical in
/-- Width form, square model (width = code length = `n`): under the
    explicit bits hypothesis `B ≤ β * n^2` — constant bits per
    parameter; unlimited precision is excluded by this hypothesis,
    not by the counting — success on at least half of uniform dense
    codebooks forces `m ≤ 2 * β * n + cycles π`. The cycle term is
    part of the statement: without a condition on `cycles π`
    (identity has `cycles π = m`) this says nothing. -/
theorem dense_exact_width {m n D B : ℕ} {β : ℝ} (π : Equiv.Perm (Fin m))
    (hB : (B : ℝ) ≤ β * n ^ 2) (hβn : 1 ≤ β * n ^ 2)
    (hprob : (1 / 2 : ℝ) * 2 ^ (m * n) ≤
      ((univ.filter fun c : Fin m → Fin n → Bool =>
        ∃ N ∈ nets D n B, ∀ k, N.eval (denseEmb (c k)) = denseEmb (c (π k))).card : ℝ)) :
    (m : ℝ) ≤ 2 * β * n + cycles π := by
  have hbits := dense_exact_bits (m := m) (n := n) (D := D) (B := B) π hprob
  have hr : cycles π ≤ m := cycles_le π
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · norm_num at hβn
    · exact_mod_cast hpos
  have hcast : ((m - cycles π : ℕ) : ℝ) * n ≤ β * n ^ 2 + β * n ^ 2 := by
    have h1 : (((m - cycles π) * n : ℕ) : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast hbits
    push_cast at h1
    linarith
  rw [Nat.cast_sub hr] at hcast
  have h2 : ((m : ℝ) - cycles π) * n ≤ (2 * β * n) * n := by
    have := hcast
    ring_nf at this ⊢
    linarith
  have h3 : (m : ℝ) - cycles π ≤ 2 * β * n := le_of_mul_le_mul_right h2 hn
  linarith

open Classical in
/-- Headline form with the cycle condition explicit: if `π` has at
    most `m / 2` cycles and `B ≤ β * n^2` bits (square model, 0/1
    format, exact same-code permutation), then success on at least
    half of uniform dense codebooks forces `m ≤ 4 * β * n`, i.e.
    `n = Ω(m)` at fixed `β`. -/
theorem dense_exact_width_of_half_cycles {m n D B : ℕ} {β : ℝ}
    (π : Equiv.Perm (Fin m)) (hcyc : 2 * cycles π ≤ m)
    (hB : (B : ℝ) ≤ β * n ^ 2) (hβn : 1 ≤ β * n ^ 2)
    (hprob : (1 / 2 : ℝ) * 2 ^ (m * n) ≤
      ((univ.filter fun c : Fin m → Fin n → Bool =>
        ∃ N ∈ nets D n B, ∀ k, N.eval (denseEmb (c k)) = denseEmb (c (π k))).card : ℝ)) :
    (m : ℝ) ≤ 4 * β * n := by
  have h := dense_exact_width (m := m) (n := n) (D := D) (B := B) π hB hβn hprob
  have hc : (2 : ℝ) * cycles π ≤ m := by exact_mod_cast hcyc
  linarith

end SuperGap
