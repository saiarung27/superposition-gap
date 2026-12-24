import Mathlib
open Finset
namespace SuperGap
set_option linter.deprecated false

/-- Bit cost of an integer parameter: 0 costs one bit, `a ≠ 0` costs `3 + 2⌊log₂|a|⌋`. -/
def cost (a : ℤ) : ℕ := if a = 0 then 1 else 3 + 2 * Nat.log 2 a.natAbs

/-- Partial Kraft sum over positive integers below `2^K`. -/
lemma kraft_pos (K : ℕ) :
    ∑ a ∈ Ico 1 (2 ^ K), (1 / 2 : ℝ) ^ (3 + 2 * Nat.log 2 a) = 1 / 4 * (1 - (1 / 2) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_two_pow (n := K))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)), ih]
    have : ∑ a ∈ Ico (2 ^ K) (2 ^ (K + 1)), (1 / 2 : ℝ) ^ (3 + 2 * Nat.log 2 a)
        = ∑ a ∈ Ico (2 ^ K) (2 ^ (K + 1)), (1 / 2 : ℝ) ^ (3 + 2 * K) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ico] at ha
      rw [Nat.log_eq_of_pow_le_of_lt_pow ha.1 ha.2]
    rw [this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h2 : 2 ^ (K + 1) - 2 ^ K = 2 ^ K := by rw [pow_succ]; omega
    rw [h2]
    have h3 : (1 / 2 : ℝ) ^ (3 + 2 * K) = 1 / 8 * ((1 / 2) ^ K * (1 / 2) ^ K) := by ring
    have h4 : (2 : ℝ) ^ K * (1 / 2) ^ K = 1 := by rw [← mul_pow]; norm_num
    rw [h3]; push_cast
    calc _ = 1 / 4 * (1 - (1 / 2 : ℝ) ^ K) + 1 / 8 * ((2 : ℝ) ^ K * (1 / 2) ^ K) * (1 / 2) ^ K := by ring
      _ = _ := by rw [h4]; ring

/-- Kraft's inequality for the parameter cost, on any finite set of integers. -/
lemma kraft (s : Finset ℤ) : ∑ a ∈ s, (1 / 2 : ℝ) ^ cost a ≤ 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ s, a.natAbs < 2 ^ K :=
    ⟨s.sup Int.natAbs, fun a ha => lt_of_le_of_lt (Finset.le_sup (f := Int.natAbs) ha) Nat.lt_two_pow_self⟩
  let P := Ico 1 (2 ^ K)
  have hsub : s ⊆ insert 0 (P.image (fun n : ℕ => (n : ℤ)) ∪ P.image (fun n : ℕ => -(n : ℤ))) := by
    intro a ha
    have := hK a ha
    simp only [mem_insert, mem_union, mem_image, P, mem_Ico]
    rcases lt_trichotomy a 0 with h | h | h
    · right; right; exact ⟨a.natAbs, ⟨by omega, this⟩, by omega⟩
    · left; exact h
    · right; left; exact ⟨a.natAbs, ⟨by omega, this⟩, by omega⟩
  have hnn : ∀ a : ℤ, 0 ≤ (1 / 2 : ℝ) ^ cost a := fun a => by positivity
  have e1 : ∑ a ∈ P.image (fun n : ℕ => (n : ℤ)), (1 / 2 : ℝ) ^ cost a = 1 / 4 * (1 - (1 / 2) ^ K) := by
    rw [Finset.sum_image (by intro a _ b _ h; simpa using h), ← kraft_pos]
    refine Finset.sum_congr rfl fun a ha => ?_
    have : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    simp [cost, show a ≠ 0 by omega]
  have e2 : ∑ a ∈ P.image (fun n : ℕ => -(n : ℤ)), (1 / 2 : ℝ) ^ cost a = 1 / 4 * (1 - (1 / 2) ^ K) := by
    rw [Finset.sum_image (by intro a _ b _ h; simpa using h), ← kraft_pos]
    refine Finset.sum_congr rfl fun a ha => ?_
    have : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    simp [cost, show a ≠ 0 by omega]
  have hp : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  set P1 := P.image (fun n : ℕ => (n : ℤ))
  set P2 := P.image (fun n : ℕ => -(n : ℤ))
  let F : ℤ → ℝ := fun a => (1 / 2 : ℝ) ^ cost a
  have u1 : ∑ a ∈ s, F a ≤ ∑ a ∈ insert 0 (P1 ∪ P2), F a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hnn a
  have u2 : ∑ a ∈ insert 0 (P1 ∪ P2), F a ≤ F 0 + ∑ a ∈ P1 ∪ P2, F a := by
    by_cases h : (0 : ℤ) ∈ P1 ∪ P2
    · rw [Finset.insert_eq_of_mem h]; linarith [show 0 ≤ F 0 from hnn 0]
    · rw [Finset.sum_insert h]
  have u3 : ∑ a ∈ P1 ∪ P2, F a ≤ ∑ a ∈ P1, F a + ∑ a ∈ P2, F a := by
    rw [← Finset.sum_union_inter]
    linarith [Finset.sum_nonneg (s := P1 ∩ P2) fun a _ => (show 0 ≤ F a from hnn a)]
  have u4 : F 0 = 1 / 2 := by simp [F, cost]
  have e1' : ∑ a ∈ P1, F a = 1 / 4 * (1 - (1 / 2) ^ K) := e1
  have e2' : ∑ a ∈ P2, F a = 1 / 4 * (1 - (1 / 2) ^ K) := e2
  show ∑ a ∈ s, F a ≤ 1
  linarith

/-- At most `2^B` integer parameter vectors have total cost at most `B`. -/
theorem card_le_of_cost {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (S : Finset (ι → ℤ))
    (hS : ∀ f ∈ S, ∑ i, cost (f i) ≤ B) : (S.card : ℝ) ≤ 2 ^ B := by
  let V : Finset ℤ := S.biUnion fun f => univ.image f
  have hsub : S ⊆ Fintype.piFinset fun _ : ι => V := by
    intro f hf
    rw [Fintype.mem_piFinset]
    exact fun i => mem_biUnion.mpr ⟨f, hf, mem_image_of_mem _ (mem_univ _)⟩
  let F : ℤ → ℝ := fun a => (1 / 2 : ℝ) ^ cost a
  have hF : ∀ a, 0 ≤ F a := fun a => by positivity
  have h1 : ∑ f ∈ S, ∏ i, F (f i) ≤ 1 := by
    have v1 : ∑ f ∈ S, ∏ i, F (f i) ≤ ∑ f ∈ Fintype.piFinset fun _ : ι => V, ∏ i, F (f i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => Finset.prod_nonneg fun i _ => hF _
    have v2 : ∑ f ∈ Fintype.piFinset fun _ : ι => V, ∏ i, F (f i) = (∑ a ∈ V, F a) ^ Fintype.card ι := by
      rw [← Finset.prod_univ_sum (fun _ : ι => V) (fun _ a => F a), Finset.prod_const, Finset.card_univ]
    have v3 : (∑ a ∈ V, F a) ^ Fintype.card ι ≤ 1 :=
      pow_le_one₀ (Finset.sum_nonneg fun a _ => hF a) (kraft V)
    linarith
  have h2 : (S.card : ℝ) * (1 / 2) ^ B ≤ 1 := by
    refine le_trans ?_ h1
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    show (1 / 2 : ℝ) ^ B ≤ ∏ i, (1 / 2 : ℝ) ^ cost (f i)
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hS f hf)
  have h3 : (1 / 2 : ℝ) ^ B * 2 ^ B = 1 := by rw [← mul_pow]; norm_num
  calc (S.card : ℝ) = S.card * (1 / 2) ^ B * 2 ^ B := by rw [mul_assoc, h3, mul_one]
    _ ≤ 1 * 2 ^ B := by gcongr
    _ = _ := one_mul _

/-- The rectified linear unit on integers. -/
def relu (z : ℤ) : ℤ := max z 0

/-- A network of depth `D` and width `n`: integer weights (column `none` is the bias). -/
abbrev Net (D n : ℕ) := Fin D × Fin n × Option (Fin n) → ℤ

def layer {n : ℕ} (A : Fin n → Option (Fin n) → ℤ) (z : Fin n → ℤ) : Fin n → ℤ :=
  fun i => relu (∑ j, A i (some j) * z j + A i none)

/-- The map computed by the network: its layers applied in order. -/
def Net.eval {D n : ℕ} (N : Net D n) (z : Fin n → ℤ) : Fin n → ℤ :=
  (List.finRange D).foldl (fun y l => layer (fun i j => N (l, i, j)) y) z

/-- Total number of bits. -/
def Net.size {D n : ℕ} (N : Net D n) : ℕ := ∑ e, cost (N e)

lemma finite_size (D n B : ℕ) : {N : Net D n | N.size ≤ B}.Finite := by
  by_contra h
  obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq h (2 ^ B + 1)
  have := card_le_of_cost B S fun f hf => hS hf
  rw [hc] at this; push_cast at this; linarith

noncomputable def nets (D n B : ℕ) : Finset (Net D n) := (finite_size D n B).toFinset

lemma mem_nets {D n B : ℕ} {N : Net D n} : N ∈ nets D n B ↔ N.size ≤ B := by simp [nets]

theorem card_nets (D n B : ℕ) : ((nets D n B).card : ℝ) ≤ 2 ^ B :=
  card_le_of_cost B _ fun _ hf => mem_nets.mp hf

end SuperGap
