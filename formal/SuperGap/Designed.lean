import SuperGap.DictNet
import SuperGap.Size
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- Entries of the designed code: digits, products `(1 - i_k) i_l`, and a constant. -/
abbrev CI (L : ℕ) := Fin L ⊕ ((Fin L × Fin L) ⊕ Unit)

/-- The code word of the digit string `d` (for `v = 1`). -/
def cw {L : ℕ} (d : Fin L → Bool) (v : Bool) : CI L → ℤ
  | .inl l => bi (d l)
  | .inr (.inl (k, l)) => prd d k l
  | .inr (.inr ()) => bi v

lemma prd_bits {L : ℕ} (d : Fin L → Bool) (k l) : prd d k l = 0 ∨ prd d k l = 1 := by
  rw [prd]; cases d k <;> cases d l <;> simp

/-- The code has entries 0 and 1, and different digit strings have different words. -/
lemma cw_bits {L : ℕ} (d : Fin L → Bool) (v z) : cw d v z = 0 ∨ cw d v z = 1 := by
  rcases z with l | ⟨k, l⟩ | _
  · exact bi_cases _
  · exact prd_bits _ _ _
  · exact bi_cases _

section Sep
variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : ℕ} (dig : κ → Fin L → Bool)

/-- The input `c(S)`. -/
def cS (S : Finset κ) (z : CI L) : ℤ := ∑ i ∈ S, cw (dig i) true z

def oel {α : Type} (o : Option κ) (z : α) (f : κ → α) : α := match o with | none => z | some i => f i

/-- What the separation stage returns: registers `p true`, `p false`. -/
structure IsSep (S : Finset κ) (p : Bool → Option κ) : Prop where
  sum : ∀ f : κ → ℤ, ∑ i ∈ S, f i = oel (p true) 0 f + oel (p false) 0 f
  two : (p false).isSome = true ↔ S.card = 2
  pair : ∀ j, p false = some j → ∃ i, p true = some i ∧ i ≠ j ∧ S = {i, j}

lemma sep_sem (hd : Function.Injective dig) (S : Finset κ) (hS : S.card ≤ 2) :
    ∃ p : Bool → Option κ, IsSep S p ∧
      (∀ l, regA (fun l => cS dig S (.inl l)) (fun k l => cS dig S (.inr (.inl (k, l)))) (cS dig S (.inr (.inr ()))) l
        = bi (oel (p true) false fun i => dig i l)) ∧
      (∀ l, regB (fun l => cS dig S (.inl l)) (fun k l => cS dig S (.inr (.inl (k, l)))) (cS dig S (.inr (.inr ()))) l
        = bi (oel (p false) false fun i => dig i l)) ∧
      cS dig S (.inr (.inr ())) - nu2 (cS dig S (.inr (.inr ()))) = bi (p true).isSome ∧
      nu2 (cS dig S (.inr (.inr ()))) = bi (p false).isSome := by
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with h | h | h
  · rw [card_eq_zero] at h; subst h
    have e := fun l => separation_le_one (L := L) (fun _ => 0) (fun _ _ => 0) 0 (Or.inl rfl) (fun _ => Or.inl rfl) (by simp) l
    refine ⟨fun _ => none, ⟨by simp [oel], by simp, by simp⟩, fun l => ?_, fun l => ?_, ?_, ?_⟩
    · simpa [cS, oel] using (e l).1
    · simpa [cS, oel] using (e l).2
    · simp [cS, nu2, relu]
    · simp [cS, nu2, relu]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have e := fun l => separation_le_one (L := L) (fun l => bi (dig i l)) (fun k l => prd (dig i) k l) 1 (Or.inr rfl)
      (fun l => bi_cases _) (fun k l => by rcases prd_bits (dig i) k l with h | h <;> rw [h] <;> norm_num) l
    refine ⟨fun o => if o then some i else none, ⟨by simp [oel], by simp, by simp⟩, fun l => ?_, fun l => ?_, ?_, ?_⟩
    · simpa [cS, oel, cw] using (e l).1
    · simpa [cS, oel, cw] using (e l).2
    · simp [cS, cw, nu2, relu]
    · simp [cS, cw, nu2, relu]
  · -- order the two features by their first different digit
    have key : ∃ i j, i ≠ j ∧ S = {i, j} ∧ ∃ l₀, dig i l₀ = false ∧ dig j l₀ = true ∧ ∀ l < l₀, dig i l = dig j l := by
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
      have hne : (univ.filter fun l => dig i l ≠ dig j l).Nonempty := by
        obtain ⟨l, hl⟩ := Function.ne_iff.mp fun h => hij (hd h); exact ⟨l, by simp [hl]⟩
      obtain ⟨l₀, h0, hmin⟩ := exists_min_image _ id hne
      simp only [mem_filter, mem_univ, true_and, id] at h0 hmin
      have hlt : ∀ l < l₀, dig i l = dig j l := fun l hl => by
        by_contra hn; exact absurd (hmin l hn) (not_le.mpr hl)
      cases hi : dig i l₀ with
      | false => exact ⟨i, j, hij, rfl, l₀, hi, by rw [hi] at h0; simpa using h0.symm, hlt⟩
      | true => exact ⟨j, i, hij.symm, pair_comm i j, l₀, by rw [hi] at h0; simpa using h0.symm, hi, fun l hl => (hlt l hl).symm⟩
    obtain ⟨i, j, hij, rfl, l₀, h0, h1, hlt⟩ := key
    have e := separation_two (dig i) (dig j) l₀ h0 h1 hlt
    have c2 : cS dig {i, j} (.inr (.inr ())) = 2 := by simp [cS, sum_pair hij, cw]
    have cs : (fun l => cS dig {i, j} (.inl l)) = fun l => bi (dig i l) + bi (dig j l) := by
      funext l; simp [cS, sum_pair hij, cw]
    have cq : (fun k l => cS dig {i, j} (.inr (.inl (k, l)))) = fun k l => prd (dig i) k l + prd (dig j) k l := by
      funext k l; simp [cS, sum_pair hij, cw]
    refine ⟨fun o => if o then some i else some j, ⟨fun f => by simp [oel, sum_pair hij], by simp [card_pair hij], ?_⟩,
      fun l => ?_, fun l => ?_, ?_, ?_⟩
    · intro j' hj'; simp at hj'; subst hj'; exact ⟨i, by simp, hij, rfl⟩
    · rw [cs, cq, c2]; simpa [oel] using (e l).1
    · rw [cs, cq, c2]; simpa [oel] using (e l).2
    · rw [c2]; simp [nu2, relu]
    · rw [c2]; simp [nu2, relu]

variable {n : ℕ}
lemma cS_nonneg (S : Finset κ) (z) : 0 ≤ cS dig S z :=
  sum_nonneg fun i _ => by rcases cw_bits (dig i) true z with h | h <;> rw [h] <;> norm_num

/-- Lemma 7 as five layers. -/
theorem sepStage (hd : Function.Injective dig) (hn : 1 ≤ n) (hw : L * L + 3 * L + 3 ≤ n) (e₀ : CI L ↪ Fin n) :
    ∃ p : Setup.Inp κ → Bool → Option κ, (∀ S, IsSep S.1 (p S)) ∧
      Rz e₀ (fun z (S : Setup.Inp κ) => cS dig S.1 z) 5
        (Sum.elim (fun (z : Bool × Fin L) S => bi (oel (p S z.1) false fun i => dig i z.2))
          fun (o : Bool) S => bi (p S o).isSome) := by
  choose p hp hA hB hv1 hv2 using fun S : Setup.Inp κ => sep_sem dig hd S.1 S.2
  refine ⟨p, hp, ?_⟩
  let s : Setup.Inp κ → Fin L → ℤ := fun S l => cS dig S.1 (.inl l)
  let Q : Setup.Inp κ → Fin L → Fin L → ℤ := fun S k l => cS dig S.1 (.inr (.inl (k, l)))
  let ν : Setup.Inp κ → ℤ := fun S => cS dig S.1 (.inr (.inr ()))
  have b1 : |(-1 : ℤ)| ≤ n := by simpa using hn
  have cC : Fintype.card (CI L) = L + (L * L + 1) := by simp
  have r1 := (Rz.zero e₀ fun z (S : Setup.Inp κ) => cS dig S.1 z).step (V' := (Fin L ⊕ Unit) ⊕ CI L)
    (Sum.elim (Sum.elim (fun l S => relu (s S l - 1)) fun _ S => nu2 (ν S)) fun z S => cS dig S.1 z)
    (by rw [Fintype.card_sum, cC, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega) (by
      rintro ((l | _) | z)
      · exact ⟨fun u => u (.inl l), -1, (Fm.proj _).mono (by norm_num), b1, fun S => rfl⟩
      · exact ⟨fun u => u (.inr (.inr ())), -1, (Fm.proj _).mono (by norm_num), b1, fun S => rfl⟩
      · exact Nrn.keep _ z fun S => cS_nonneg dig _ _)
  have r2 := r1.step (V' := Fin L ⊕ (CI L ⊕ Unit))
    (Sum.elim (fun l S => del (s S) (ν S) l) (Sum.elim (fun z S => cS dig S.1 z) fun _ S => nu2 (ν S)))
    (by rw [Fintype.card_sum, Fintype.card_sum, cC, Fintype.card_fin, Fintype.card_unit]; omega) (by
      rintro (l | z | _)
      · refine ⟨fun u => u (.inr (.inl l)) - u (.inl (.inl l)) - u (.inl (.inl l)) + u (.inl (.inr ())), -1,
          (((Fm.proj _).sub (Fm.proj _)).sub (Fm.proj _)).add (Fm.proj _), b1, fun S => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, del, s]; congr 1; ring
      · exact Nrn.keep _ (Sum.inr z) fun S => cS_nonneg dig _ _
      · exact Nrn.keep _ (Sum.inl (Sum.inr ())) fun S => relu_nonneg _)
  have r3 := r2.step (V' := Fin L ⊕ (CI L ⊕ Unit))
    (Sum.elim (fun l S => fst (s S) (ν S) l) (Sum.elim (fun z S => cS dig S.1 z) fun _ S => nu2 (ν S)))
    (by rw [Fintype.card_sum, Fintype.card_sum, cC, Fintype.card_fin, Fintype.card_unit]; omega) (by
      rintro (l | z | _)
      · refine ⟨fun u => u (.inl l) - ∑ l', (if l' < l then 1 else 0) * u (.inl l'), 0,
          ((Fm.proj _).sub (Fm.sum 1 Sum.inl Sum.inl_injective _ fun l' => by split_ifs <;> simp)).mono (by norm_num),
          by simp, fun S => ?_⟩
        simp only [Sum.elim_inl, fst, add_zero, ite_mul, one_mul, zero_mul, ← sum_filter]
      · exact Nrn.keep _ (Sum.inr (Sum.inl z)) fun S => cS_nonneg dig _ _
      · exact Nrn.keep _ (Sum.inr (Sum.inr ())) fun S => relu_nonneg _)
  have r4 := r3.step (V' := (Fin L × Fin L) ⊕ (Fin L ⊕ (Fin L ⊕ (Unit ⊕ Unit))))
    (Sum.elim (fun z S => relu (2 * fst (s S) (ν S) z.1 + Q S z.1 z.2 - 2))
      (Sum.elim (fun l S => relu (s S l - 2 * nu2 (ν S))) (Sum.elim (fun l S => s S l)
        (Sum.elim (fun _ S => ν S) fun _ S => nu2 (ν S)))))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega) (by
      rintro (⟨k, l⟩ | l | l | _ | _)
      · refine ⟨fun u => u (.inl k) + u (.inl k) + u (.inr (.inl (.inr (.inl (k, l))))), -2,
          (((Fm.proj _).add (Fm.proj _)).add (Fm.proj _)).mono (L := 4) (by norm_num), ?_, fun S => ?_⟩
        · have : 2 ≤ n := by omega
          simpa using this
        · simp only [Sum.elim_inl, Sum.elim_inr, Q]; congr 1; ring
      · refine ⟨fun u => u (.inr (.inl (.inl l))) - u (.inr (.inr ())) - u (.inr (.inr ())), 0,
          (((Fm.proj _).sub (Fm.proj _)).sub (Fm.proj _)).mono (by norm_num), by simp, fun S => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, s]; congr 1; ring
      · exact Nrn.keep _ (Sum.inr (Sum.inl (Sum.inl l))) fun S => cS_nonneg dig _ _
      · exact Nrn.keep _ (Sum.inr (Sum.inl (Sum.inr (Sum.inr ())))) fun S => cS_nonneg dig _ _
      · exact Nrn.keep _ (Sum.inr (Sum.inr ())) fun S => relu_nonneg _)
  have fa : ∀ l : Fin L, Fm 2 fun u : (Fin L × Fin L) ⊕ (Fin L ⊕ (Fin L ⊕ (Unit ⊕ Unit))) → ℤ =>
      ∑ k, (if k ≠ l then 1 else 0) * u (.inl (k, l)) + u (.inr (.inl l)) := fun l =>
    (Fm.sum 1 (fun k => Sum.inl (k, l)) (fun _ _ h => by simpa using h) _ fun k => by split_ifs <;> simp).add (Fm.proj _)
  have ea : ∀ S l, ∑ k, (if k ≠ l then 1 else 0) * relu (2 * fst (s S) (ν S) k + Q S k l - 2)
      + relu (s S l - 2 * nu2 (ν S)) = regA (s S) (Q S) (ν S) l := by
    intro S l; simp only [regA, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine r4.step _ (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) ?_
  rintro (⟨o, l⟩ | o)
  · cases o
    · refine ⟨fun u => u (.inr (.inr (.inl l))) - (∑ k, (if k ≠ l then 1 else 0) * u (.inl (k, l)) + u (.inr (.inl l))), 0,
        ((Fm.proj _).sub (fa l)).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ea]
      rw [show s S l - regA (s S) (Q S) (ν S) l = regB (s S) (Q S) (ν S) l from rfl, hB S l, relu_bi]
    · refine ⟨_, 0, (fa l).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ea]
      rw [hA S l, relu_bi]
  · cases o
    · refine ⟨fun u => u (.inr (.inr (.inr (.inr ())))), 0, (Fm.proj _).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Sum.elim_inr, add_zero]; rw [hv2 S, relu_bi]
    · refine ⟨fun u => u (.inr (.inr (.inr (.inl ())))) - u (.inr (.inr (.inr (.inr ())))), 0,
        ((Fm.proj _).sub (Fm.proj _)).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr, add_zero]; rw [hv1 S, relu_bi]

/-- **Theorem 1, permutations**, for given width parameters. -/
theorem designed_perm_core (hd : Function.Injective dig) (π : Equiv.Perm κ) {h l N : ℕ} (hN : N = 2 ^ h) (hl2 : 2 ≤ l)
    (hl : l ≤ N) (hll : l ^ 2 ≤ 4 * N) (h1 : 2 ^ l * l ≤ 4 * N ^ 2) (hL : L ≤ l) (hn : n = 200 * N) (e₀ e' : CI L ↪ Fin n) :
    Realized e₀ (fun z (S : Setup.Inp κ) => cS dig S.1 z) 10 e'
      (fun z (S : Setup.Inp κ) => cS dig (S.1.map π.toEmbedding) z) := by
  classical
  have hLL : L * L ≤ l ^ 2 := by rw [sq]; exact Nat.mul_le_mul hL hL
  obtain ⟨p, hp, r5⟩ := sepStage dig hd (n := n) (by omega) (by omega) e₀
  have h1' : 2 ^ L * l ≤ 4 * N ^ 2 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hL)).trans h1
  obtain ⟨A, B, hA, a1, a2⟩ := split_bits h L l N hN 4 h1' (by omega)
  have a3 : 2 ^ B ≤ 4 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans a2
  have a4 : 2 ^ B * L ≤ 4 * N := (Nat.mul_le_mul_left _ hL).trans a2
  let T : (Fin L → Bool) → Fin L → Bool := fun d => if h : ∃ i, dig i = d then dig (π h.choose) else fun _ => false
  have hT : ∀ i, T (dig i) = dig (π i) := by
    intro i
    have hx : ∃ i', dig i' = dig i := ⟨i, rfl⟩
    simp only [T, dif_pos hx, hd hx.choose_spec]
  have r8 := tableStage' (J := Bool) (Vc := Bool) hA r5 T (fun o i => .inl (o, i)) (fun _ _ _ h => by simpa using h)
    (fun o => .inr o) Sum.inr (fun o S i => oel (p S o) false fun a => dig a i) (fun o S => (p S o).isSome)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => bi_nonneg _) (by omega) (by omega)
    (by simp only [Fintype.card_bool]; omega) (by simp only [Fintype.card_bool, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_bool, Fintype.card_fin]; omega)
  let d : Bool → Setup.Inp κ → Fin L → Bool := fun o S l => (p S o).isSome && T (fun i => oel (p S o) false fun a => dig a i) l
  have hd' : ∀ o S z, cw (d o S) (p S o).isSome z = oel (p S o) 0 fun i => cw (dig (π i)) true z := by
    intro o S z
    simp only [d]
    cases ho : p S o with
    | none =>
      simp only [oel, Option.isSome_none, Bool.false_and]
      rcases z with l | ⟨k, l⟩ | _ <;> simp [cw, prd]
    | some i =>
      have : (fun i_1 => oel (some i) false fun a => dig a i_1) = dig i := rfl
      simp only [Option.isSome_some, Bool.true_and, this, hT, oel]
  have r9 := r8.step (V' := Bool × CI L) (fun z S => cw (d z.1 S) (p S z.1).isSome z.2)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega) (by
      rintro ⟨o, l | ⟨k, l⟩ | _⟩
      · exact Nrn.keep _ (Sum.inl (o, l)) fun S => bi_nonneg _
      · refine ⟨fun u => u (.inl (o, l)) - u (.inl (o, k)), 0, ((Fm.proj _).sub (Fm.proj _)).mono (by norm_num),
          by simp, fun S => ?_⟩
        simp only [Sum.elim_inl, add_zero, cw]; exact (write_products (d o S) k l).symm
      · exact Nrn.keep _ (Sum.inr o) fun S => bi_nonneg _)
  refine r9.finish _ e' fun z => ?_
  refine ⟨fun u => u (true, z) + u (false, z), 0, ((Fm.proj _).add (Fm.proj _)).mono (by norm_num), by simp, fun S => ?_⟩
  have e : cS dig (S.1.map π.toEmbedding) z = cw (d true S) (p S true).isSome z + cw (d false S) (p S false).isSome z := by
    rw [hd', hd', cS, sum_map]; exact (hp S).sum fun i => cw (dig (π i)) true z
  simp only [add_zero, ← e]
  exact (relu_of (cS_nonneg dig _ _)).symm
end Sep
end SuperGap
