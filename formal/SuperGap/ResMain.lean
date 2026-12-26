import SuperGap.ResNet
/-!
# Theorem K: one hidden layer for each step, for almost every relabelling

`rel π L` is the layer `L` with its outputs renamed by the permutation `π`.
-/
open Finset
namespace SuperGap.Res
open SuperGap.Depth SuperGap.Edge SuperGap.And2
set_option linter.unusedSectionVars false

variable {m P Q v r κ n : ℕ} {K : Bool → Fin m → Fin P}

/-- Hidden units. -/
abbrev H (Q P κ : ℕ) := V Q P × U Q κ × Fin 3

lemma card_H : Fintype.card (H Q P κ) = 12 * (Q * 2 ^ Q) * κ * P := by
  simp [H, V, U, Fintype.card_prod]; ring

def ct : Fin 3 → ℤ := ![1, -2, 1]

/-- The fixed linear map after the activation. It does not depend on the layer. -/
def rd (x : V Q P) (h : H Q P κ) : ℤ := if h.1 = x then ct h.2.2 else 0

lemma rd_abs (x : V Q P) (h : H Q P κ) : |rd x h| ≤ 2 := by
  obtain ⟨y, z, t⟩ := h
  unfold rd ct; split_ifs
  · fin_cases t <;> simp
  · simp

/-- Hidden values that carry the state of `g`: one unit for each coordinate. -/
def enc (K : Bool → Fin m → Fin P) (g : Fin Q → Option (Fin m)) (h : H Q P κ) : ℤ :=
  if h.2.1.1 = ∅ ∧ h.2.1.2.1.val = 0 ∧ h.2.1.2.2 = false ∧ h.2.2 = 0 then st K g h.1 else 0

lemma rd_enc (hκ : 0 < κ) (K : Bool → Fin m → Fin P) (g : Fin Q → Option (Fin m)) (x : V Q P) :
    ∑ h : H Q P κ, rd x h * enc K g h = st K g x := by
  classical
  rw [sum_eq_single (x, (∅, ⟨0, hκ⟩, false), 0)]
  · simp [rd, enc, ct]
  · rintro ⟨y, ⟨o, c, b⟩, t⟩ - hne
    by_cases h1 : y = x
    · refine mul_eq_zero_of_right _ (if_neg ?_)
      rintro ⟨h2, h3, h4, h5⟩
      simp only at h2 h3 h4 h5
      exact hne (by rw [h1, h2, h4, h5, show c = ⟨0, hκ⟩ from Fin.ext h3])
    · exact mul_eq_zero_of_left (if_neg h1) _
  · intro h; exact absurd (mem_univ _) h

section net
variable (K : Bool → Fin m → Fin P) (sl : Fin Q ≃ (Fin (r + 1) → Fin v)) (rk : Finset (Fin Q) → Fin v → Fin Q)
  (L : Layer (Fin m) (r + 1)) (T : Bool × Fin P → Bool × Fin P → Fin κ → Option (Fin m))

/-- Weights of the network layer for `L`: the reading of the units composed with the fixed linear map. -/
def lw (h : H Q P κ) (h' : Option (H Q P κ)) : ℤ :=
  h'.elim (bi sl rk h.1 h.2.1 + 1 - h.2.2.val) fun h' => wt K sl rk L T h.1 h.2.1 h'.1 * ct h'.2.2

variable {K sl rk L T}

lemma lin_eq (u : H Q P κ → ℤ) (g : Fin Q → Option (Fin m)) (hu : ∀ x, ∑ h, rd x h * u h = st K g x) (h : H Q P κ) :
    ∑ h', lw K sl rk L T h (some h') * u h' + lw K sl rk L T h none = rdg K sl rk L T h.1 h.2.1 g + 1 - h.2.2.val := by
  classical
  have e : ∑ h', lw K sl rk L T h (some h') * u h' = ∑ y, wt K sl rk L T h.1 h.2.1 y * st K g y := by
    simp only [← hu, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    rw [sum_eq_single h'.1]
    · simp [lw, rd, mul_assoc]
    · intro y _ hy; simp [rd, Ne.symm hy]
    · intro h; exact absurd (mem_univ _) h
  rw [e]; simp only [lw, Option.elim_none, rdg]; ring

lemma step_eq (hK : ∀ j k, (∀ b, K b j = K b k) → j = k)
    (hT : ∀ p u c k, T p u c = some k → k ∈ L.dom ∧ K p.1 k = p.2 ∧ K u.1 (L.S k 0) = u.2)
    (hT1 : ∀ p, ∀ k ∈ L.dom, K p.1 k = p.2 → ∃ b c, T p (b, K b (L.S k 0)) c = some k)
    (hT2 : ∀ p u u' c c' k, T p u c = some k → T p u' c' = some k → u = u' ∧ c = c')
    (u : H Q P κ → ℤ) (g : Fin Q → Option (Fin m)) (hu : ∀ x, ∑ h, rd x h * u h = st K g x) (x : V Q P) :
    ∑ h, rd x h * relu (∑ h', lw K sl rk L T h (some h') * u h' + lw K sl rk L T h none) = st K (out' sl rk L g) x := by
  classical
  simp only [lin_eq u g hu]
  rw [← hidden_step hK hT hT1 hT2 g x, Fintype.sum_prod_type, sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [Fin.sum_univ_three]
    simp only [rd, if_true, ct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
    rw [show rdg K sl rk L T x z g + 1 - 2 = rdg K sl rk L T x z g - 1 by ring]; ring
  · intro y _ hy; exact sum_eq_zero fun z _ => by simp [rd, hy]
  · intro h; exact absurd (mem_univ _) h

lemma thr_abs (hT : ∀ p u c k, T p u c = some k → k ∈ L.dom ∧ K p.1 k = p.2 ∧ K u.1 (L.S k 0) = u.2) (p c b a) :
    0 ≤ thr K L T p c b a ∧ thr K L T p c b a ≤ ((P : ℤ) ^ 2) ^ (r + 1) := by
  unfold thr
  cases T p (b, a) c with
  | none => exact ⟨by simp only [Option.elim_none]; positivity, le_rfl⟩
  | some k =>
    refine ⟨by simp, ?_⟩
    have : ls K L k < (P ^ 2) ^ (r + 1) := digits_lt _ fun i => cd_lt K _
    simp only [Option.elim_some]; exact_mod_cast this.le

lemma wt_abs (hT : ∀ p u c k, T p u c = some k → k ∈ L.dom ∧ K p.1 k = p.2 ∧ K u.1 (L.S k 0) = u.2) (x : V Q P) (z : U Q κ) (y : V Q P) :
    |wt K sl rk L T x z y| ≤ 3 * ((P : ℤ) ^ 2) ^ (r + 1) := by
  classical
  have hP : 0 < P := by have := y.2.2.isLt; omega
  set M := ((P : ℤ) ^ 2) ^ (r + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  have a1 : ∃ a : Fin (r + 1) → ℕ, (∀ i, a i < P ^ 2) ∧ ∑ i : Fin (r + 1), ((P : ℤ) ^ 2) ^ i.val * (un (sr sl rk x.1 z.1 i) false (fun a => a.val * P) y
      + un (sr sl rk x.1 z.1 i) true (fun a => a.val) y) = (∑ i, (P ^ 2) ^ i.val * a i : ℕ) := by
    have hy := y.2.2.isLt
    refine ⟨fun i => if y.1 = sr sl rk x.1 z.1 i then (if y.2.1 then y.2.2.val else y.2.2.val * P) else 0, fun i => ?_, ?_⟩
    · dsimp only; split_ifs <;> nlinarith
    · push_cast
      refine sum_congr rfl fun i _ => ?_
      congr 1; unfold un
      by_cases h1 : y.1 = sr sl rk x.1 z.1 i <;> cases h2 : y.2.1 <;> simp [h1]
  obtain ⟨a, ha, e1⟩ := a1
  have h1 : ((∑ i, (P ^ 2) ^ i.val * a i : ℕ) : ℤ) ≤ M := by have := digits_lt a ha; rw [hM]; exact_mod_cast this.le
  have h1' : (0 : ℤ) ≤ (∑ i, (P ^ 2) ^ i.val * a i : ℕ) := Int.natCast_nonneg _
  have h2 : 0 ≤ un (sr sl rk x.1 z.1 0) z.2.2 (thr K L T x.2 z.2.1 z.2.2) y ∧ un (sr sl rk x.1 z.1 0) z.2.2 (thr K L T x.2 z.2.1 z.2.2) y ≤ M := by
    unfold un; split_ifs
    · exact thr_abs hT ..
    · exact ⟨le_rfl, hM0⟩
  have h3 : |∑ s, un s false (fun _ => if s ∈ z.1 then -M else M) y| ≤ M := by
    rw [sum_eq_single y.1]
    · unfold un; split_ifs <;> simp [abs_of_nonneg hM0, hM0]
    · intro s _ hs; unfold un; rw [if_neg]; exact fun h => hs h.1.symm
    · intro h; exact absurd (mem_univ _) h
  have h3' := abs_le.mp h3
  unfold wt
  rw [e1, abs_le]
  constructor <;> linarith [h2.1, h2.2, h3'.1, h3'.2]

lemma lw_abs (hT : ∀ p u c k, T p u c = some k → k ∈ L.dom ∧ K p.1 k = p.2 ∧ K u.1 (L.S k 0) = u.2) (h : H Q P κ) (h') :
    |lw K sl rk L T h h'| ≤ (Q + 6) * ((P : ℤ) ^ 2) ^ (r + 1) := by
  have hP : 0 < P := by have := h.1.2.2.isLt; omega
  have hM1 : 1 ≤ ((P : ℤ) ^ 2) ^ (r + 1) := by exact_mod_cast Nat.one_le_pow _ _ (by positivity)
  cases h' with
  | none =>
    simp only [lw, Option.elim_none, bi]
    have hc : (h.2.1.1.card : ℤ) ≤ Q := by exact_mod_cast (card_le_univ _).trans (by simp)
    have h0 : (0 : ℤ) ≤ h.2.1.1.card := Int.natCast_nonneg _
    have ht : (h.2.2.val : ℤ) ≤ 2 := by have := h.2.2.isLt; omega
    have ht0 : (0 : ℤ) ≤ h.2.2.val := Int.natCast_nonneg _
    have := mul_le_mul_of_nonneg_left hc (zero_le_one.trans hM1)
    have h5 := mul_nonneg (zero_le_one.trans hM1) h0
    rw [abs_le]
    split_ifs <;> constructor <;> nlinarith
  | some h' =>
    simp only [lw, Option.elim_some]
    have hc : |ct h'.2.2| ≤ 2 := by unfold ct; generalize h'.2.2 = t; fin_cases t <;> simp
    rw [abs_mul]
    calc _ ≤ 3 * ((P : ℤ) ^ 2) ^ (r + 1) * 2 := mul_le_mul (wt_abs hT ..) hc (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (Int.natCast_nonneg Q) (zero_le_one.trans hM1)]
end net

lemma run_snoc (Ls : List (Layer (Fin m) r)) (L : Layer (Fin m) r) (A : Finset (Fin m)) : run (Ls ++ [L]) A = gate L (run Ls A) := by
  induction Ls generalizing A with
  | nil => rfl
  | cons M Ls ih => exact ih _

lemma fits_snoc {Ls : List (Layer (Fin m) r)} {L : Layer (Fin m) r} {A : Finset (Fin m)} (h : Fits v (Ls ++ [L]) A) : Fits v Ls A := by
  induction Ls generalizing A with
  | nil => exact h.1
  | cons M Ls ih => exact ⟨h.1, ih h.2⟩

/-- **A stack of good layers on a network with one layer of ReLU units for each**, followed by the fixed linear map `rd`. -/
theorem good_stack (hκ : 0 < κ) (hvQ : v ≤ Q) (hK : ∀ j k : Fin m, (∀ b, K b j = K b k) → j = k) (sl : Fin Q ≃ (Fin (r + 1) → Fin v))
    (e : H Q P κ ≃ Fin n) : ∀ (D : ℕ) (Ls : List (Layer (Fin m) (r + 1))), Ls.length = D → (∀ L ∈ Ls, Good K κ L) →
    ∃ N : Net D n, (∀ i, |N i| ≤ (Q + 6) * ((P : ℤ) ^ 2) ^ (r + 1)) ∧
      ∀ g : Fin Q → Option (Fin m), Distinct g → Fits v Ls (active g) → ∃ g' : Fin Q → Option (Fin m), Distinct g' ∧
        active g' = run Ls (active g) ∧ ∀ x, ∑ i, rd x (e.symm i) * N.eval (fun i => enc K g (e.symm i)) i = st K g' x := by
  obtain ⟨rk, hrk⟩ := exists_rk (v := v) hvQ
  intro D
  induction D with
  | zero =>
    intro Ls hl _
    obtain rfl := List.length_eq_zero_iff.mp hl
    refine ⟨fun i => i.1.elim0, fun i => i.1.elim0, fun g hg _ => ⟨g, hg, rfl, fun x => ?_⟩⟩
    rw [← rd_enc hκ K g x, ← Equiv.sum_comp e]; simp [Net.eval]
  | succ D ih =>
    intro Ls hl hgood
    obtain rfl | ⟨Ls', L, rfl⟩ := Ls.eq_nil_or_concat'
    · simp at hl
    obtain ⟨N, hN, hN'⟩ := ih Ls' (by simpa using hl) fun M hM => hgood M (by simp [hM])
    obtain ⟨T, hT, hT1, hT2⟩ := exists_T (hgood L (by simp))
    refine ⟨fun i => Fin.lastCases (lw K sl rk L T (e.symm i.2.1) (i.2.2.map e.symm)) (fun l => N (l, i.2)) i.1, ?_, ?_⟩
    · rintro ⟨l, i, j⟩
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp only [Fin.lastCases_last]; exact lw_abs hT ..
      · simp only [Fin.lastCases_castSucc]; exact hN _
    · intro g hg hfit
      obtain ⟨g', h1, h2, h3⟩ := hN' g hg (fits_snoc hfit)
      have hs := hfit.stop
      rw [run_snoc] at hs
      have hv : (active g').card ≤ v := by rw [h2]; exact (fits_snoc hfit).stop
      obtain ⟨a, b⟩ := out'_spec (sl := sl) (L := L) hrk h1 hv
      refine ⟨_, a, by rw [b, h2, run_snoc], fun x => ?_⟩
      rw [eval_snoc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, layer, Option.map_some, Option.map_none]
      have := step_eq (sl := sl) (rk := rk) hK hT hT1 hT2 (fun h => N.eval (fun i => enc K g (e.symm i)) (e h)) g' (fun x => by
        rw [← h3 x, ← Equiv.sum_comp e]; simp) x
      rw [← this, ← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply]
      refine sum_congr rfl fun h _ => ?_
      congr 2; congr 1
      rw [← Equiv.sum_comp e]; simp

/-! ## Random relabellings -/

/-- The layer `L` with its outputs renamed by `π`. -/
def rel (π : Equiv.Perm (Fin m)) (L : Layer (Fin m) r) : Layer (Fin m) r where
  dom := L.dom.map π.toEmbedding
  S k := L.S (π.symm k)
  inj j hj k hk h := by
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hj
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hk
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at h
    exact congrArg _ (L.inj a ha b hb h)

/-- The gates of `rel π L` are those of `L` with their outputs renamed. -/
lemma gate_rel (π : Equiv.Perm (Fin m)) (L : Layer (Fin m) r) (A : Finset (Fin m)) : gate (rel π L) A = (gate L A).map π.toEmbedding := by
  ext k
  rw [mem_map_equiv, gate, gate, mem_filter, mem_filter]
  simp only [rel, mem_map_equiv]

/-- **All but a fraction `1/(5m)` of the relabellings are good.** -/
theorem good_rel (hK : ∀ j k : Fin m, (∀ b, K b j = K b k) → j = k) (hP : 0 < P) (h1 : P ^ 2 ≤ 2 * m) (h2 : m ≤ P ^ 2) {F : ℕ} (hF0 : 1 ≤ F)
    (L : Layer (Fin m) (r + 1)) (hF : Fan F L) :
    5 * (m : ℝ) * ((univ.filter fun π : Equiv.Perm (Fin m) => ¬ (∀ p : Bool × Fin P, ∀ A : Finset (Bool × Fin P),
      ((rel π L).dom.filter fun k => K p.1 k = p.2 ∧ ∀ b, (b, K b ((rel π L).S k 0)) ∈ A).card ≤ 5 * F * A.card)).card : ℝ) ≤ m.factorial := by
  classical
  let q := (Equiv.boolProdEquivSum (Fin P))
  have key := spread_prob (m := m) (P := P) (F := F) L.dom (fun k => K false (L.S k 0)) (fun k => K true (L.S k 0)) hP h1 h2 hF0 (by
    intro a b
    by_cases h : ∃ j, K false j = a ∧ K true j = b
    · obtain ⟨j, rfl, rfl⟩ := h
      refine (card_le_card fun k hk => ?_).trans (hF j)
      obtain ⟨hk, e1, e2⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk, hK _ _ fun b => by cases b <;> assumption⟩
    · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k _ hk => h ⟨_, hk⟩)]; exact Nat.zero_le _)
    (fun p => univ.filter fun j => K (q.symm p).1 j = (q.symm p).2) (by
      intro p
      calc _ ≤ (univ : Finset (Fin P)).card := by
            refine card_le_card_of_injOn (fun j => K (!(q.symm p).1) j) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
            intro j hj k hk h
            have hj' := (mem_filter.mp (mem_coe.mp hj)).2
            have hk' := (mem_filter.mp (mem_coe.mp hk)).2
            refine hK _ _ fun b => ?_
            by_cases hb : b = (q.symm p).1
            · rw [hb, hj', hk']
            · rw [show b = !(q.symm p).1 by revert hb; cases b <;> cases (q.symm p).1 <;> simp]; exact h
        _ = P := by simp)
  refine le_trans ?_ key
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun π hπ => ?_)) (by positivity)
  rw [mem_filter] at hπ ⊢
  refine ⟨mem_univ _, fun hall => hπ.2 fun p A => ?_⟩
  have := hall (q p) (A.map q.toEmbedding)
  rw [card_map] at this
  refine le_trans ?_ this
  refine (card_le_card fun k hk => ?_).trans_eq (card_map π.toEmbedding)
  obtain ⟨hk1, hk2, hk3⟩ := mem_filter.mp hk
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hk1
  simp only [Equiv.coe_toEmbedding, rel, Equiv.symm_apply_apply] at hk2 hk3
  refine mem_map_of_mem _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha, ?_, ?_⟩, ?_⟩)
  · exact mem_map.mpr ⟨_, hk3 false, rfl⟩
  · exact mem_map.mpr ⟨_, hk3 true, rfl⟩
  · simpa using hk2

lemma exists_keys (m : ℕ) (hm : 0 < m) : ∃ P, 0 < P ∧ P ^ 2 ≤ 2 * m ∧ m ≤ P ^ 2 ∧ ∃ K : Bool → Fin m → Fin P, ∀ j k, (∀ b, K b j = K b k) → j = k := by
  have a := Nat.sqrt_le' (m - 1); have b := Nat.lt_succ_sqrt' (m - 1)
  set s := Nat.sqrt (m - 1)
  rw [Nat.succ_eq_add_one] at b
  have hm2 : m ≤ (s + 1) ^ 2 := by omega
  refine ⟨s + 1, by omega, ?_, hm2, fun b j => if b then ⟨j.val % (s + 1), Nat.mod_lt _ (by omega)⟩
    else ⟨j.val / (s + 1), Nat.div_lt_of_lt_mul (by have := j.isLt; nlinarith)⟩, fun j k h => ?_⟩
  · have : s ^ 2 + 1 ≤ m := by omega
    zify at this ⊢; nlinarith [sq_nonneg ((s : ℤ) - 1)]
  · have h1 := h true; have h2 := h false
    simp only [ite_true, Bool.false_eq_true, ite_false, Fin.mk.injEq] at h1 h2
    refine Fin.ext ?_
    rw [← Nat.div_add_mod j.val (s + 1), ← Nat.div_add_mod k.val (s + 1), h1, h2]

end SuperGap.Res
