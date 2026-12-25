import SuperGap.DepthUpper
import SuperGap.DepthLimit
/-!
# Theorem H: two layers per step are enough, one is not
-/
open Finset
namespace SuperGap.Depth
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Size parameters: state alphabet `D`, second address digit `q`, number of bits `l`. -/
lemma sizes {m : ℕ} (hm : 2 ≤ m) (K : ℕ) : ∃ D q l n : ℕ, q ≤ D ∧ D ≤ 2 ^ l ∧ l + 1 ≤ n ∧ m ≤ D * q ∧ 0 < q ∧
    (∀ d : ℕ, (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) → d ≤ D) ∧ K * D ≤ n ∧ K * ((l + 1) * q) ≤ n ∧
    (n : ℝ) ≤ (28 * K + 24 : ℕ) * √(m * Real.logb 2 m) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set L := Real.logb 2 m
  have hL1 : 1 ≤ L := by rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hmR
  have hLm : L ≤ m := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  set Y := (m : ℝ) * L
  have hY2 : 2 ≤ Y := by nlinarith
  set r := √Y
  have hr2 : r ^ 2 = Y := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1.4 ≤ r := by
    refine abs_le_of_sq_le_sq' ?_ hr0 |>.2; rw [hr2]; norm_num; linarith
  have hLr : L ≤ r := by refine abs_le_of_sq_le_sq' ?_ hr0 |>.2; rw [hr2]; nlinarith
  have hrm : r ≤ m := by refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2; rw [hr2]; nlinarith
  set D := ⌈√(8 * Y)⌉₊
  have hD1 : √(8 * Y) ≤ D := Nat.le_ceil _
  have hs : √(8 * Y) ^ 2 = 8 * Y := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(8 * Y) := Real.sqrt_nonneg _
  have hD2 : (D : ℝ) ≤ 4 * r := by
    have h1 : (D : ℝ) ≤ √(8 * Y) + 1 := (Nat.ceil_lt_add_one hs0).le
    have h2 : √(8 * Y) ≤ 3.2 * r := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2; rw [hs, mul_pow, hr2]; norm_num; linarith
    linarith
  have hD8 : 8 * Y ≤ (D : ℝ) ^ 2 := by rw [← hs]; gcongr
  have hD4 : (4 : ℝ) ≤ D := by
    refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg _) |>.2; linarith
  have hDpos : 0 < D := by exact_mod_cast (by linarith : (0 : ℝ) < D)
  have hD0 : (0 : ℝ) < D := by linarith
  set q := m / D + 1
  have hq1 : (q : ℝ) ≤ m / D + 1 := by simp only [q]; push_cast; gcongr; exact Nat.cast_div_le
  have hmD : L * (m / D) ≤ D / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ hD0 (by norm_num)]; nlinarith
  have hmD' : (m : ℝ) / D ≤ D / 8 := by
    refine le_trans ?_ hmD
    have : 0 ≤ (m : ℝ) / D := by positivity
    nlinarith
  set l := Nat.clog 2 D
  have hl : (l : ℝ) + 1 ≤ 5 * L := by
    have h1 : (2 : ℝ) ^ (l - 1) < 4 * m := by
      have h1D : 1 < D := by exact_mod_cast (by linarith : (1 : ℝ) < D)
      have : 2 ^ (l - 1) < D := Nat.pow_pred_clog_lt_self 2 h1D
      calc (2 : ℝ) ^ (l - 1) < D := by exact_mod_cast this
        _ ≤ 4 * r := hD2
        _ ≤ _ := by linarith
    have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), Real.logb_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    have h3 : (l : ℝ) ≤ ((l - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : l ≤ l - 1 + 1)
    push_cast at h2
    change ((l - 1 : ℕ) : ℝ) * 1 < 2 * 1 + L at h2
    linarith
  have hlq : ((l : ℝ) + 1) * q ≤ 6 * D := by
    have h1 : 0 ≤ (m : ℝ) / D := by positivity
    calc ((l : ℝ) + 1) * q ≤ 5 * L * (m / D + 1) := by gcongr
      _ = 5 * (L * (m / D)) + 5 * L := by ring
      _ ≤ 5 * (D / 8) + 5 * L := by gcongr
      _ ≤ 6 * D := by
          have : r ≤ D := by
            refine abs_le_of_sq_le_sq' ?_ hD0.le |>.2; rw [hr2]; linarith
          linarith
  refine ⟨D, q, l, K * (D + (l + 1) * q) + (l + 1), ?_, Nat.le_pow_clog (by norm_num) _, Nat.le_add_left _ _, ?_, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
  · have : (q : ℝ) ≤ D := by linarith
    exact_mod_cast this
  · exact (Nat.lt_mul_div_succ m hDpos).le
  · intro d hd
    have : (d : ℝ) ≤ √(8 * Y) := Real.le_sqrt_of_sq_le hd
    exact_mod_cast this.trans hD1
  · nlinarith [Nat.zero_le (K * ((l + 1) * q))]
  · nlinarith [Nat.zero_le (K * D)]
  · push_cast
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc (K : ℝ) * (D + (l + 1) * q) + (l + 1) ≤ K * (D + 6 * D) + 5 * L := by gcongr
      _ = 7 * K * D + 5 * L := by ring
      _ ≤ 7 * K * (4 * r) + 5 * r := by gcongr
      _ ≤ _ := by nlinarith

/-- The digits: address of `j`, then the positions of the compact format. -/
def digs {m s d D q : ℕ} (hq : 0 < q) (hqD : q ≤ D) (hm : m ≤ D * q) (hd : d ≤ D) (E : Fin m → Fin s → Fin d)
    (j : Fin m) : Fin (s + 2) → Fin D :=
  Fin.cons ⟨j.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact j.isLt.trans_le hm)⟩
    (Fin.cons ⟨j.val % q, (Nat.mod_lt _ hq).trans_le hqD⟩ fun t => Fin.castLE hd (E j t))

section
variable {m s d D q : ℕ} (hq : 0 < q) (hqD : q ≤ D) (hm : m ≤ D * q) (hd : d ≤ D) (E : Fin m → Fin s → Fin d)

lemma digs_inj (j k : Fin m) (h0 : digs hq hqD hm hd E j 0 = digs hq hqD hm hd E k 0)
    (h1 : digs hq hqD hm hd E j 1 = digs hq hqD hm hd E k 1) : j = k := by
  have a0 : j.val / q = k.val / q := congrArg Fin.val h0
  have a1 : j.val % q = k.val % q := congrArg Fin.val h1
  apply Fin.ext
  rw [← Nat.div_add_mod j.val q, ← Nat.div_add_mod k.val q, a0, a1]

lemma digs_one (j : Fin m) : (digs hq hqD hm hd E j 1).val < q := Nat.mod_lt _ hq

lemma digs_pos (j : Fin m) (t : Fin s) : digs hq hqD hm hd E j t.succ.succ = Fin.castLE hd (E j t) := by
  simp [digs]
end

/-- No feature sits in two slots. -/
def Distinct {v m : ℕ} (g : Fin v → Option (Fin m)) : Prop := ∀ r r' j, g r = some j → g r' = some j → r = r'

lemma Distinct.map {v m : ℕ} {g : Fin v → Option (Fin m)} (h : Distinct g) {F : Fin m → Fin m}
    (hF : Function.Injective F) : Distinct fun r => (g r).map F := by
  intro r r' j h1 h2
  obtain ⟨a, ha, ha'⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.mp h2
  exact h r r' a ha (by rw [hb, hF (hb'.trans ha'.symm)])

lemma st_injective {v s D m : ℕ} {dig : Fin m → Fin (s + 2) → Fin D}
    (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k) {g g' : Fin v → Option (Fin m)}
    (h : ∀ x, st dig x g = st dig x g') : g = g' := by
  funext r
  have key : ∀ (a b : Option (Fin m)), (∀ (t : Fin (s + 2)) (k : Fin D),
      (match a with | none => (0 : ℤ) | some j => if dig j t = k then 1 else 0)
      = (match b with | none => (0 : ℤ) | some j => if dig j t = k then 1 else 0)) → a = b := by
    intro a b hab
    cases a with
    | none => cases b with
      | none => rfl
      | some j => have := hab 0 (dig j 0); simp at this
    | some i => cases b with
      | none => have := hab 0 (dig i 0); simp at this
      | some j =>
        have h0 := hab 0 (dig i 0); have h1 := hab 1 (dig i 1)
        simp only [if_true] at h0 h1
        have e0 : dig j 0 = dig i 0 := by by_contra hc; rw [if_neg hc] at h0; norm_num at h0
        have e1 : dig j 1 = dig i 1 := by by_contra hc; rw [if_neg hc] at h1; norm_num at h1
        rw [hinj j i e0 e1]
  exact key (g r) (g' r) fun t k => by have := h (r, t, k); simp only [st] at this; exact this

/-- The display neurons add up to the compact format of Theorem E. -/
lemma display {v s d D q m : ℕ} (hq : 0 < q) (hqD : q ≤ D) (hm : m ≤ D * q) (hd : d ≤ D) (E : Fin m → Fin s ↪ Fin d)
    (w : ℕ) (g : Fin v → Option (Fin m)) (hg : Distinct g) (i : Fin d) :
    (w : ℤ) * ∑ r, ∑ t : Fin s, st (digs hq hqD hm hd fun j => E j) (r, t.succ.succ, Fin.castLE hd i) g
      = rep E w (univ.filter fun j => ∃ r, g r = some j) i := by
  classical
  unfold rep; congr 1
  have h1 : ∀ r, ∑ t : Fin s, st (digs hq hqD hm hd fun j => E j) (r, t.succ.succ, Fin.castLE hd i) g
      = ∑ j, if g r = some j then (if i ∈ univ.map (E j) then (1 : ℤ) else 0) else 0 := by
    intro r
    simp only [st]
    cases hgr : g r with
    | none => simp
    | some a =>
      simp only [digs_pos, Option.some.injEq, sum_ite_eq, mem_univ, if_true, Fin.castLE_inj]
      by_cases h : i ∈ univ.map (E a)
      · obtain ⟨t, -, ht⟩ := Finset.mem_map.mp h
        rw [if_pos h, sum_eq_single t]
        · exact if_pos ht
        · intro t' _ ht'; exact if_neg fun h' => ht' ((E a).injective (h'.trans ht.symm))
        · simp
      · rw [if_neg h]
        exact sum_eq_zero fun t _ => if_neg fun h' => h (Finset.mem_map.mpr ⟨t, mem_univ _, h'⟩)
  simp only [h1]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : ∃ r, g r = some j
  · rw [if_pos hj]
    obtain ⟨r, hr⟩ := hj
    rw [sum_eq_single r]
    · rw [if_pos hr]
    · intro r' _ hr'; exact if_neg fun h' => hr' (hg _ _ _ h' hr)
    · simp
  · rw [if_neg hj]; exact sum_eq_zero fun r _ => if_neg fun h => hj ⟨r, h⟩

/-- Stacking with two layers per step, for the code `c`.
`S g` is the state when slot `r` holds the feature `g r`; it determines `g`. A fixed linear map of the state (each of
the `d` outputs adds `v s` neurons with weight `w`) is read correctly under the threshold rule. Every list of maps of
the features, permutations or not, is applied by one network with two layers per map. -/
def Stacks2 {m d : ℕ} (v s n : ℕ) (c : Fin m → Fin d → Bool) : Prop :=
  ∃ (w : ℕ) (S : (Fin v → Option (Fin m)) → Fin n → ℤ) (rd : Fin v → Fin s → Fin d → Fin n),
    Function.Injective S ∧
    (∀ g, Distinct g → ∀ j, thr (fun i => w * ∑ r, ∑ t, S g (rd r t i)) (c j) ↔ ∃ r, g r = some j) ∧
    ∀ fs : List (Fin m → Fin m), ∃ N : Net (2 * fs.length) n, N.Small ∧ N.size ≤ 2 * fs.length * (12 * n ^ 2) ∧
      ∀ g, N.eval (S g) = S fun r => (g r).map fun j => fs.foldl (fun x f => f x) j

/-- The construction, for one set of positions `E`. -/
lemma build {m : ℕ} (hm : 2 ≤ m) (v s : ℕ) : ∃ n : ℕ,
    (n : ℝ) ≤ (28 * (v * (s + 2)) + 24 : ℕ) * √(m * Real.logb 2 m) ∧
    ∀ d : ℕ, (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) → ∀ E : Fin m → Fin s ↪ Fin d,
      ∃ (S : (Fin v → Option (Fin m)) → Fin n → ℤ) (rd : Fin v → Fin s → Fin d → Fin n), Function.Injective S ∧
        (∀ w g, Distinct g → ∀ i, (w : ℕ) * ∑ r, ∑ t, S g (rd r t i) = rep E w (univ.filter fun j => ∃ r, g r = some j) i) ∧
        ∀ fs : List (Fin m → Fin m), ∃ N : Net (2 * fs.length) n, N.Small ∧ N.size ≤ 2 * fs.length * (12 * n ^ 2) ∧
          ∀ g, N.eval (S g) = S fun r => (g r).map fun j => fs.foldl (fun x f => f x) j := by
  obtain ⟨D, q, l, n, hqD, hD, hln, hmD, hq, hdD, h1, h2, hn⟩ := sizes hm (v * (s + 2))
  refine ⟨n, hn, fun d hd E => ?_⟩
  have hd' := hdD d hd
  obtain ⟨e⟩ := emb (V := St v s D) (n := n) (by simp; nlinarith)
  obtain ⟨e'⟩ := emb (V := Md v s l q) (n := n) (by simp; nlinarith)
  let dig := digs hq hqD hmD hd' fun j => E j
  refine ⟨fun g => pad e fun x => st dig x g, fun r t i => e (r, t.succ.succ, Fin.castLE hd' i), ?_, ?_, ?_⟩
  · intro g g' h
    refine st_injective (dig := dig) (digs_inj hq hqD hmD hd' _) fun x => ?_
    have := congrFun h (e x)
    simpa only [pad_apply] using this
  · intro w g hg i
    simp only [pad_apply]
    exact display hq hqD hmD hd' E w g hg i
  · intro fs
    obtain ⟨N, hN, he⟩ := two_steps (digs_inj hq hqD hmD hd' _) (digs_one hq hqD hmD hd' _) hqD hD hln e e' fs
    exact ⟨N, hN, hN.size_le (by omega), he⟩

/-- **Theorem H, positive part.** The setting of Theorem E, with two layers per step instead of 24. -/
theorem stacking_two_layers (v : ℕ) (hv : 1 ≤ v) (a : ℝ) (ha : 1 < a) : ∃ C s : ℕ, ∀ η > 0, ∃ m₀ : ℕ,
    ∀ m ≥ m₀, ∃ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) ∧
      ∀ d : ℕ, m ≤ d ^ 2 → (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) →
        ∀ p : ℝ, 0 ≤ p → p ≤ 1 → a * Real.log m ≤ p * d → p * d ≤ Real.log m ^ 2 →
          1 - η ≤ Pr p (fun c : Fin m → Fin d → Bool => Stacks2 v s n c) := by
  obtain ⟨C, s, h⟩ := stacking v hv a ha
  refine ⟨28 * (v * (s + 2)) + 24, s, fun η hη => ?_⟩
  obtain ⟨m₀, h⟩ := h η hη
  refine ⟨max 2 m₀, fun m hm => ?_⟩
  obtain ⟨n₁, -, h⟩ := h m ((le_max_right _ _).trans hm)
  obtain ⟨n, hn, hb⟩ := build ((le_max_left _ _).trans hm) v s
  refine ⟨n, hn, fun d hd1 hd2 p hp0 hp1 hpa hpb => ?_⟩
  obtain ⟨hdn, h⟩ := h d hd1 hd2
  refine (h (Fin.castLEEmb hdn) p hp0 hp1 hpa hpb).trans (Pr_mono hp0 hp1 fun c hc => ?_)
  obtain ⟨w, E, -, hread, -, -⟩ := hc
  obtain ⟨S, rd, hS, hrd, hnet⟩ := hb d hd2 E
  refine ⟨w, S, rd, hS, fun g hg j => ?_, hnet⟩
  have hcard : (univ.filter fun j => ∃ r, g r = some j).card ≤ v := by
    classical
    have : (univ.filter fun j => ∃ r, g r = some j).card ≤ (univ : Finset (Fin v)).card := by
      refine card_le_card_of_injOn (fun j => if h : ∃ r, g r = some j then h.choose else ⟨0, hv⟩) (fun _ _ => mem_univ _) ?_
      intro j hj k hk he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
      simp only [dif_pos hj, dif_pos hk] at he
      have h1 := hj.choose_spec; have h2 := hk.choose_spec
      rw [he, h2] at h1; exact (Option.some.inj h1).symm
    simpa using this
  have e : (fun i => (w : ℤ) * ∑ r, ∑ t, S g (rd r t i)) = rep E w (univ.filter fun j => ∃ r, g r = some j) :=
    funext fun i => hrd w g hg i
  rw [e, hread _ hcard j]; simp

/-- **Two layers suffice**, stated like `one_layer_fails`: a format of `m` features on `O(√(m log m))` neurons on
which every permutation is a network of depth 2 with weights at most 4. -/
theorem two_layers_suffice : ∃ C : ℕ, ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) ∧
    ∃ φ : Fin m → Fin n → ℤ, Function.Injective φ ∧
      ∀ π : Equiv.Perm (Fin m), ∃ N : Net 2 n, N.Small ∧ N.size ≤ 24 * n ^ 2 ∧ ∀ j, N.eval (φ j) = φ (π j) := by
  refine ⟨28 * (1 * (0 + 2)) + 24, fun m hm => ?_⟩
  obtain ⟨n, hn, h⟩ := build hm 1 0
  have hL : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
  obtain ⟨S, -, hS, -, hnet⟩ := h 0 (by simp; positivity) (fun _ => ⟨fun t => t.elim0, fun t => t.elim0⟩)
  refine ⟨n, hn, fun j => S fun _ => some j, fun j k hjk => ?_, fun π => ?_⟩
  · exact Option.some.inj (congrFun (hS hjk) 0)
  · obtain ⟨N, h1, h2, h3⟩ := hnet [π]
    exact ⟨N, h1, h2.trans (by simp; ring_nf; rfl), fun j => by simpa using h3 fun _ => some j⟩

/-- **Theorem H.** At width `Θ(√(m log m))` with `O(1)` bits per parameter, the least depth of a step is exactly 2. -/
theorem least_depth_is_two :
    (∃ C : ℕ, ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) ∧
      ∃ φ : Fin m → Fin n → ℤ, Function.Injective φ ∧
        ∀ π : Equiv.Perm (Fin m), ∃ N : Net 2 n, N.Small ∧ N.size ≤ 24 * n ^ 2 ∧ ∀ j, N.eval (φ j) = φ (π j)) ∧
    ∀ C B : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) →
      ∀ φ : Fin m → Fin n → ℤ, Function.Injective φ →
        ∃ π : Equiv.Perm (Fin m), ∀ N : Net 1 n, N.size ≤ B * n ^ 2 → ∃ j, N.eval (φ j) ≠ φ (π j) :=
  ⟨two_layers_suffice, one_layer_fails⟩
end SuperGap.Depth
