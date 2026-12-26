import SuperGap.ResProb
import SuperGap.AndMain
/-!
# One hidden layer for each step, when a linear map follows the activation

A feature `j` has two keys `K false j` and `K true j` in `Fin P`, which determine it. The state of a slot assignment `g` is, for every slot,
the two one-hot vectors of the keys of the feature in the slot (zero for an empty slot): `2 P Q` numbers in `{0, 1}`.

`Good κ L`: for every key `p` and every set `A` of keys, at most `κ |A|` outputs of the layer `L` have the key `p` and a first input with both
keys in `A`. For such a layer there is one hidden layer of ReLU units and a fixed linear map `rd` that applies `L` exactly.
-/
open Finset
namespace SuperGap.Res
open SuperGap.Depth SuperGap.Edge SuperGap.And2
set_option linter.unusedSectionVars false

variable {m P Q v r κ : ℕ}

/-- Coordinates of the state: slot, which key, value of the key. -/
abbrev V (Q P : ℕ) := Fin Q × Bool × Fin P

/-- The state of a slot assignment. -/
def st (K : Bool → Fin m → Fin P) (g : Fin Q → Option (Fin m)) (x : V Q P) : ℤ :=
  if (g x.1).map (K x.2.1) = some x.2.2 then 1 else 0

/-- The outputs of `L` are spread well over the keys of their first inputs. -/
def Good (K : Bool → Fin m → Fin P) (κ : ℕ) (L : Layer (Fin m) (r + 1)) : Prop :=
  ∀ (p : Bool × Fin P) (A : Finset (Bool × Fin P)),
    (L.dom.filter fun k => K p.1 k = p.2 ∧ ∀ b, (b, K b (L.S k 0)) ∈ A).card ≤ κ * A.card

/-- Hall's theorem: the outputs with a given key are shared out between `κ` tables on keys. -/
lemma exists_T {K : Bool → Fin m → Fin P} {L : Layer (Fin m) (r + 1)} (h : Good K κ L) :
    ∃ T : Bool × Fin P → Bool × Fin P → Fin κ → Option (Fin m),
      (∀ p u c k, T p u c = some k → k ∈ L.dom ∧ K p.1 k = p.2 ∧ K u.1 (L.S k 0) = u.2) ∧
      (∀ p, ∀ k ∈ L.dom, K p.1 k = p.2 → ∃ b c, T p (b, K b (L.S k 0)) c = some k) ∧
      ∀ p u u' c c' k, T p u c = some k → T p u' c' = some k → u = u' ∧ c = c' := by
  classical
  have hall : ∀ p : Bool × Fin P, ∃ f : {k // k ∈ L.dom ∧ K p.1 k = p.2} → (Bool × Fin P) × Fin κ, Function.Injective f ∧
      ∀ k, f k ∈ (univ.image fun b => (b, K b (L.S k.1 0))) ×ˢ (univ : Finset (Fin κ)) := by
    intro p
    refine (all_card_le_biUnion_card_iff_exists_injective _).mp fun s => ?_
    set A : Finset (Bool × Fin P) := s.biUnion fun k => univ.image fun b => (b, K b (L.S k.1 0)) with hA
    have e : (s.biUnion fun k => (univ.image fun b => (b, K b (L.S k.1 0))) ×ˢ (univ : Finset (Fin κ))) = A ×ˢ univ := by
      ext ⟨u, c⟩; simp [hA]
    rw [e, card_product, card_univ, Fintype.card_fin, mul_comm]
    refine le_trans ?_ (h p A)
    rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
    refine card_le_card fun k hk => ?_
    obtain ⟨k', hk', rfl⟩ := mem_map.mp hk
    refine mem_filter.mpr ⟨k'.2.1, k'.2.2, fun b => ?_⟩
    exact mem_biUnion.mpr ⟨k', hk', mem_image_of_mem _ (mem_univ b)⟩
  choose f hf hf' using hall
  refine ⟨fun p u c => if h : ∃ k, f p k = (u, c) then some h.choose.1 else none, ?_, ?_, ?_⟩
  · intro p u c k hk
    dsimp only at hk
    split_ifs at hk with h
    obtain rfl := Option.some.inj hk
    refine ⟨h.choose.2.1, h.choose.2.2, ?_⟩
    have := hf' p h.choose
    rw [h.choose_spec] at this
    obtain ⟨b, -, hb⟩ := mem_image.mp (mem_product.mp this).1
    simp only at hb
    have h1 : b = u.1 := (Prod.ext_iff.mp hb).1
    have h2 := (Prod.ext_iff.mp hb).2
    simp only at h2; rw [← h1]; exact h2
  · intro p k hk hp
    have := hf' p ⟨k, hk, hp⟩
    obtain ⟨b, -, hb⟩ := mem_image.mp (mem_product.mp this).1
    have hx : ∃ k', f p k' = ((b, K b (L.S k 0)), (f p ⟨k, hk, hp⟩).2) := ⟨⟨k, hk, hp⟩, Prod.ext hb.symm rfl⟩
    refine ⟨b, (f p ⟨k, hk, hp⟩).2, ?_⟩
    simp only [dite_eq_left hx, Option.some.injEq]
    exact congrArg Subtype.val (hf p (hx.choose_spec.trans (Prod.ext hb rfl)))
  · intro p u u' c c' k h1 h2
    dsimp only at h1 h2
    split_ifs at h1 with a1
    split_ifs at h2 with a2
    have e : a1.choose = a2.choose := Subtype.ext ((Option.some.inj h1).trans (Option.some.inj h2).symm)
    have := a1.choose_spec
    rw [e, a2.choose_spec] at this
    exact ⟨(Prod.ext_iff.mp this).1.symm, (Prod.ext_iff.mp this).2.symm⟩

lemma tent (y : ℤ) : relu (y + 1) - 2 * relu y + relu (y - 1) = if y = 0 then 1 else 0 := by
  unfold relu; split_ifs <;> omega

/-- The number of a feature. -/
def cd (K : Bool → Fin m → Fin P) (j : Fin m) : ℕ := (K false j).val * P + (K true j).val

lemma cd_lt (K : Bool → Fin m → Fin P) (j : Fin m) : cd K j < P ^ 2 := by
  have h1 := (K false j).isLt; have h2 := (K true j).isLt
  unfold cd; nlinarith

lemma cd_inj {K : Bool → Fin m → Fin P} (hK : ∀ j k, (∀ b, K b j = K b k) → j = k) {j k : Fin m} (h : cd K j = cd K k) : j = k := by
  have h1 := (K true j).isLt; have h2 := (K true k).isLt
  unfold cd at h
  have hP : 0 < P := by omega
  have e : (K true j).val = (K true k).val := by
    have := congrArg (· % P) h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
  refine hK j k fun b => ?_
  cases b
  · refine Fin.ext (Nat.eq_of_mul_eq_mul_right hP ?_); omega
  · exact Fin.ext e

lemma digits_lt {N : ℕ} : ∀ {l : ℕ} (a : Fin l → ℕ), (∀ i, a i < N) → ∑ i, N ^ i.val * a i < N ^ l
  | 0, _, _ => by simp
  | l + 1, a, h => by
    rw [Fin.sum_univ_castSucc]
    have := digits_lt (fun i => a i.castSucc) fun i => h _
    have h' := h (Fin.last l)
    simp only [Fin.val_castSucc, Fin.val_last] at this ⊢
    calc _ < N ^ l + N ^ l * a (Fin.last l) := by omega
      _ = N ^ l * (a (Fin.last l) + 1) := by ring
      _ ≤ N ^ l * N := Nat.mul_le_mul_left _ h'
      _ = _ := by ring

lemma digits_inj {N : ℕ} : ∀ {l : ℕ} (a b : Fin l → ℕ), (∀ i, a i < N) → (∀ i, b i < N) →
    ∑ i, N ^ i.val * a i = ∑ i, N ^ i.val * b i → a = b
  | 0, _, _, _, _, _ => by ext i; exact i.elim0
  | l + 1, a, b, ha, hb, h => by
    have hN : 0 < N := (Nat.zero_le _).trans_lt (ha 0)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    have h1 := digits_lt (fun i => a i.castSucc) fun i => ha _
    have h2 := digits_lt (fun i => b i.castSucc) fun i => hb _
    simp only [Fin.val_castSucc, Fin.val_last] at h h1 h2
    have e : a (Fin.last l) = b (Fin.last l) := by
      have := congrArg (· / N ^ l) h
      simpa [Nat.add_mul_div_left _ _ (pow_pos hN l), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] using this
    rw [e] at h
    have ih := digits_inj (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => ha _) (fun i => hb _) (Nat.add_right_cancel h)
    funext i
    refine Fin.lastCases e (fun i => congrFun ih i) i

/-- A linear function of the state that reads one key of one slot. -/
def un (s : Fin Q) (b : Bool) (f : Fin P → ℤ) (x : V Q P) : ℤ := if x.1 = s ∧ x.2.1 = b then f x.2.2 else 0

lemma sum_un (K : Bool → Fin m → Fin P) (g : Fin Q → Option (Fin m)) (s : Fin Q) (b : Bool) (f : Fin P → ℤ) :
    ∑ x, un s b f x * st K g x = (g s).elim 0 fun j => f (K b j) := by
  classical
  have h0 : ∀ x : V Q P, x ∉ univ.image (fun a => (s, b, a)) → un s b f x * st K g x = 0 := by
    rintro ⟨s', b', a⟩ hx
    unfold un; rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩; simp only at h1 h2; subst h1 h2; exact hx (mem_image_of_mem _ (mem_univ a))
  rw [← sum_subset (subset_univ _) fun x _ hx => h0 x hx, sum_image (by intro a _ a' _ h; simpa using h)]
  cases hg : g s with
  | none => simp [un, st, hg]
  | some j => simp [un, st, hg]

section step
variable (K : Bool → Fin m → Fin P) (sl : Fin Q ≃ (Fin (r + 1) → Fin v)) (rk : Finset (Fin Q) → Fin v → Fin Q)
  (L : Layer (Fin m) (r + 1)) (T : Bool × Fin P → Bool × Fin P → Fin κ → Option (Fin m))

/-- The slot of input `i`, when the taken slots are `o`. -/
def sr (σ : Fin Q) (o : Finset (Fin Q)) (i : Fin (r + 1)) : Fin Q := rk o (sl σ i)

/-- The number of the input list of `k`. -/
def ls (k : Fin m) : ℕ := ∑ i, (P ^ 2) ^ i.val * cd K (L.S k i)

/-- The threshold of a unit. -/
def thr (p : Bool × Fin P) (c : Fin κ) (b : Bool) (a : Fin P) : ℤ :=
  (T p (b, a) c).elim ((P ^ 2) ^ (r + 1) : ℤ) fun k => (ls K L k : ℤ)

/-- Units come in threes: output coordinate, pattern of taken slots, table, key. -/
abbrev U (Q κ : ℕ) := Finset (Fin Q) × Fin κ × Bool

/-- Input weights. -/
def wt (x : V Q P) (z : U Q κ) (y : V Q P) : ℤ :=
  ∑ i : Fin (r + 1), ((P : ℤ) ^ 2) ^ i.val * (un (sr sl rk x.1 z.1 i) false (fun a => a.val * P) y + un (sr sl rk x.1 z.1 i) true (fun a => a.val) y)
    - un (sr sl rk x.1 z.1 0) z.2.2 (thr K L T x.2 z.2.1 z.2.2) y
    - ∑ s, un s false (fun _ => if s ∈ z.1 then -((P : ℤ) ^ 2) ^ (r + 1) else ((P : ℤ) ^ 2) ^ (r + 1)) y

/-- Bias. -/
def bi (x : V Q P) (z : U Q κ) : ℤ :=
  - (((P : ℤ) ^ 2) ^ (r + 1) * z.1.card) - if ∀ i, sr sl rk x.1 z.1 i ∈ z.1 then 0 else ((P : ℤ) ^ 2) ^ (r + 1)

/-- The number read by the units `(x, z, ·)`. -/
def rdg (x : V Q P) (z : U Q κ) (g : Fin Q → Option (Fin m)) : ℤ := bi sl rk x z + ∑ y, wt K sl rk L T x z y * st K g y

variable {K sl rk L T}

lemma rdg_eq (x : V Q P) (z : U Q κ) (g : Fin Q → Option (Fin m)) : rdg K sl rk L T x z g =
    (∑ i : Fin (r + 1), (P ^ 2) ^ i.val * (g (sr sl rk x.1 z.1 i)).elim 0 (cd K) : ℕ)
    - (g (sr sl rk x.1 z.1 0)).elim 0 (fun j => thr K L T x.2 z.2.1 z.2.2 (K z.2.2 j))
    - ((P : ℤ) ^ 2) ^ (r + 1) * ((z.1 \ occ g).card + (occ g \ z.1).card)
    - if ∀ i, sr sl rk x.1 z.1 i ∈ z.1 then 0 else ((P : ℤ) ^ 2) ^ (r + 1) := by
  classical
  set M := ((P : ℤ) ^ 2) ^ (r + 1) with hM
  have h1 : ∑ y, wt K sl rk L T x z y * st K g y = (∑ i : Fin (r + 1), (P ^ 2) ^ i.val * (g (sr sl rk x.1 z.1 i)).elim 0 (cd K) : ℕ)
      - (g (sr sl rk x.1 z.1 0)).elim 0 (fun j => thr K L T x.2 z.2.1 z.2.2 (K z.2.2 j))
      - ∑ s, (g s).elim 0 fun _ => if s ∈ z.1 then -M else M := by
    unfold wt
    simp only [sub_mul, sum_mul, sum_sub_distrib]
    congr 1
    · congr 1
      · rw [sum_comm]; push_cast
        refine sum_congr rfl fun i _ => ?_
        simp only [mul_assoc, add_mul, ← mul_sum, sum_add_distrib, sum_un]
        congr 1
        cases g (sr sl rk x.1 z.1 i) <;> simp [cd]
      · exact sum_un ..
    · rw [sum_comm]; exact sum_congr rfl fun s _ => sum_un ..
  have h2 : (∑ s, (g s).elim 0 fun _ => if s ∈ z.1 then -M else M) = M * ((occ g \ z.1).card - (occ g ∩ z.1).card) := by
    have : ∀ s, ((g s).elim 0 fun _ => if s ∈ z.1 then -M else M) =
        M * ((if s ∈ occ g \ z.1 then 1 else 0) - if s ∈ occ g ∩ z.1 then 1 else 0) := by
      intro s; simp only [mem_sdiff, mem_inter, occ, mem_filter, mem_univ, true_and]
      cases g s <;> by_cases h : s ∈ z.1 <;> simp [h]
    rw [sum_congr rfl fun s _ => this s, ← mul_sum, sum_sub_distrib]; simp only [sum_boole, filter_univ_mem]
  have h3 : ((z.1 \ occ g).card : ℤ) + (occ g ∩ z.1).card = z.1.card := by
    rw [inter_comm]; exact_mod_cast card_sdiff_add_card_inter _ _
  unfold rdg bi
  rw [h1, h2, ← h3]; ring

/-- When a unit fires. -/
lemma rdg_zero (hK : ∀ j k, (∀ b, K b j = K b k) → j = k)
    (hT : ∀ p u c k, T p u c = some k → k ∈ L.dom ∧ K p.1 k = p.2 ∧ K u.1 (L.S k 0) = u.2) (x : V Q P) (z : U Q κ) (g : Fin Q → Option (Fin m)) :
    rdg K sl rk L T x z g = 0 ↔ z.1 = occ g ∧ ∃ k, (∀ i, g (sr sl rk x.1 (occ g) i) = some (L.S k i)) ∧
      T x.2 (z.2.2, K z.2.2 (L.S k 0)) z.2.1 = some k := by
  classical
  rw [rdg_eq]
  set M := ((P : ℤ) ^ 2) ^ (r + 1) with hM
  have hc : ((∑ i : Fin (r + 1), (P ^ 2) ^ i.val * (g (sr sl rk x.1 z.1 i)).elim 0 (cd K) : ℕ) : ℤ) < M ∨ P = 0 := by
    rcases Nat.eq_zero_or_pos P with h | h
    · exact .inr h
    · left
      have : ∑ i : Fin (r + 1), (P ^ 2) ^ i.val * (g (sr sl rk x.1 z.1 i)).elim 0 (cd K) < (P ^ 2) ^ (r + 1) := digits_lt _ fun i => by
        cases g (sr sl rk x.1 z.1 i) with
        | none => simp [h]
        | some j => exact cd_lt K j
      rw [hM]; exact_mod_cast this
  have hP : P ≠ 0 := by rintro rfl; exact x.2.2.elim0
  replace hc := hc.resolve_right hP
  have hM0 : 0 < M := by positivity
  have hs : ((occ g \ occ g).card : ℤ) = 0 := by simp
  have ht : 0 ≤ (g (sr sl rk x.1 z.1 0)).elim 0 (fun j => thr K L T x.2 z.2.1 z.2.2 (K z.2.2 j)) := by
    cases g (sr sl rk x.1 z.1 0) with
    | none => simp
    | some j =>
      simp only [Option.elim_some, thr]
      cases T x.2 (z.2.2, K z.2.2 j) z.2.1 with
      | none => simp only [Option.elim_none]; positivity
      | some k => simp
  constructor
  · intro h
    have e : z.1 = occ g := by
      by_contra hne
      have : 1 ≤ (z.1 \ occ g).card + (occ g \ z.1).card := by
        by_contra h0
        have h1 : (z.1 \ occ g).card = 0 := by omega
        have h2 : (occ g \ z.1).card = 0 := by omega
        exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h1)) (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h2)))
      have h3 : M * 1 ≤ M * (((z.1 \ occ g).card : ℤ) + (occ g \ z.1).card) := mul_le_mul_of_nonneg_left (by exact_mod_cast this) hM0.le
      split_ifs at h <;> linarith
    refine ⟨e, ?_⟩
    rw [e] at h hc ht
    simp only [hs, add_zero, mul_zero, sub_zero] at h
    have hall : ∀ i, sr sl rk x.1 (occ g) i ∈ occ g := by
      by_contra hn; rw [ite_eq_right hn] at h; linarith
    rw [ite_eq_left hall, sub_zero] at h
    have : ∀ i, ∃ j, g (sr sl rk x.1 (occ g) i) = some j := fun i => Option.isSome_iff_exists.mp (mem_filter.mp (hall i)).2
    choose j hj using this
    simp only [hj, Option.elim_some] at h hc
    unfold thr at h
    cases hT' : T x.2 (z.2.2, K z.2.2 (j 0)) z.2.1 with
    | none => rw [hT'] at h; simp only [Option.elim_none] at h; rw [← hM] at h; linarith
    | some k =>
      rw [hT'] at h; simp only [Option.elim_some] at h
      have h' : ∑ i : Fin (r + 1), (P ^ 2) ^ i.val * cd K (j i) = ∑ i, (P ^ 2) ^ i.val * cd K (L.S k i) := by
        have := sub_eq_zero.mp h; unfold ls at this; exact_mod_cast this
      have h2 := digits_inj _ _ (fun i => cd_lt K _) (fun i => cd_lt K _) h'
      have h3 : ∀ i, j i = L.S k i := fun i => cd_inj hK (congrFun h2 i)
      exact ⟨k, fun i => by rw [hj, h3], by rw [← h3]; exact hT'⟩
  · rintro ⟨e, k, h1, h2⟩
    have hall : ∀ i, sr sl rk x.1 (occ g) i ∈ occ g := fun i => mem_filter.mpr ⟨mem_univ _, by rw [h1]; rfl⟩
    rw [e, ite_eq_left hall]
    simp only [h1, Option.elim_some, thr, h2, hs, add_zero, mul_zero, sub_zero]
    exact sub_self _

/-- What the output slots hold. -/
noncomputable def out' (sl : Fin Q ≃ (Fin (r + 1) → Fin v)) (rk : Finset (Fin Q) → Fin v → Fin Q) (L : Layer (Fin m) (r + 1))
    (g : Fin Q → Option (Fin m)) (σ : Fin Q) : Option (Fin m) := by
  classical exact if h : ∃ k ∈ L.dom, ∀ i, g (sr sl rk σ (occ g) i) = some (L.S k i) then some h.choose else none

lemma out'_iff (g : Fin Q → Option (Fin m)) (σ : Fin Q) (k : Fin m) :
    out' sl rk L g σ = some k ↔ k ∈ L.dom ∧ ∀ i, g (sr sl rk σ (occ g) i) = some (L.S k i) := by
  unfold out'
  constructor
  · intro h; split_ifs at h with h'
    obtain rfl := Option.some.inj h; exact h'.choose_spec
  · intro h
    have h' : ∃ k ∈ L.dom, ∀ i, g (sr sl rk σ (occ g) i) = some (L.S k i) := ⟨k, h⟩
    rw [dite_eq_left h', Option.some.injEq]
    refine L.inj _ h'.choose_spec.1 _ h.1 (funext fun i => ?_)
    exact Option.some.inj ((h'.choose_spec.2 i).symm.trans (h.2 i))

lemma out'_spec (hrk : ∀ o : Finset (Fin Q), o.card ≤ v → Function.Injective (rk o) ∧ ∀ P ∈ o, ∃ t, rk o t = P)
    {g : Fin Q → Option (Fin m)} (hg : Distinct g) (hv : (active g).card ≤ v) :
    Distinct (out' sl rk L g) ∧ active (out' sl rk L g) = gate L (active g) := by
  obtain ⟨hr1, hr2⟩ := hrk (occ g) (by rw [card_occ hg]; exact hv)
  constructor
  · intro σ σ' k h1 h2
    refine sl.injective (funext fun i => hr1 (hg _ _ _ ((out'_iff g σ k).mp h1 |>.2 i) ((out'_iff g σ' k).mp h2 |>.2 i)))
  · ext k
    simp only [mem_active, gate, mem_filter, out'_iff]
    constructor
    · rintro ⟨σ, h1, h2⟩; exact ⟨h1, fun i => ⟨_, h2 i⟩⟩
    · rintro ⟨hk, hS⟩
      choose R hR using hS
      choose t ht using fun i => hr2 (R i) (by simp [occ, hR i])
      exact ⟨sl.symm t, hk, fun i => by simp only [sr, Equiv.apply_symm_apply, ht, hR]⟩

/-- **One hidden layer applies a good layer of gates.** -/
theorem hidden_step (hK : ∀ j k, (∀ b, K b j = K b k) → j = k)
    (hT : ∀ p u c k, T p u c = some k → k ∈ L.dom ∧ K p.1 k = p.2 ∧ K u.1 (L.S k 0) = u.2)
    (hT1 : ∀ p, ∀ k ∈ L.dom, K p.1 k = p.2 → ∃ b c, T p (b, K b (L.S k 0)) c = some k)
    (hT2 : ∀ p u u' c c' k, T p u c = some k → T p u' c' = some k → u = u' ∧ c = c') (g : Fin Q → Option (Fin m)) (x : V Q P) :
    ∑ z : U Q κ, (relu (rdg K sl rk L T x z g + 1) - 2 * relu (rdg K sl rk L T x z g) + relu (rdg K sl rk L T x z g - 1)) =
      st K (out' sl rk L g) x := by
  classical
  simp only [tent, rdg_zero hK hT]
  by_cases h : ∃ k, out' sl rk L g x.1 = some k ∧ K x.2.1 k = x.2.2
  · obtain ⟨k, hk, hp⟩ := h
    have hk' := (out'_iff g x.1 k).mp hk
    obtain ⟨b, c, hbc⟩ := hT1 x.2 k hk'.1 hp
    have e : st K (out' sl rk L g) x = 1 := by simp [st, hk, hp]
    rw [e, sum_eq_single (occ g, c, b)]
    · exact ite_eq_left ⟨rfl, k, hk'.2, hbc⟩
    · rintro ⟨o, c', b'⟩ - hne
      refine ite_eq_right ?_
      rintro ⟨e1, k', h1, h2⟩
      simp only at e1 h1 h2
      have ek : k' = k := L.inj _ (hT _ _ _ _ h2).1 _ hk'.1 (funext fun i => Option.some.inj ((h1 i).symm.trans (hk'.2 i)))
      subst ek
      obtain ⟨e2, e3⟩ := hT2 _ _ _ _ _ _ h2 hbc
      have e4 : b' = b := (Prod.ext_iff.mp e2).1
      exact hne (by rw [e1, e3, e4])
    · intro h; exact absurd (mem_univ _) h
  · have e : st K (out' sl rk L g) x = 0 := by
      unfold st; refine ite_eq_right fun h' => h ?_
      obtain ⟨k, h1, h2⟩ := Option.map_eq_some_iff.mp h'
      exact ⟨k, h1, h2⟩
    rw [e]
    refine sum_eq_zero fun z _ => ite_eq_right ?_
    rintro ⟨-, k, h1, h2⟩
    obtain ⟨a, b, -⟩ := hT _ _ _ _ h2
    exact h ⟨k, (out'_iff g x.1 k).mpr ⟨a, h1⟩, b⟩
end step
end SuperGap.Res
