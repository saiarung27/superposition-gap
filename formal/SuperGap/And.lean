import SuperGap.Designed
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable {κ : Type} [Fintype κ] [DecidableEq κ] {L m' n D : ℕ}

/-- Keys of ordered pairs. -/
def key (dig : κ → Fin L → Bool) (a b : κ) : Fin (L + L) → Bool := Fin.append (dig a) (dig b)

lemma key_inj {dig : κ → Fin L → Bool} (hd : Function.Injective dig) {a b a' b' : κ} (h : key dig a b = key dig a' b') :
    a = a' ∧ b = b' := by
  constructor <;> apply hd <;> funext i
  · have := congrFun h (Fin.castAdd L i); simpa [key] using this
  · have := congrFun h (Fin.natAdd L i); rwa [key, key, Fin.append_right, Fin.append_right] at this

/-- Which pair, if any, is active. -/
noncomputable def hit (e : Fin m' → Finset κ) (S : Finset κ) : Option (Fin m') :=
  open Classical in if h : ∃ t, e t = S then some h.choose else none

lemma hit_eq {e : Fin m' → Finset κ} (he : Function.Injective e) (S : Finset κ) (t : Fin m') :
    hit e S = some t ↔ e t = S := by
  unfold hit; split_ifs with h
  · rw [Option.some.injEq]; constructor
    · intro h'; rw [← h']; exact h.choose_spec
    · intro h'; exact he (h.choose_spec.trans h'.symm)
  · simp only [reduceCtorEq, false_iff]; exact fun h' => h ⟨t, h'⟩

/-- The target of 2-AND: the code of `t` if `S = e t`, and zero if there is no such `t`. -/
lemma hit_sum {e : Fin m' → Finset κ} (he : Function.Injective e) (S : Finset κ) (f : Fin m' → ℤ) :
    ∑ t, (if e t = S then f t else 0) = oel (hit e S) 0 f := by
  cases h : hit e S with
  | none =>
    refine sum_eq_zero fun t _ => if_neg fun ht => ?_
    rw [(hit_eq he S t).mpr ht] at h; exact absurd h (by simp)
  | some t =>
    have ht := (hit_eq he S t).mp h
    rw [sum_eq_single t]
    · simp [ht, oel]
    · intro t' _ hne; exact if_neg fun h' => hne (he (h'.trans ht.symm))
    · simp

/-- From the two registers to the index of the active pair and its value: the dictionary stage. -/
theorem andStage {V₀ V ω : Type} [Fintype V] [Fintype ω] {e₀ : V₀ ↪ Fin n} {y₀ : V₀ → Setup.Inp κ → ℤ}
    {h l N c : ℕ} (hN : N = 2 ^ h) (hl2 : 2 ≤ l) (hl : l ≤ N) (hll : l ^ 2 ≤ 4 * N) (h1 : 2 ^ l * l ≤ 4 * N ^ 2)
    (hL : L ≤ l) (hm : 2 * m' ≤ 2 ^ l) (hω : Fintype.card ω ≤ c * l) (hn : 50 * (c + 3) * N ≤ n)
    (dig : κ → Fin L → Bool) (hd : Function.Injective dig) (e : Fin m' → Finset κ) (he : Function.Injective e)
    (he2 : ∀ t, (e t).card = 2) (Val : Fin m' → ω → Bool) (p : Setup.Inp κ → Bool → Option κ) (hp : ∀ S, IsSep S.1 (p S))
    {y : V → Setup.Inp κ → ℤ} (hy : Rz e₀ y₀ D y) (px : Bool → Fin L → V) (hpx : ∀ o i o' i', px o i = px o' i' → o = o' ∧ i = i')
    (pv : V) (hx : ∀ o i S, y (px o i) S = bi (oel (p S o) false fun a => dig a i))
    (hv : ∀ S, y pv S = bi (p S false).isSome) :
    Rz e₀ y₀ (D + 14) (Sum.elim (fun w S => bi (oel (hit e S.1) false fun t => Val t w))
      fun (_ : Unit) S => bi (hit e S.1).isSome) := by
  classical
  choose ea eb hab heab using fun t => card_eq_two.mp (he2 t)
  let K : Finset (Fin (L + L) → Bool) := univ.image fun z : Fin m' × Bool =>
    if z.2 then key dig (ea z.1) (eb z.1) else key dig (eb z.1) (ea z.1)
  have hK : K.card ≤ 2 ^ l := by
    refine (card_image_le).trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  let val : (Fin (L + L) → Bool) → ω → Bool := fun k w =>
    if h : ∃ t, k = key dig (ea t) (eb t) ∨ k = key dig (eb t) (ea t) then Val h.choose w else false
  have back : ∀ a b t, (key dig a b = key dig (ea t) (eb t) ∨ key dig a b = key dig (eb t) (ea t)) → e t = {a, b} := by
    rintro a b t (h | h)
    · obtain ⟨rfl, rfl⟩ := key_inj hd h; exact heab t
    · obtain ⟨rfl, rfl⟩ := key_inj hd h; rw [heab t, pair_comm]
  have forth : ∀ a b t, e t = {a, b} → a ≠ b →
      (key dig a b = key dig (ea t) (eb t) ∨ key dig a b = key dig (eb t) (ea t)) := by
    intro a b t h hne
    rw [heab t] at h
    have ha : a ∈ ({ea t, eb t} : Finset κ) := by rw [h]; simp
    have hb : b ∈ ({ea t, eb t} : Finset κ) := by rw [h]; simp
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne
  have hKm : ∀ k, k ∈ K ↔ ∃ t, k = key dig (ea t) (eb t) ∨ k = key dig (eb t) (ea t) := by
    intro k; simp only [K, mem_image, mem_univ, true_and, Prod.exists, Bool.exists_bool, Bool.false_eq_true, if_false, if_true]
    constructor
    · rintro ⟨t, h | h⟩; exacts [⟨t, Or.inr h.symm⟩, ⟨t, Or.inl h.symm⟩]
    · rintro ⟨t, h | h⟩; exacts [⟨t, Or.inr h.symm⟩, ⟨t, Or.inl h.symm⟩]
  let x : Setup.Inp κ → Fin (L + L) → Bool := fun S =>
    Fin.append (fun i => oel (p S true) false fun a => dig a i) fun i => oel (p S false) false fun a => dig a i
  let pp : Fin (L + L) → V := Fin.append (px true) (px false)
  have hpp : Function.Injective pp := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h <;>
      simp only [pp, Fin.append_left, Fin.append_right] at h <;> have := hpx _ _ _ _ h <;> simp_all
  have r := dictStage_width hN hl2 hl hll h1 (r := L + L) (by omega) hω hn hy K hK val pp hpp pv x
    (fun S => (p S false).isSome) (fun i S => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp only [pp, x, Fin.append_left, Fin.append_right, hx]) hv
  have sem : ∀ S : Setup.Inp κ, ((p S false).isSome && decide (x S ∈ K)) = (hit e S.1).isSome ∧
      ∀ w, ((p S false).isSome && (decide (x S ∈ K) && val (x S) w)) = oel (hit e S.1) false fun t => Val t w := by
    intro S
    cases hb : p S false with
    | none =>
      have hn : hit e S.1 = none := by
        rw [Option.eq_none_iff_forall_ne_some]; intro t ht
        have h2 : S.1.card = 2 := by rw [← (hit_eq he _ _).mp ht]; exact he2 t
        have := (hp S).two.mpr h2; rw [hb] at this; simp at this
      rw [hn]; simp [oel]
    | some b =>
      obtain ⟨a, ha, hne, hS⟩ := (hp S).pair b hb
      have hxS : x S = key dig a b := by simp only [x, ha, hb, oel, key]
      rw [hxS, hS]
      by_cases ht : ∃ t, e t = {a, b}
      · obtain ⟨t, ht⟩ := ht
        have hm : key dig a b ∈ K := (hKm _).mpr ⟨t, forth a b t ht hne⟩
        have hex : ∃ t, key dig a b = key dig (ea t) (eb t) ∨ key dig a b = key dig (eb t) (ea t) := ⟨t, forth a b t ht hne⟩
        have hc : hex.choose = t := he ((back a b _ hex.choose_spec).trans ht.symm)
        rw [(hit_eq he _ t).mpr ht]
        simp only [val, dif_pos hex, hc, hm, oel]; simp
      · have hm : key dig a b ∉ K := fun hm => by
          obtain ⟨t, h⟩ := (hKm _).mp hm; exact ht ⟨t, back a b t h⟩
        have hn : hit e {a, b} = none := by
          rw [Option.eq_none_iff_forall_ne_some]; intro t h; exact ht ⟨t, (hit_eq he _ _).mp h⟩
        rw [hn]; simp [hm, oel]
  convert r using 1
  funext z S
  rcases z with w | _
  · simp only [Sum.elim_inl]; rw [(sem S).2 w]
  · simp only [Sum.elim_inr]; rw [(sem S).1]

/-- **Theorem 1, 2-AND**, for given width parameters. -/
theorem designed_and_core {L' : ℕ} {h l N : ℕ} (hN : N = 2 ^ h) (hl2 : 2 ≤ l) (hl : l ≤ N) (hll : l ^ 2 ≤ 4 * N)
    (h1 : 2 ^ l * l ≤ 4 * N ^ 2) (hL : L ≤ l) (hL' : L' ≤ l) (hm : 2 * m' ≤ 2 ^ l) (hn : n = 200 * N)
    (dig : κ → Fin L → Bool) (hd : Function.Injective dig) (dig' : Fin m' → Fin L' → Bool)
    (e : Fin m' → Finset κ) (he : Function.Injective e) (he2 : ∀ t, (e t).card = 2)
    (e₀ : CI L ↪ Fin n) (e' : CI L' ↪ Fin n) :
    Realized e₀ (fun z (S : Setup.Inp κ) => cS dig S.1 z) 20 e'
      (fun z (S : Setup.Inp κ) => ∑ t, if e t = S.1 then cw (dig' t) true z else 0) := by
  have hLL : L * L ≤ l ^ 2 := by rw [sq]; exact Nat.mul_le_mul hL hL
  obtain ⟨p, hp, r5⟩ := sepStage dig hd (n := n) (by omega) (by omega) e₀
  have r19 := andStage (c := 1) hN hl2 hl hll h1 hL hm (ω := Fin L') (by simpa using hL') (by omega) dig hd e he he2 dig' p hp
    r5 (fun o i => .inl (o, i)) (fun _ _ _ _ h => by simpa using h) (.inr false) (fun _ _ _ => rfl) (fun _ => rfl)
  refine r19.finish _ e' fun z => ?_
  have tgt : ∀ S : Setup.Inp κ, ∀ z, (∑ t, if e t = S.1 then cw (dig' t) true z else 0)
      = cw (fun l => oel (hit e S.1) false fun t => dig' t l) (hit e S.1).isSome z := by
    intro S z; rw [hit_sum he]
    cases hit e S.1 with
    | none => rcases z with l | ⟨k, l⟩ | _ <;> simp [oel, cw, prd]
    | some t => rfl
  rcases z with i | ⟨k, i⟩ | _
  · refine ⟨fun u => u (.inl i), 0, (Fm.proj _).mono (by norm_num), by simp, fun S => ?_⟩
    rw [add_zero]; exact (tgt S _).trans (relu_bi _).symm
  · refine ⟨fun u => u (.inl i) - u (.inl k), 0, ((Fm.proj _).sub (Fm.proj _)).mono (by norm_num), by simp, fun S => ?_⟩
    rw [add_zero]; exact (tgt S _).trans (write_products (fun l => oel (hit e S.1) false fun t => dig' t l) k i).symm
  · refine ⟨fun u => u (.inr ()), 0, (Fm.proj _).mono (by norm_num), by simp, fun S => ?_⟩
    rw [add_zero]; exact (tgt S _).trans (relu_bi _).symm

/-! ### Random block codes -/

namespace Setup
variable {β δ ζ : Type} [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ] [Fintype ζ] [DecidableEq ζ] {q G : ℕ}

lemma cards2 (A Z : Type) [Fintype A] [Fintype Z] {a z : ℕ} (ha : Fintype.card A = a) (hz : Fintype.card Z = z) :
    Fintype.card (A ⊕ (A ⊕ (A × Z))) = a + (a + a * z) ∧ Fintype.card ((Bool × A × Z) ⊕ Unit) = 2 * (a * z) + 1 ∧
    Fintype.card ((Bool × Z) ⊕ Unit) = 2 * z + 1 := by
  subst ha hz; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit, and_self]

lemma rd_bit {τ : ℕ} (C : Setup κ β δ ζ q G τ) (S : Finset κ) (hS : S.card ≤ 2) (γ e) : C.rd S γ e = 0 ∨ C.rd S γ e = 1 := by
  obtain ⟨F, E, O, hF, hE, hO, -⟩ := step_one C.P S hS
  have hsl : ∀ a b, sel a (inp C.P S b) = oh (if a then F b else O b) := by
    intro a b; cases a <;> simp [sel, hF, hO]
  rw [rd, hsl, hsl, read_spec _ (fun p g => C.T_bit _ _ p g)]
  split
  · exact C.T_bit _ _ _ _
  · left; rfl

/-- The nine decoding layers fit into width `110 w q`. -/
theorem decode_rz {w l : ℕ} (C : Setup κ β δ ζ q G 3) (cB : Fintype.card β = w) (cD : Fintype.card δ = l)
    (hw6 : 6 ≤ w) (hlq : l < q) (hGq : G ≤ q) (hGl : G * l ≤ 4 * q) (hz : Fintype.card ζ ≤ w * l)
    (hn : 110 * (w * q) ≤ n) (e₀ : β × Fin q ↪ Fin n) : Rz e₀ C.y0 9 C.y9 := by
  obtain ⟨z, cz⟩ : ∃ z, Fintype.card ζ = z := ⟨_, rfl⟩
  rw [cz] at hz
  have a1 : w * l ≤ w * q := Nat.mul_le_mul_left _ hlq.le
  have a2 : q ≤ w * q := Nat.le_mul_of_pos_left _ (by omega)
  have a3 : w ≤ w * q := Nat.le_mul_of_pos_right _ (by omega)
  have a4 : w * (G * l) ≤ 4 * (w * q) := by
    calc _ ≤ w * (4 * q) := Nat.mul_le_mul_left _ hGl
      _ = _ := by ring
  have cI : Fintype.card (Ix 3) = 12 := by simp
  have cE : Fintype.card (Ent β δ ζ) = w * l + z + 1 := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, cB, cD, cz]
  have cZ : Fintype.card (Option ζ) = z + 1 := by rw [Fintype.card_option, cz]
  obtain ⟨c1, c3, c4, c5, c6, c7, c8, -, -⟩ := cards (Ix 3) β δ (Ent β δ ζ) (Option ζ) (Fin q) (Fin G)
    cI cB cD cE cZ (Fintype.card_fin q) (Fintype.card_fin G)
  have c9 : Fintype.card (Ix 3 ⊕ (Ix 3 × ζ)) = 12 + 12 * z := by
    have h1 : Fintype.card (Ix 3 × ζ) = Fintype.card (Ix 3) * Fintype.card ζ := Fintype.card_prod _ _
    have h2 : Fintype.card (Ix 3 ⊕ (Ix 3 × ζ)) = Fintype.card (Ix 3) + Fintype.card (Ix 3 × ζ) := Fintype.card_sum
    rw [h2, h1, cI, cz]
  have x4 : 12 * ((w * l + z + 1) * G) ≤ 24 * (w * (G * l)) + 12 * G := by
    calc _ ≤ 12 * ((w * l + w * l + 1) * G) := by gcongr
      _ = _ := by ring
  have x6 : 2 * (12 * (w * (l * 2))) = 48 * (w * l) := by ring
  rw [x6] at c6
  generalize w * q = u at *
  generalize w * l = v at *
  generalize w * (G * l) = t at *
  obtain ⟨e1⟩ := emb (n := n) (c1.trans_le (by omega))
  obtain ⟨e3⟩ := emb (n := n) (c3.trans_le (by omega))
  obtain ⟨e4⟩ := emb (n := n) (c4.trans_le (by omega))
  obtain ⟨e5⟩ := emb (n := n) (c5.trans_le (by omega))
  obtain ⟨e6⟩ := emb (n := n) (c6.trans_le (by omega))
  obtain ⟨e7⟩ := emb (n := n) (c7.trans_le (by omega))
  obtain ⟨e8⟩ := emb (n := n) (c8.trans_le (by omega))
  obtain ⟨e9⟩ := emb (n := n) (c9.trans_le (by omega))
  exact ⟨e9, C.realize9 (n := n) (by omega) (by rw [cB]; omega) e₀ e1 e3 e4 e5 e6 e7 e8 e9⟩

/-- Ordering the accepted indices: the first one and the other one. -/
def ef (C : Setup κ β δ ζ q G 3) (rk : Ix 3 → ℕ) (S : Finset κ) (γ : Ix 3) : ℤ :=
  relu (C.eps S γ - ∑ γ' ∈ univ.filter (fun γ' => rk γ' < rk γ), C.eps S γ')

lemma order_sem (C : Setup κ β δ ζ q G 3) (rk : Ix 3 → ℕ) (hrk : Function.Injective rk) (S : Finset κ) (hS : S.card ≤ 2) :
    ∃ (p : Bool → Option κ) (g : κ → Ix 3), IsSep S p ∧ (∀ o i, p o = some i → ∀ z, C.lam S (g i) z = bi (C.Λ i z)) ∧
      (∀ γ, C.ef rk S γ = oel (p true) 0 fun i => if g i = γ then 1 else 0) ∧
      (∀ γ, C.eps S γ - C.ef rk S γ = oel (p false) 0 fun i => if g i = γ then 1 else 0) := by
  obtain ⟨h01, g, hinj, hacc, hlam⟩ := C.decoding S hS
  have heps : ∀ γ, C.eps S γ = ∑ i ∈ S, if g i = γ then 1 else 0 := by
    intro γ
    rcases h01 γ with h | h
    · rw [h]; symm; refine sum_eq_zero fun i hi => if_neg fun hg => ?_
      have := (hacc γ).mpr ⟨i, hi, hg⟩; rw [h] at this; exact zero_ne_one this
    · obtain ⟨i, hi, hg⟩ := (hacc γ).mp h
      rw [h, sum_eq_single_of_mem i hi]
      · simp [hg]
      · intro j hj hne; exact if_neg fun hg' => hne (hinj hj hi (hg'.trans hg.symm))
  have hsumlt : ∀ γ (i : κ), ∑ γ' ∈ univ.filter (fun γ' => rk γ' < rk γ), (if g i = γ' then (1 : ℤ) else 0)
      = if rk (g i) < rk γ then 1 else 0 := by intro γ i; rw [sum_ite_eq]; simp
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with h | h | h
  · rw [card_eq_zero] at h; subst h
    have e0 : ∀ γ, C.eps ∅ γ = 0 := fun γ => by rw [heps]; simp
    have f0 : ∀ γ, C.ef rk ∅ γ = 0 := fun γ => by simp [ef, e0, relu]
    exact ⟨fun _ => none, g, ⟨by simp [oel], by simp, by simp⟩, by simp, fun γ => by rw [f0]; rfl, fun γ => by rw [e0, f0]; rfl⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have e0 : ∀ γ, C.eps {i} γ = if g i = γ then 1 else 0 := fun γ => by rw [heps, sum_singleton]
    have f0 : ∀ γ, C.ef rk {i} γ = if g i = γ then 1 else 0 := by
      intro γ; simp only [ef, e0, hsumlt]
      by_cases hg : g i = γ
      · simp [hg, relu]
      · simp only [if_neg hg]; split_ifs <;> simp [relu]
    refine ⟨fun o => if o then some i else none, g, ⟨by simp [oel], by simp, by simp⟩, ?_, fun γ => by rw [f0]; rfl,
      fun γ => by rw [e0, f0, sub_self]; rfl⟩
    intro o j hj z; cases o
    · simp at hj
    · simp at hj; subst hj; exact hlam i (by simp) z
  · have hord : ∃ i j, i ≠ j ∧ S = {i, j} ∧ rk (g i) < rk (g j) := by
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
      have hne : rk (g i) ≠ rk (g j) := fun h => hij (hinj (by simp) (by simp) (hrk h))
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, hij, rfl, h⟩
      · exact ⟨j, i, hij.symm, pair_comm i j, h⟩
    obtain ⟨i, j, hij, rfl, hlt⟩ := hord
    have hgij : g i ≠ g j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have e0 : ∀ γ, C.eps {i, j} γ = (if g i = γ then 1 else 0) + if g j = γ then 1 else 0 :=
      fun γ => by rw [heps, sum_pair hij]
    have f0 : ∀ γ, C.ef rk {i, j} γ = if g i = γ then 1 else 0 := by
      intro γ; simp only [ef, e0, sum_add_distrib, hsumlt]
      by_cases hg : g i = γ
      · subst hg; simp [Ne.symm hgij, not_lt.mpr hlt.le, relu]
      · by_cases hg' : g j = γ
        · subst hg'; simp [hgij, hlt, relu]
        · simp only [if_neg hg, if_neg hg']; split_ifs <;> simp [relu]
    refine ⟨fun o => if o then some i else some j, g, ⟨fun f => by simp [oel, sum_pair hij], by simp [card_pair hij], ?_⟩, ?_,
      fun γ => by rw [f0]; rfl, fun γ => by rw [e0, f0, add_sub_cancel_left]; rfl⟩
    · intro j' hj'; simp at hj'; subst hj'; exact ⟨i, by simp, hij, rfl⟩
    · intro o k hk z; cases o
      · simp at hk; subst hk; exact hlam j (by simp) z
      · simp at hk; subst hk; exact hlam i (by simp) z

/-- After decoding, three layers give the two registers in a fixed order and the bit `|S| = 2`. -/
theorem orderStage (C : Setup κ β δ ζ q G 3) {V₀ : Type} {e₀ : V₀ ↪ Fin n} {y₀ : V₀ → Inp κ → ℤ} (h9 : Rz e₀ y₀ D C.y9)
    (hw : 36 * Fintype.card ζ + 24 ≤ n) :
    ∃ p : Inp κ → Bool → Option κ, (∀ S, IsSep S.1 (p S)) ∧
      Rz e₀ y₀ (D + 3) (Sum.elim (fun (z : Bool × ζ) S => bi (oel (p S z.1) false fun i => C.Λ i z.2))
        fun (_ : Unit) S => bi (p S false).isSome) := by
  let rk : Ix 3 → ℕ := fun γ => (Fintype.equivFin (Ix 3) γ : ℕ)
  have hrk : Function.Injective rk := fun a b h => (Fintype.equivFin (Ix 3)).injective (Fin.ext h)
  choose p g hp hlam hef hes using fun S : Inp κ => C.order_sem rk hrk S.1 S.2
  refine ⟨p, hp, ?_⟩
  have cI : Fintype.card (Ix 3) = 12 := by simp
  obtain ⟨k1, k2, k3⟩ := cards2 (Ix 3) ζ cI rfl
  have eps0 : ∀ γ (S : Inp κ), 0 ≤ C.eps S.1 γ := fun γ S => relu_nonneg _
  have b1 : |(-1 : ℤ)| ≤ n := by simp; omega
  have r1 := h9.step (V' := Ix 3 ⊕ (Ix 3 ⊕ (Ix 3 × ζ))) (Sum.elim (fun γ S => C.ef rk S.1 γ) C.y9)
    (by rw [k1]; omega) (by
      rintro (γ | z)
      · refine ⟨fun u => u (.inl γ) - ∑ γ', (if rk γ' < rk γ then 1 else 0) * u (.inl γ'), 0,
          ((Fm.proj _).sub (Fm.sum 1 Sum.inl Sum.inl_injective _ fun _ => by split_ifs <;> simp)).mono (by norm_num),
          by simp, fun S => ?_⟩
        simp only [Sum.elim_inl, ef, y9, add_zero, ite_mul, one_mul, zero_mul, ← sum_filter]
      · refine Nrn.keep _ z fun S => ?_
        rcases z with γ | ⟨γ, z⟩
        · exact eps0 γ S
        · exact C.rd_nonneg _ _ _)
  let ee : Bool → Ix 3 → Inp κ → ℤ := fun o γ S => if o then C.ef rk S.1 γ else C.eps S.1 γ - C.ef rk S.1 γ
  have hee : ∀ o γ S, ee o γ S = oel (p S o) 0 fun i => if g S i = γ then 1 else 0 := by
    intro o γ S; cases o
    · exact hes S γ
    · exact hef S γ
  have r2 := r1.step (V' := (Bool × Ix 3 × ζ) ⊕ Unit)
    (Sum.elim (fun z S => relu (C.lam S.1 z.2.1 z.2.2 + ee z.1 z.2.1 S - 1)) fun _ S => bi (p S false).isSome)
    (by rw [k2]; omega) (by
      rintro (⟨o, γ, z⟩ | _)
      · cases o
        · refine ⟨fun u => u (.inr (.inr (γ, z))) + (u (.inr (.inl γ)) - u (.inl γ)), -1,
            ((Fm.proj _).add ((Fm.proj _).sub (Fm.proj _))).mono (by norm_num), b1, fun S => rfl⟩
        · refine ⟨fun u => u (.inr (.inr (γ, z))) + u (.inl γ), -1,
            ((Fm.proj _).add (Fm.proj _)).mono (by norm_num), b1, fun S => rfl⟩
      · refine ⟨fun u => ∑ γ, 1 * u (.inr (.inl γ)) - ∑ γ, 1 * u (.inl γ), 0,
          ((Fm.sum 1 (fun γ => Sum.inr (Sum.inl γ)) (fun _ _ h => by simpa using h) _ fun _ => by simp).sub
            (Fm.sum 1 Sum.inl Sum.inl_injective _ fun _ => by simp)).mono (by norm_num), by simp, fun S => ?_⟩
        simp only [Sum.elim_inl, Sum.elim_inr, one_mul, add_zero, y9, ← sum_sub_distrib]
        have : ∑ γ, (C.eps S.1 γ - C.ef rk S.1 γ) = bi (p S false).isSome := by
          simp only [hes S]; cases p S false <;> simp [oel]
        rw [this, relu_bi])
  have hread : ∀ o z (S : Inp κ), ∑ γ, relu (C.lam S.1 γ z + ee o γ S - 1) = bi (oel (p S o) false fun i => C.Λ i z) := by
    intro o z S
    have b : ∀ γ, C.lam S.1 γ z = 0 ∨ C.lam S.1 γ z = 1 := fun γ => C.rd_bit S.1 S.2 γ _
    simp only [hee]
    cases ho : p S o with
    | none =>
      simp only [oel]; refine sum_eq_zero fun γ _ => ?_
      rcases b γ with h | h <;> rw [h] <;> simp [relu]
    | some i =>
      simp only [oel]
      rw [sum_eq_single (g S i)]
      · rw [hlam S o i ho z]; cases C.Λ i z <;> simp [relu]
      · intro γ _ hne; rw [if_neg hne.symm]; rcases b γ with h | h <;> rw [h] <;> simp [relu]
      · simp
  exact r2.step _ (by rw [k3]; omega) (by
    rintro (⟨o, z⟩ | _)
    · refine ⟨fun u => ∑ γ, 1 * u (.inl (o, γ, z)), 0, (Fm.sum 1 (fun γ => Sum.inl (o, γ, z)) (fun _ _ h => by simpa using h) _
        fun _ => by simp).mono (by norm_num), by simp, fun S => ?_⟩
      simp only [Sum.elim_inl, one_mul, add_zero, hread, relu_bi]
    · exact Nrn.keep _ (Sum.inr ()) fun S => bi_nonneg _)
end Setup

/-- **Theorem 2(b)**, for one good code and given width parameters. -/
theorem random_and_core {β β' : Type} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β'] {δ : Type} [Fintype δ]
    [DecidableEq δ] {q G w w' lq q' l' : ℕ} (C : Setup κ β δ (Fin L) q G 3)
    (hd : Function.Injective C.Λ) (cB : Fintype.card β = w) (cD : Fintype.card δ = lq) (hw6 : 6 ≤ w) (hlq : lq < q)
    (hGq : G ≤ q) (hGl : G * lq ≤ 4 * q) (hLw : L ≤ w * lq)
    {h l N : ℕ} (hN : N = 2 ^ h) (hl2 : 2 ≤ l) (hl : l ≤ N) (hll : l ^ 2 ≤ 4 * N) (h1 : 2 ^ l * l ≤ 4 * N ^ 2)
    (hL : L ≤ l) (hm : 2 * m' ≤ 2 ^ l) (cB' : Fintype.card β' = w') (hl' : l' ≤ l) (hq' : q' ≤ 2 ^ l')
    (hn1 : 110 * (w * q) ≤ n) (hn2 : 50 * (w' + 3) * N ≤ n) (P' : Fin m' → β' → Fin q')
    (e : Fin m' → Finset κ) (he : Function.Injective e) (he2 : ∀ t, (e t).card = 2)
    (e₀ : β × Fin q ↪ Fin n) (e' : β' × Fin q' ↪ Fin n) :
    Realized e₀ (fun z (S : Setup.Inp κ) => inp C.P S.1 z.1 z.2) 27 e'
      (fun z (S : Setup.Inp κ) => ∑ t, if e t = S.1 then (if P' t z.1 = z.2 then 1 else 0) else 0) := by
  have h9 := C.decode_rz cB cD hw6 hlq hGq hGl (by simpa using hLw) hn1 e₀
  have hNn : 150 * N ≤ n := by
    calc 150 * N = 50 * 3 * N := by ring
      _ ≤ 50 * (w' + 3) * N := by gcongr; omega
      _ ≤ n := hn2
  obtain ⟨p, hp, r12⟩ := C.orderStage h9 (by rw [Fintype.card_fin]; omega)
  let Val : Fin m' → (β' × Fin l') → Bool := fun t z => digits l' (P' t z.1) z.2
  have r26 := andStage (c := w') hN hl2 hl hll h1 hL hm (ω := β' × Fin l')
    (by rw [Fintype.card_prod, cB', Fintype.card_fin]; exact Nat.mul_le_mul_left _ hl') hn2 C.Λ hd e he he2 Val p hp
    r12 (fun o i => .inl (o, i)) (fun _ _ _ _ h => by simpa using h) (.inr ()) (fun _ _ _ => rfl) (fun _ => rfl)
  refine r26.finish _ e' ?_
  rintro ⟨b, a⟩
  refine ⟨fun u => ∑ j, (if digits l' a j then 1 else -1) * u (.inl (b, j)) + u (.inr ()), -∑ j, bi (digits l' a j),
    ((Fm.sum 1 (fun j => Sum.inl (b, j)) (fun _ _ h => by simpa using h) _ fun j => by split_ifs <;> simp).add
      (Fm.proj _)).mono (by norm_num), ?_, fun S => ?_⟩
  · rw [abs_neg, abs_of_nonneg (sum_nonneg fun j _ => bi_nonneg _)]
    calc ∑ j, bi (digits l' a j) ≤ ∑ _j : Fin l', (1 : ℤ) := sum_le_sum fun j _ => by cases digits l' a j <;> simp
      _ ≤ n := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; exact_mod_cast (by omega : l' ≤ n)
  · refine (hit_sum he S.1 fun t => if P' t b = a then 1 else 0).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hmt := matching (fun j => oel (hit e S.1) false fun t => Val t (b, j)) (digits l' a) (hit e S.1).isSome
    have e1 : relu (∑ j, (if digits l' a j then 1 else -1) * bi (oel (hit e S.1) false fun t => Val t (b, j))
        + bi (hit e S.1).isSome + -∑ j, bi (digits l' a j))
        = if (hit e S.1).isSome = true ∧ (fun j => oel (hit e S.1) false fun t => Val t (b, j)) = digits l' a then 1 else 0 := by
      rw [← hmt]; simp only [ite_mul, one_mul, neg_mul]; congr 1; ring
    rw [e1]
    cases hit e S.1 with
    | none => simp [oel]
    | some t =>
      simp only [oel, Option.isSome_some, true_and, Val]
      congr 1
      exact propext ⟨fun h => by rw [h], fun h => digits_inj hq' h⟩
end SuperGap
