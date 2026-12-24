import SuperGap.Build
import SuperGap.Main
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Choice of the second table dimension. -/
lemma choose_G {m l : ℕ} (hl : 2 ≤ l) (hq : 2 ^ l ≤ m) (hm : m * l ≤ (2 ^ l) ^ 2) :
    ∃ g ≤ l, 2 * m ≤ 2 ^ l * 2 ^ g ∧ 2 ^ g * l ≤ 4 * 2 ^ l := by
  have hex : ∃ g, 2 * m ≤ 2 ^ l * 2 ^ g := ⟨l, by nlinarith⟩
  classical
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ l := Nat.find_min' hex (by nlinarith)
  refine ⟨Nat.find hex, h2, h1, ?_⟩
  have hub : 2 ^ l * 2 ^ Nat.find hex ≤ 4 * m := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; omega
    · have := Nat.find_min hex (Nat.sub_lt h one_pos)
      obtain ⟨g, hg⟩ : ∃ g, Nat.find hex = g + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hg] at this ⊢
      simp only [Nat.add_sub_cancel, not_le] at this
      rw [pow_succ]; nlinarith
  have hq0 : 0 < 2 ^ l := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hq0
  calc 2 ^ l * (2 ^ Nat.find hex * l) = (2 ^ l * 2 ^ Nat.find hex) * l := by ring
    _ ≤ 4 * m * l := Nat.mul_le_mul_right _ hub
    _ = 4 * (m * l) := by ring
    _ ≤ 4 * (2 ^ l) ^ 2 := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

lemma emb {V : Type} [Fintype V] {n : ℕ} (h : Fintype.card V ≤ n) : Nonempty (V ↪ Fin n) :=
  Function.Embedding.nonempty_of_card_le (by simpa using h)

lemma cards (A B L E Z Q H : Type) [Fintype A] [Fintype B] [Fintype L] [Fintype E] [Fintype Z] [Fintype Q] [Fintype H]
    {a b l e z q h : ℕ} (ha : Fintype.card A = a) (hb : Fintype.card B = b) (hl : Fintype.card L = l)
    (he : Fintype.card E = e) (hz : Fintype.card Z = z) (hq : Fintype.card Q = q) (hh : Fintype.card H = h) :
    Fintype.card ((B × Q) ⊕ (B × Q)) = b * q + b * q ∧
    Fintype.card ((Bool × B × Q) ⊕ (B × Q)) = 2 * (b * q) + b * q ∧
    Fintype.card ((A × E × H) ⊕ (Bool × B × Q)) = a * (e * h) + 2 * (b * q) ∧
    Fintype.card ((A × E) ⊕ ((Bool × B × L) ⊕ Bool)) = a * e + (2 * (b * l) + 2) ∧
    Fintype.card ((Bool × A × B × L × Bool) ⊕ ((A × Z) ⊕ Bool)) = 2 * (a * (b * (l * 2))) + (a * z + 2) ∧
    Fintype.card ((Bool × A × B) ⊕ (A × Z)) = 2 * (a * b) + a * z ∧
    Fintype.card ((A × B) ⊕ ((Bool × A × B) ⊕ (A × Z))) = a * b + (2 * (a * b) + a * z) ∧
    Fintype.card (A ⊕ (A × (B × L))) = a + a * (b * l) ∧
    Fintype.card (A × B × Q) = a * (b * q) := by
  subst ha hb hl he hz hq hh
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, and_self]

/-- The network for any instance `C` of the construction whose layers fit into width `n = 110 w q`. -/
theorem network_of {κ β δ : Type} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    {q G w l n : ℕ} (C : Setup κ β δ (β × δ) q G 3) (P' : κ → β → Fin q) (dig' : Fin q → δ → Bool)
    (hd : Function.Injective dig') (hΛ : ∀ k b j, C.Λ k (b, j) = dig' (P' k b) j)
    (cB : Fintype.card β = w) (cD : Fintype.card δ = l) (hw6 : 6 ≤ w) (hlq : l < q) (hGq : G ≤ q)
    (hGl : G * l ≤ 4 * q) (hn : n = 110 * (w * q)) (e e' : β × Fin q ↪ Fin n) :
    ∃ N : Net 11 n, N.Small ∧ ∀ S : Finset κ, S.card ≤ 2 →
      N.eval (pad e fun z => inp C.P S z.1 z.2) = pad e' fun z => inp P' S z.1 z.2 := by
  have a1 : w * l ≤ w * q := Nat.mul_le_mul_left _ hlq.le
  have a2 : q ≤ w * q := Nat.le_mul_of_pos_left _ (by omega)
  have a3 : w ≤ w * q := Nat.le_mul_of_pos_right _ (by omega)
  have a4 : w * (G * l) ≤ 4 * (w * q) := by
    calc _ ≤ w * (4 * q) := Nat.mul_le_mul_left _ hGl
      _ = _ := by ring
  have cI : Fintype.card (Setup.Ix 3) = 12 := by simp
  have cE : Fintype.card (Setup.Ent β δ (β × δ)) = 2 * (w * l) + 1 := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, cB, cD]; ring
  have cZ : Fintype.card (Option (β × δ)) = w * l + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, cB, cD]
  obtain ⟨c1, c3, c4, c5, c6, c7, c8, c9, c10⟩ := cards (Setup.Ix 3) β δ
    (Setup.Ent β δ (β × δ)) (Option (β × δ)) (Fin q) (Fin G) cI cB cD cE cZ (Fintype.card_fin q) (Fintype.card_fin G)
  have x4 : 12 * ((2 * (w * l) + 1) * G) = 24 * (w * (G * l)) + 12 * G := by ring
  have x6 : 2 * (12 * (w * (l * 2))) = 48 * (w * l) := by ring
  rw [x4] at c4; rw [x6] at c6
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
  obtain ⟨e10⟩ := emb (n := n) (c10.trans_le (by omega))
  have h9 := C.realize9 (n := n) (by omega) (by rw [cB]; omega) e e1 e3 e4 e5 e6 e7 e8 e9
  obtain ⟨N, hN, hev⟩ := C.realize P' dig' hd hΛ (by rw [cD]; omega) h9 e10 e'
  exact ⟨N, hN, fun S hS => hev ⟨S, hS⟩⟩

/-- For a code with (P1) and (P2): the network, its width, depth and small parameters. -/
theorem network {m l q G r n : ℕ} (hqq : q = 2 ^ l) (hGq : G ≤ q) (hGl : G * l ≤ 4 * q) (cls : Fin q → Fin G)
    (P P' : Code (Fin m) q r) (g1 : GoodP1 P) (g2 : GoodP2 cls P) (π : Equiv.Perm (Fin m))
    (hn : n = 110 * ((6 + r) * q)) (e e' : Blk r × Fin q ↪ Fin n) :
    ∃ N : Net 11 n, N.Small ∧ ∀ S : Finset (Fin m), S.card ≤ 2 →
      N.eval (pad e fun z => inp P S z.1 z.2) = pad e' fun z => inp P' (S.map π.toEmbedding) z.1 z.2 := by
  obtain ⟨θ, hθ⟩ := g2
  have p2 : ∀ k k', θ k = θ k' → P k (.inl (θ k, false)) = P k' (.inl (θ k, false)) →
      cls (P k (.inl (θ k, true))) = cls (P k' (.inl (θ k, true))) → k = k' := by
    intro k k' h1 h2 h3
    apply hθ
    simp only [cell, Prod.mk.injEq]
    rw [← h1]; exact ⟨rfl, h2, h3⟩
  obtain ⟨N, hN, hev⟩ := network_of (w := 6 + r) (l := l) (n := n)
    ({ P := P, b₁ := fun t => .inl (t, false), b₂ := fun t => .inl (t, true), ne := by simp
       b₀ := .inl (0, false), cls := cls, dig := digits l, dig_inj := digits_inj hqq.le, θ := θ
       Λ := fun k z => digits l (P' (π k) z.1) z.2, p1 := g1, p2 := p2 } :
      Setup (Fin m) (Blk r) (Fin l) (Blk r × Fin l) q G 3)
    (fun k => P' (π k)) (digits l) (digits_inj hqq.le) (fun _ _ _ => rfl) (by simp) (by simp) (by omega)
    (by rw [hqq]; exact Nat.lt_two_pow_self) hGq hGl hn e e'
  refine ⟨N, hN, fun S hS => (hev S hS).trans ?_⟩
  congr 1; funext z
  rw [inp, inp, sum_map]; rfl

open Classical in
/-- Theorem 2(a) for a given block size `q = 2^l` with `m l ≤ q²` and `q ≤ m`. -/
theorem upper_block {m l r : ℕ} (hl : 2 ≤ l) (hq : 2 ^ l ≤ m) (hm : m * l ≤ (2 ^ l) ^ 2) :
    ∃ Bad : Finset (Code (Fin m) (2 ^ l) r),
      (Bad.card : ℝ) ≤ ((m : ℝ) ^ 3 * (2 / (2 ^ l : ℕ)) ^ (6 + r) + 1 / (m : ℝ) ^ 2)
        * Fintype.card (Code (Fin m) (2 ^ l) r) ∧
      ∀ P ∉ Bad, ∀ (P' : Code (Fin m) (2 ^ l) r) (π : Equiv.Perm (Fin m))
        (e e' : Blk r × Fin (2 ^ l) ↪ Fin (110 * (6 + r) * 2 ^ l)),
        ∃ N : Net 11 (110 * (6 + r) * 2 ^ l), N.size ≤ 132 * (110 * (6 + r) * 2 ^ l) ^ 2 ∧
          ∀ S : Finset (Fin m), S.card ≤ 2 →
            N.eval (pad e fun z => inp P S z.1 z.2) = pad e' fun z => inp P' (S.map π.toEmbedding) z.1 z.2 := by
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
  · intro P hP P' π e e'
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hP
    obtain ⟨N, hN, hev⟩ := network rfl (Nat.pow_le_pow_right (by norm_num) hgl) hGl cls P P' hP.1 hP.2 π
      (Nat.mul_assoc _ _ _) e e'
    refine ⟨N, ?_, hev⟩
    have := hN.size_le (Nat.mul_pos (by omega) hq0)
    linarith

lemma pow_four_le {m : ℕ} (h : 16 ≤ m) : m ^ 4 ≤ 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
      have h1 : 4 * m ^ 3 ≤ m ^ 4 / 4 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        calc 4 * m ^ 3 * 4 = 16 * m ^ 3 := by ring
          _ ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm
          _ = m ^ 4 := by ring
      have h2 : 6 * m ^ 2 ≤ m ^ 3 := by calc _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have h3 : 4 * m + 1 ≤ m ^ 2 := by nlinarith
      have h4 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + (4 * m + 1) := by ring
      omega
    calc _ ≤ 2 * m ^ 4 := this
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

open Classical in
/-- **Upper bound for random codes with a constant number of ones per feature.**
For all `m ≥ 16` there is a block size `q` with `m log₂ m ≤ q² ≤ 4 m log₂ m`, so `q ≤ 2 √(m log₂ m)`.
For all codes `P` outside a set of relative size `m³ (2/q)^(6+r) + 1/m²`, every permutation `π` and every
output code `P'` (for example `P' = P`), a network of depth 11 and width `n = 110 (6+r) q`, with at most
`132 n²` bits in all, maps the sum of the input codes to the sum of the output codes of the images, for
every set of at most two features. -/
theorem upper {m : ℕ} (hm : 16 ≤ m) (r : ℕ) :
    ∃ q : ℕ, (m : ℝ) * Real.logb 2 m ≤ (q : ℝ) ^ 2 ∧ (q : ℝ) ^ 2 ≤ 4 * (m * Real.logb 2 m) ∧
    ∃ Bad : Finset (Code (Fin m) q r),
      (Bad.card : ℝ) ≤ ((m : ℝ) ^ 3 * (2 / q) ^ (6 + r) + 1 / (m : ℝ) ^ 2) * Fintype.card (Code (Fin m) q r) ∧
      ∀ P ∉ Bad, ∀ (P' : Code (Fin m) q r) (π : Equiv.Perm (Fin m)) (e e' : Blk r × Fin q ↪ Fin (110 * (6 + r) * q)),
        ∃ N : Net 11 (110 * (6 + r) * q), N.size ≤ 132 * (110 * (6 + r) * q) ^ 2 ∧
          ∀ S : Finset (Fin m), S.card ≤ 2 →
            N.eval (pad e fun z => inp P S z.1 z.2) = pad e' fun z => inp P' (S.map π.toEmbedding) z.1 z.2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog4 : 4 * Real.logb 2 m ≤ m := by
    have h : ((m : ℝ)) ^ 4 ≤ 2 ^ m := by exact_mod_cast pow_four_le hm
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this; linarith
  have hlog : 4 ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hm0]
    have : (16 : ℝ) ≤ m := by exact_mod_cast hm
    norm_num; exact hm
  set X : ℝ := m * Real.logb 2 m with hX
  have hm16 : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hX64 : 64 ≤ X := by rw [hX]; nlinarith
  have hex : ∃ l : ℕ, X ≤ ((2 ^ l : ℕ) : ℝ) ^ 2 := by
    obtain ⟨l, hl⟩ := exists_nat_gt X
    refine ⟨l, hl.le.trans ?_⟩
    have h1 : (l : ℝ) ≤ (2 ^ l : ℕ) := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
    have h2 : (1 : ℝ) ≤ (2 ^ l : ℕ) := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  have hs := Nat.find_spec hex
  set l := Nat.find hex with hl
  have hl0 : l ≠ 0 := by intro h; rw [h] at hs; norm_num at hs; linarith
  have hub : ((2 ^ l : ℕ) : ℝ) ^ 2 ≤ 4 * X := by
    have := Nat.find_min hex (show l - 1 < l by omega)
    obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, not_le] at this
    rw [hk]; push_cast at this ⊢
    have e : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by ring
    rw [e]; linarith
  have hl2 : 2 ≤ l := by
    by_contra h
    have : l = 1 := by omega
    rw [this] at hs; norm_num at hs; linarith
  have hqm : 2 ^ l ≤ m := by
    have : ((2 ^ l : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by rw [hX] at hub; nlinarith
    exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) hm0.le (by norm_num)).mp this
  have hml : m * l ≤ (2 ^ l) ^ 2 := by
    have h1 : (l : ℝ) ≤ Real.logb 2 m := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hm0, Real.rpow_natCast]; exact_mod_cast hqm
    have : (m : ℝ) * l ≤ ((2 ^ l : ℕ) : ℝ) ^ 2 := le_trans (by rw [hX]; gcongr) hs
    exact_mod_cast this
  exact ⟨2 ^ l, hs, hub, upper_block hl2 hqm hml⟩
end SuperGap
