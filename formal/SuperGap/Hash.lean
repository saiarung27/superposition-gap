import SuperGap.Dict
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Parity of the number of ones. -/
def par {k : ℕ} (f : Fin k → Bool) : Bool := decide ((univ.filter fun j => f j = true).card % 2 = 1)

/-- A bit in the field with two elements. -/
def z2 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma par_eq_iff {k : ℕ} (f g : Fin k → Bool) : par f = par g ↔ ∑ j, z2 (f j) = ∑ j, z2 (g j) := by
  have h : ∀ f : Fin k → Bool, ∑ j, z2 (f j) = (((univ : Finset (Fin k)).filter fun j => f j = true).card : ZMod 2) := by
    intro f; unfold z2; exact sum_boole _ _
  rw [h, h, ZMod.natCast_eq_natCast_iff', par, par, decide_eq_decide]
  omega

variable {r E : ℕ}

/-- The Toeplitz hash with seed `s`. -/
def toep (s : Fin (r + E) → Bool) (x : Fin r → Bool) (i : Fin E) : Bool :=
  par (k := r) fun j => s ⟨i + j, by omega⟩ && x j

/-- Agreement in the first `a` coordinates. -/
def col (a : ℕ) (s : Fin (r + E) → Bool) (x y : Fin r → Bool) : Prop :=
  ∀ i : Fin E, (i : ℕ) < a → toep s x i = toep s y i

open Classical in
/-- Two different keys agree in the first `a` coordinates for at most a fraction `2^(-a)` of the seeds. -/
lemma toep_universal {x y : Fin r → Bool} (hxy : x ≠ y) (a : ℕ) (ha : a ≤ E) :
    2 ^ a * (univ.filter fun s : Fin (r + E) → Bool => col a s x y).card ≤ Fintype.card (Fin (r + E) → Bool) := by
  induction a with
  | zero => rw [pow_zero, one_mul]; exact card_le_univ (α := Fin (r + E) → Bool) _
  | succ a ih =>
    have ih := ih (by omega)
    -- last place where the keys differ
    have hne : (univ.filter fun j => x j ≠ y j).Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy; exact ⟨j, by simp [hj]⟩
    obtain ⟨j₀, hj₀, hmax⟩ := exists_max_image _ (fun j : Fin r => (j : ℕ)) hne
    simp only [mem_filter, mem_univ, true_and] at hj₀ hmax
    let k₀ : Fin (r + E) := ⟨a + j₀, by omega⟩
    let i₀ : Fin E := ⟨a, by omega⟩
    let flip : (Fin (r + E) → Bool) → Fin (r + E) → Bool := fun s => Function.update s k₀ (!s k₀)
    have hflip : Function.Injective flip := by
      intro s t h
      funext k
      have hk := congrFun h k
      by_cases e : k = k₀
      · subst e; simpa [flip] using hk
      · simpa [flip, Function.update_of_ne e] using hk
    have diff : ∀ (s : Fin (r + E) → Bool) (i : Fin E), (toep s x i = toep s y i) ↔
        ∑ j : Fin r, z2 (s ⟨i + j, by omega⟩) * (z2 (x j) - z2 (y j)) = 0 := by
      intro s i
      have m : ∀ a b, z2 (a && b) = z2 a * z2 b := by decide
      rw [toep, toep, par_eq_iff, ← sub_eq_zero, ← sum_sub_distrib]
      simp only [m, mul_sub]
    have low : ∀ s, ∀ i : Fin E, (i : ℕ) < a → ((toep (flip s) x i = toep (flip s) y i) ↔ (toep s x i = toep s y i)) := by
      intro s i hi
      rw [diff, diff]
      have : ∀ j : Fin r, z2 (flip s ⟨i + j, by omega⟩) * (z2 (x j) - z2 (y j))
          = z2 (s ⟨i + j, by omega⟩) * (z2 (x j) - z2 (y j)) := by
        intro j
        by_cases hj : x j = y j
        · rw [hj]; ring
        · have h1 := hmax j hj
          have : (⟨i + j, by omega⟩ : Fin (r + E)) ≠ k₀ := by
            intro h; have := congrArg Fin.val h; simp only [k₀] at this; omega
          simp only [flip, Function.update_of_ne this]
      simp only [this]
    have top : ∀ s, (toep s x i₀ = toep s y i₀) → ¬ (toep (flip s) x i₀ = toep (flip s) y i₀) := by
      intro s h h'
      rw [diff] at h h'
      have e : ∑ j : Fin r, z2 (flip s ⟨i₀ + j, by omega⟩) * (z2 (x j) - z2 (y j))
          - ∑ j : Fin r, z2 (s ⟨i₀ + j, by omega⟩) * (z2 (x j) - z2 (y j)) = 1 := by
        rw [← sum_sub_distrib, sum_eq_single j₀]
        · have : (⟨i₀ + j₀, by omega⟩ : Fin (r + E)) = k₀ := rfl
          rw [this]; simp only [flip, Function.update_self]
          revert hj₀; cases x j₀ <;> cases y j₀ <;> cases s k₀ <;> simp [z2] <;> decide
        · intro j _ hj
          have : (⟨i₀ + j, by omega⟩ : Fin (r + E)) ≠ k₀ := by
            intro h; have := congrArg Fin.val h; simp only [k₀, i₀] at this
            exact hj (Fin.ext (by omega))
          simp only [flip, Function.update_of_ne this, sub_self]
        · simp
      rw [h, h'] at e; exact absurd e (by decide)
    set A := univ.filter fun s : Fin (r + E) → Bool => col a s x y
    have s1 : (univ.filter fun s : Fin (r + E) → Bool => col (a + 1) s x y) = A.filter fun s => toep s x i₀ = toep s y i₀ := by
      ext s; simp only [A, mem_filter, mem_univ, true_and]
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h i₀ (by simp [i₀])⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · have : i = i₀ := Fin.ext h
          rw [this]; exact h2
    have s2 : (A.filter fun s => toep s x i₀ = toep s y i₀).card ≤ (A.filter fun s => ¬ toep s x i₀ = toep s y i₀).card := by
      refine card_le_card_of_injOn flip ?_ hflip.injOn
      intro s hs
      simp only [A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      exact ⟨fun i hi => (low s i hi).mpr (hs.1 i hi), top s hs.2⟩
    have s3 := card_filter_add_card_filter_not (s := A) (fun s => toep s x i₀ = toep s y i₀)
    rw [s1, pow_succ, mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) ih
    omega

/-- Aligned disjoint blocks: sizes `2^(a g)` with total at most `T` can be placed in `[0, T)`, each at a
multiple of its size. -/
lemma blocks {Γ : Type*} [DecidableEq Γ] (a : Γ → ℕ) (G : Finset Γ) :
    ∃ off : Γ → ℕ, (∀ g ∈ G, 2 ^ a g ∣ off g ∧ off g + 2 ^ a g ≤ ∑ g ∈ G, 2 ^ a g) ∧
      ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → off g + 2 ^ a g ≤ off g' ∨ off g' + 2 ^ a g' ≤ off g := by
  induction G using Finset.induction_on_min_value a with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert g₀ G hg₀ hmin ih =>
    obtain ⟨off, h1, h2⟩ := ih
    refine ⟨Function.update off g₀ (∑ g ∈ G, 2 ^ a g), ?_, ?_⟩
    · intro g hg
      rw [sum_insert hg₀]
      rcases mem_insert.mp hg with rfl | hg
      · rw [Function.update_self]
        exact ⟨dvd_sum fun g hg => pow_dvd_pow 2 (hmin g hg), by omega⟩
      · have : g ≠ g₀ := fun h => hg₀ (h ▸ hg)
        rw [Function.update_of_ne this]
        exact ⟨(h1 g hg).1, (h1 g hg).2.trans (Nat.le_add_left _ _)⟩
    · intro g hg g' hg' hne
      rcases mem_insert.mp hg with e | k <;> rcases mem_insert.mp hg' with e' | k'
      · exact absurd (e.trans e'.symm) hne
      · have e2 : g' ≠ g₀ := fun h => hg₀ (h ▸ k')
        rw [e, Function.update_self, Function.update_of_ne e2]; right; exact (h1 g' k').2
      · have e1 : g ≠ g₀ := fun h => hg₀ (h ▸ k)
        rw [e', Function.update_self, Function.update_of_ne e1]; left; exact (h1 g k).2
      · have e1 : g ≠ g₀ := fun h => hg₀ (h ▸ k)
        have e2 : g' ≠ g₀ := fun h => hg₀ (h ▸ k')
        rw [Function.update_of_ne e1, Function.update_of_ne e2]; exact h2 g k g' k' hne

lemma testBit_low {a i N : ℕ} (h : 2 ^ a ∣ N) (hi : i < a) : N.testBit i = false := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.testBit_two_pow_mul]; simp; omega

/-- **Lemma 6, hash functions.** For at most `2^R` keys there are a first seed, and for each of the `2^R`
buckets a seed, a mask and an offset, such that the masked hash plus the offset has no carries and is an
injective address of `R + 3` bits on the keys. -/
theorem exists_hash (R : ℕ) (K : Finset (Fin r → Bool)) (hK : K.card ≤ 2 ^ R) :
    ∃ (s₀ : Fin (r + (R + 3)) → Bool) (seed : (Fin R → Bool) → Fin (r + (R + 3)) → Bool)
      (mask off : (Fin R → Bool) → Fin (R + 3) → Bool),
      (∀ g i, mask g i = true → off g i = false) ∧
      Set.InjOn (fun (x : Fin r → Bool) (i : Fin (R + 3)) =>
        let g : Fin R → Bool := fun i => toep s₀ x (Fin.castLE (by omega) i)
        off g i ^^ (mask g i && toep (seed g) x i)) K := by
  classical
  set E := R + 3 with hE
  -- level 1
  obtain ⟨s₀, hs₀⟩ := exists_few (H := Fin (r + E) → Bool) K (2 ^ R) (col R)
    (fun x _ y _ hxy => toep_universal hxy R (by omega))
  let b : (Fin r → Bool) → Fin R → Bool := fun x i => toep s₀ x (Fin.castLE (by omega) i)
  have hb : ∀ x y, b x = b y ↔ col R s₀ x y := by
    intro x y; constructor
    · intro h i hi; exact congrFun h ⟨i, hi⟩
    · intro h; funext i; exact h _ i.2
  let Kg : (Fin R → Bool) → Finset (Fin r → Bool) := fun g => K.filter fun x => b x = g
  have hpairs : (K.offDiag.filter fun z => col R s₀ z.1 z.2).card ≤ K.card := by
    by_contra h; push Not at h
    have h1 : K.card * (K.card - 1) ≤ K.card * K.card := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ R * K.card < 2 ^ R * (K.offDiag.filter fun z => col R s₀ z.1 z.2).card :=
      Nat.mul_lt_mul_of_pos_left h (by positivity)
    have h3 : K.card * K.card ≤ 2 ^ R * K.card := Nat.mul_le_mul_right _ hK
    omega
  have hsq : ∑ g, (Kg g).card ^ 2 ≤ 2 * K.card := by
    have e1 : ∑ g, (Kg g).card ^ 2 = ((K ×ˢ K).filter fun z => b z.1 = b z.2).card := by
      rw [card_eq_sum_card_fiberwise (f := fun z => b z.1) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)]
      refine sum_congr rfl fun g _ => ?_
      rw [sq, ← card_product]
      congr 1; ext ⟨x, y⟩
      simp only [Kg, mem_product, mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
      · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3, h4.symm.trans h2⟩
    have e2 : ((K ×ˢ K).filter fun z => b z.1 = b z.2) ⊆ K.diag ∪ K.offDiag.filter fun z => col R s₀ z.1 z.2 := by
      rintro ⟨x, y⟩ hz
      simp only [mem_filter, mem_product] at hz
      by_cases h : x = y
      · exact mem_union_left _ (by simp [mem_diag, h, h ▸ hz.1.1])
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hz.1.1, hz.1.2, h⟩, (hb x y).mp hz.2⟩)
    rw [e1]
    refine (card_le_card e2).trans ((card_union_le _ _).trans ?_)
    rw [diag_card]; omega
  -- level 2
  let a : (Fin R → Bool) → ℕ := fun g => Nat.clog 2 ((Kg g).card ^ 2)
  have ha1 : ∀ g, (Kg g).card ^ 2 ≤ 2 ^ a g := fun g => Nat.le_pow_clog (by norm_num) _
  have ha2 : ∀ g, 2 ^ a g ≤ 2 * (Kg g).card ^ 2 + 1 := by
    intro g
    rcases Nat.lt_or_ge 1 ((Kg g).card ^ 2) with h | h
    · have h1 := Nat.pow_pred_clog_lt_self 2 h
      have h2 : 0 < a g := Nat.clog_pos (by norm_num) h
      obtain ⟨c, hc⟩ : ∃ c, a g = c + 1 := ⟨a g - 1, by omega⟩
      have h3 : 2 ^ (a g - 1) < (Kg g).card ^ 2 := h1
      rw [hc] at h3 ⊢; rw [Nat.add_sub_cancel] at h3; rw [pow_succ]; omega
    · have : a g = 0 := Nat.clog_of_right_le_one h 2
      rw [this]; omega
  have hsum : ∑ g, 2 ^ a g ≤ 2 ^ E := by
    calc _ ≤ ∑ g, (2 * (Kg g).card ^ 2 + 1) := sum_le_sum fun g _ => ha2 g
      _ = 2 * ∑ g, (Kg g).card ^ 2 + 2 ^ R := by rw [sum_add_distrib, ← mul_sum]; simp
      _ ≤ 2 * (2 * 2 ^ R) + 2 ^ R := by have := hsq; omega
      _ ≤ 2 ^ E := by rw [hE, pow_add]; omega
  have haE : ∀ g, a g ≤ E := fun g => (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((single_le_sum (f := fun g => 2 ^ a g) (fun _ _ => Nat.zero_le _) (mem_univ g)).trans hsum)
  have hseed : ∀ g, ∃ s : Fin (r + E) → Bool, ∀ x ∈ Kg g, ∀ y ∈ Kg g, x ≠ y → ¬ col (a g) s x y := by
    intro g
    obtain ⟨s, hs⟩ := exists_few (H := Fin (r + E) → Bool) (Kg g) (2 ^ a g) (col (a g))
      (fun x _ y _ hxy => toep_universal hxy (a g) (haE g))
    refine ⟨s, fun x hx y hy hxy hc => ?_⟩
    have h1 : 1 ≤ ((Kg g).offDiag.filter fun z => col (a g) s z.1 z.2).card :=
      card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hy, hxy⟩, hc⟩⟩
    have h2 : 0 < (Kg g).card := card_pos.mpr ⟨x, hx⟩
    have h3 : (Kg g).card * ((Kg g).card - 1) < (Kg g).card ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) h2
    have h4 : 2 ^ a g ≤ 2 ^ a g * ((Kg g).offDiag.filter fun z => col (a g) s z.1 z.2).card := Nat.le_mul_of_pos_right _ h1
    have := ha1 g; omega
  choose seed hseed using hseed
  obtain ⟨off, ho1, ho2⟩ := blocks a (univ : Finset (Fin R → Bool))
  refine ⟨s₀, seed, fun g i => decide ((i : ℕ) < a g), fun g i => (off g).testBit i, ?_, ?_⟩
  · intro g i h; exact testBit_low (ho1 g (mem_univ _)).1 (by simpa using h)
  · intro x hx y hy hxy
    replace hxy : ∀ i : Fin E, ((off (b x)).testBit i ^^ (decide ((i : ℕ) < a (b x)) && toep (seed (b x)) x i))
        = ((off (b y)).testBit i ^^ (decide ((i : ℕ) < a (b y)) && toep (seed (b y)) y i)) := fun i => congrFun hxy i
    have key : b x = b y := by
      by_contra hne
      wlog hle : a (b x) ≤ a (b y) generalizing x y with H
      · exact H hy hx (fun i => (hxy i).symm) (Ne.symm hne) (le_of_not_ge hle)
      have hdiv : off (b x) / 2 ^ a (b y) = off (b y) / 2 ^ a (b y) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        by_cases hi : i + a (b y) < E
        · have h := hxy ⟨i + a (b y), hi⟩
          have e1 : ¬ (i + a (b y) < a (b x)) := by omega
          have e2 : ¬ (i + a (b y) < a (b y)) := by omega
          simpa [e1, e2] using h
        · have big : ∀ g, off g < 2 ^ (i + a (b y)) := by
            intro g
            have h1 := (ho1 g (mem_univ _)).2
            have h2 : 0 < 2 ^ a g := by positivity
            have h3 : 2 ^ E ≤ 2 ^ (i + a (b y)) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          rw [Nat.testBit_eq_false_of_lt (big _), Nat.testBit_eq_false_of_lt (big _)]
      obtain ⟨c, hc⟩ := (ho1 (b y) (mem_univ _)).1
      have hp : 0 < 2 ^ a (b y) := by positivity
      have hq : off (b y) / 2 ^ a (b y) = c := by rw [hc]; exact Nat.mul_div_cancel_left _ hp
      have l1 : off (b y) ≤ off (b x) := by
        rw [hc, ← hq, ← hdiv]; exact Nat.mul_div_le _ _
      have l2 : off (b x) < off (b y) + 2 ^ a (b y) := by
        have := Nat.lt_mul_div_succ (off (b x)) hp
        rw [hdiv, hq, mul_add, mul_one] at this; rw [hc]; exact this
      have hp' : 0 < 2 ^ a (b x) := by positivity
      rcases ho2 (b x) (mem_univ _) (b y) (mem_univ _) hne with h | h <;> omega
    by_contra hne
    refine hseed (b x) x (mem_filter.mpr ⟨hx, rfl⟩) y (mem_filter.mpr ⟨hy, key.symm⟩) hne fun i hi => ?_
    have h := hxy i
    rw [← key] at h
    simpa [hi] using h
end SuperGap
