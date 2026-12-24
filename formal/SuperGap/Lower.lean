import SuperGap.Count
open Finset
namespace SuperGap
set_option linter.deprecated false
set_option linter.unusedSectionVars false

section Orbits
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Number of cycles of `π`, fixed points included. -/
noncomputable def cycles (π : Equiv.Perm κ) : ℕ := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π))

/-- One chosen element in each cycle. -/
noncomputable def reps (π : Equiv.Perm κ) : Finset κ :=
  univ.image fun k => (Quotient.mk (Equiv.Perm.SameCycle.setoid π) k).out

lemma card_reps (π : Equiv.Perm κ) : (reps π).card = cycles π := by
  classical
  have h : reps π = univ.image fun x : Quotient (Equiv.Perm.SameCycle.setoid π) => x.out := by
    ext a; simp only [reps, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.out, by rw [Quotient.out_eq]⟩
  rw [h, card_image_of_injective _ Quotient.out_injective, cycles, Nat.card_eq_fintype_card, card_univ]

/-- A code that is propagated along the cycles is determined by its values on the representatives. -/
lemma determined {α : Type*} (π : Equiv.Perm κ) (Rel : α → α → Prop)
    (hR : ∀ x y y', Rel x y → Rel x y' → y = y') {c c' : κ → α}
    (h : ∀ k, Rel (c k) (c (π k))) (h' : ∀ k, Rel (c' k) (c' (π k)))
    (hrep : ∀ k ∈ reps π, c k = c' k) : c = c' := by
  funext k
  set a := (Quotient.mk (Equiv.Perm.SameCycle.setoid π) k).out with ha
  have hs : π.SameCycle a k := Quotient.exact (s := Equiv.Perm.SameCycle.setoid π) (Quotient.out_eq _)
  obtain ⟨i, hi⟩ := hs.exists_nat_pow_eq
  have hall : ∀ i : ℕ, c ((π ^ i) a) = c' ((π ^ i) a) := by
    intro i
    induction i with
    | zero => exact hrep a (mem_image_of_mem _ (mem_univ k))
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine hR (c ((π ^ i) a)) _ _ (h _) ?_
      rw [ih]; exact h' _
  rw [← hi]; exact hall i
end Orbits

section Uniform
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] {D n : ℕ}
open Classical in
/-- Theorem 3(a), as a count: for a fixed input code, at most `2^B` output codes are written by
some network of size at most `B`. There are `|α|^m` codes in all. -/
theorem lower_a (B : ℕ) (inp : κ → Fin n → ℤ) (out : α → Fin n → ℤ) (hout : Function.Injective out)
    (π : Equiv.Perm κ) :
    ((univ.filter fun c' : κ → α => ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = out (c' (π k))).card : ℝ)
      ≤ 2 ^ B := by
  refine le_trans ?_ (card_nets D n B)
  have hsub : (univ.filter fun c' : κ → α => ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = out (c' (π k)))
      ⊆ (nets D n B).biUnion fun N => univ.filter fun c' : κ → α => ∀ k, N.eval (inp k) = out (c' (π k)) := by
    intro c hc; simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hc ⊢; exact hc
  have h1 : ∀ N ∈ nets D n B,
      (univ.filter fun c' : κ → α => ∀ k, N.eval (inp k) = out (c' (π k))).card ≤ 1 := by
    intro N _
    refine card_le_one.mpr fun c hc c' hc' => ?_
    simp only [mem_filter, mem_univ, true_and] at hc hc'
    funext k
    have a := hc (π.symm k); have b := hc' (π.symm k)
    rw [Equiv.apply_symm_apply] at a b
    exact hout (a.symm.trans b)
  exact_mod_cast (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ 1 h1).trans (by simp))

open Classical in
/-- Theorem 3(b), as a count: input and output code equal. -/
theorem lower_b (B : ℕ) (emb : α → Fin n → ℤ) (hemb : Function.Injective emb) (π : Equiv.Perm κ) :
    ((univ.filter fun c : κ → α => ∃ N ∈ nets D n B, ∀ k, N.eval (emb (c k)) = emb (c (π k))).card : ℝ)
      ≤ 2 ^ B * (Fintype.card α : ℝ) ^ cycles π := by
  have hsub : (univ.filter fun c : κ → α => ∃ N ∈ nets D n B, ∀ k, N.eval (emb (c k)) = emb (c (π k)))
      ⊆ (nets D n B).biUnion fun N => univ.filter fun c : κ → α => ∀ k, N.eval (emb (c k)) = emb (c (π k)) := by
    intro c hc; simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hc ⊢; exact hc
  have h1 : ∀ N ∈ nets D n B,
      (univ.filter fun c : κ → α => ∀ k, N.eval (emb (c k)) = emb (c (π k))).card
        ≤ Fintype.card α ^ cycles π := by
    intro N _
    have : Fintype.card (reps π → α) = Fintype.card α ^ cycles π := by
      rw [Fintype.card_fun, Fintype.card_coe, card_reps]
    rw [← this, ← card_univ]
    refine card_le_card_of_injOn (fun c k => c k) (fun _ _ => mem_univ _) ?_
    intro c hc c' hc' he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    refine determined π (fun x y => N.eval (emb x) = emb y) (fun x y y' a b => hemb (a.symm.trans b)) hc hc' ?_
    exact fun k hk => congrFun he ⟨k, hk⟩
  have h2 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ h1)
  calc _ ≤ ((nets D n B).card : ℝ) * (Fintype.card α : ℝ) ^ cycles π := by exact_mod_cast h2
    _ ≤ _ := by gcongr; exact card_nets D n B
end Uniform

section Bernoulli
variable {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- Probability of a column with independent entries equal to 1 with probability `p`. -/
def wt (p : ℝ) (x : δ → Bool) : ℝ := ∏ j, if x j then p else 1 - p
def ones (x : δ → Bool) : ℕ := (univ.filter fun j => x j = true).card
/-- Probability of a code (independent columns). -/
def Wt (p : ℝ) (c : κ → δ → Bool) : ℝ := ∏ k, wt p (c k)

lemma sum_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (f : ι → α → ℝ) :
    ∑ c : ι → α, ∏ k, f k (c k) = ∏ k, ∑ x, f k x := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma prod_mono {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have h1 := ih (fun j hj => h0 j (mem_insert_of_mem hj)) fun j hj => h j (mem_insert_of_mem hj)
    exact mul_le_mul (h i (mem_insert_self _ _)) h1
      (prod_nonneg fun j hj => h0 j (mem_insert_of_mem hj))
      ((h0 i (mem_insert_self _ _)).trans (h i (mem_insert_self _ _)))

lemma wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : δ → Bool) : 0 ≤ wt p x :=
  prod_nonneg fun j _ => by split_ifs <;> linarith

lemma wt_sum (p : ℝ) : ∑ x : δ → Bool, wt p x = 1 := by
  unfold wt; rw [sum_prod (fun _ b => if b = true then p else 1 - p)]; simp

lemma Wt_sum (p : ℝ) : ∑ c : κ → δ → Bool, Wt p c = 1 := by
  unfold Wt; rw [sum_prod (fun _ x => wt p x)]; simp [wt_sum]

lemma prod_ite_ones (a : ℝ) (x : δ → Bool) : (∏ j, if x j then a else 1) = a ^ ones x := by
  rw [ones, ← prod_filter, prod_const]

lemma wt_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : δ → Bool) : wt p x ≤ p ^ ones x := by
  rw [← prod_ite_ones]
  exact prod_mono _ (fun j _ => by split_ifs <;> linarith) fun j _ => by split_ifs <;> linarith

lemma wt_half (p : ℝ) : ∑ x : δ → Bool, wt p x * (1 / 2) ^ ones x = (1 - p / 2) ^ Fintype.card δ := by
  have : ∀ x : δ → Bool, wt p x * (1 / 2) ^ ones x = ∏ j, (fun b : Bool => if b then p / 2 else 1 - p) (x j) := by
    intro x; rw [← prod_ite_ones, wt, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases h : x j = true <;> simp [h]; ring
  simp_rw [this]
  rw [sum_prod (fun _ b => if b = true then p / 2 else 1 - p)]
  simp only [Fintype.sum_bool, prod_const, card_univ]
  congr 1; simp; ring

/-- Ones in the columns outside `R`. -/
def onesOff (R : Finset κ) (c : κ → δ → Bool) : ℕ := ∑ k ∈ Rᶜ, ones (c k)

lemma Wt_split (p : ℝ) (R : Finset κ) (c : κ → δ → Bool) :
    Wt p c = (∏ k ∈ R, wt p (c k)) * ∏ k ∈ Rᶜ, wt p (c k) := (prod_mul_prod_compl R _).symm

lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (s : Finset ι)
    (t : ι → Finset α) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith [sum_nonneg (s := t i ∩ s.biUnion t) fun a _ => hf a]

/-- The heart of Theorem 3(c). If the codes in `G` are determined by their columns in `R`, the
probability of being in `G` with at least `K` ones outside `R` is at most `p^K`. -/
lemma heart {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (R : Finset κ) (K : ℝ) (G : Finset (κ → δ → Bool))
    (hG : ∀ c ∈ G, ∀ c' ∈ G, (∀ k ∈ R, c k = c' k) → c = c') (hK : ∀ c ∈ G, K ≤ onesOff R c) :
    ∑ c ∈ G, Wt p c ≤ p ^ K := by
  have step : ∀ c ∈ G, Wt p c ≤ (∏ k ∈ R, wt p (c k)) * p ^ K := by
    intro c hc
    rw [Wt_split p R]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ => wt_nonneg h0.le h1 _)
    calc _ ≤ ∏ k ∈ Rᶜ, p ^ ones (c k) :=
          prod_mono _ (fun k _ => wt_nonneg h0.le h1 _) fun k _ => wt_le h0.le h1 _
      _ = p ^ onesOff R c := by rw [prod_pow_eq_pow_sum, onesOff]
      _ = p ^ ((onesOff R c : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ p ^ K := Real.rpow_le_rpow_of_exponent_ge h0 h1 (hK c hc)
  have mass : ∑ c ∈ G, ∏ k ∈ R, wt p (c k) ≤ 1 := by
    have hinj : Set.InjOn (fun (c : κ → δ → Bool) (k : R) => c k) G := by
      intro c hc c' hc' he
      exact hG c hc c' hc' fun k hk => congrFun he ⟨k, hk⟩
    have e : ∀ c : κ → δ → Bool, ∏ k ∈ R, wt p (c k) = Wt p (fun k : R => c k) := by
      intro c; rw [Wt, ← prod_coe_sort]
    simp_rw [e]
    rw [← sum_image (f := fun a : R → δ → Bool => Wt p a) hinj]
    calc _ ≤ ∑ a : R → δ → Bool, Wt p a :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun a _ _ => prod_nonneg fun k _ => wt_nonneg h0.le h1 _
      _ = 1 := Wt_sum p
  calc _ ≤ ∑ c ∈ G, (∏ k ∈ R, wt p (c k)) * p ^ K := sum_le_sum step
    _ = (∑ c ∈ G, ∏ k ∈ R, wt p (c k)) * p ^ K := by rw [sum_mul]
    _ ≤ 1 * p ^ K := mul_le_mul_of_nonneg_right mass (Real.rpow_nonneg h0.le _)
    _ = _ := one_mul _

/-- The tail bound: few ones outside `R` is unlikely. -/
lemma tail {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (R : Finset κ) :
    ∑ c ∈ univ.filter (fun c : κ → δ → Bool => (onesOff R c : ℝ) < p * Fintype.card δ * (Rᶜ).card / 2),
      Wt p c ≤ Real.exp (-(p * Fintype.card δ * (Rᶜ).card / 8)) := by
  set K : ℝ := p * Fintype.card δ * (Rᶜ).card / 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hW : ∀ c : κ → δ → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg h0 h1 _
  have markov : ∀ c ∈ univ.filter (fun c : κ → δ → Bool => (onesOff R c : ℝ) < K),
      Wt p c ≤ (2 : ℝ) ^ K * (Wt p c * (1 / 2) ^ onesOff R c) := by
    intro c hc
    have hc := (mem_filter.mp hc).2
    have : (1 : ℝ) ≤ (2 : ℝ) ^ K * (1 / 2) ^ onesOff R c := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith [hW c]
  have total : ∑ c : κ → δ → Bool, Wt p c * (1 / 2) ^ onesOff R c
      = (1 - p / 2) ^ (Fintype.card δ * (Rᶜ).card) := by
    have e : ∀ c : κ → δ → Bool, Wt p c * (1 / 2) ^ onesOff R c
        = ∏ k, (fun k x => wt p x * if k ∈ Rᶜ then (1 / 2 : ℝ) ^ ones x else 1) k (c k) := by
      intro c
      simp only [prod_mul_distrib, Wt]
      congr 1
      rw [onesOff, ← prod_pow_eq_pow_sum, prod_ite_mem, univ_inter]
    simp_rw [e]
    rw [sum_prod (fun k x => wt p x * if k ∈ Rᶜ then (1 / 2 : ℝ) ^ ones x else 1)]
    have e2 : ∀ k, ∑ x : δ → Bool, (wt p x * if k ∈ Rᶜ then (1 / 2 : ℝ) ^ ones x else 1)
        = if k ∈ Rᶜ then (1 - p / 2) ^ Fintype.card δ else 1 := by
      intro k; split_ifs
      · exact wt_half p
      · simp [wt_sum]
    simp_rw [e2]
    rw [prod_ite_mem, univ_inter, prod_const, ← pow_mul]
  calc _ ≤ ∑ c ∈ univ.filter (fun c : κ → δ → Bool => (onesOff R c : ℝ) < K),
          (2 : ℝ) ^ K * (Wt p c * (1 / 2) ^ onesOff R c) := sum_le_sum markov
    _ ≤ ∑ c : κ → δ → Bool, (2 : ℝ) ^ K * (Wt p c * (1 / 2) ^ onesOff R c) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => by have := hW c; positivity
    _ = (2 : ℝ) ^ K * (1 - p / 2) ^ (Fintype.card δ * (Rᶜ).card) := by rw [← mul_sum, total]
    _ ≤ Real.exp (Real.log 2 * K) * Real.exp (-K) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc _ ≤ Real.exp (-(p / 2)) ^ (Fintype.card δ * (Rᶜ).card) :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p / 2))]) _
          _ = Real.exp (-K) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; rw [hKdef]; ring
    _ ≤ _ := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have := Real.log_two_lt_d9
        have : p * Fintype.card δ * (Rᶜ).card / 8 = K / 4 := by rw [hKdef]; ring
        rw [this]; nlinarith

open Classical in
/-- Union bound over all networks of size at most `B`. -/
lemma lower_core {D n : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (B : ℕ) (R : Finset κ)
    (Good : Net D n → (κ → δ → Bool) → Prop)
    (hdet : ∀ N c c', Good N c → Good N c' → (∀ k ∈ R, c k = c' k) → c = c') :
    ∑ c ∈ univ.filter (fun c => ∃ N ∈ nets D n B, Good N c), Wt p c
      ≤ 2 ^ B * p ^ (p * Fintype.card δ * (Rᶜ).card / 2)
        + Real.exp (-(p * Fintype.card δ * (Rᶜ).card / 8)) := by
  set K : ℝ := p * Fintype.card δ * (Rᶜ).card / 2
  have hW : ∀ c : κ → δ → Bool, 0 ≤ Wt p c := fun c => prod_nonneg fun k _ => wt_nonneg h0.le h1 _
  let G : Net D n → Finset (κ → δ → Bool) := fun N => univ.filter fun c => Good N c ∧ K ≤ onesOff R c
  have hsub : univ.filter (fun c => ∃ N ∈ nets D n B, Good N c)
      ⊆ (nets D n B).biUnion G ∪ univ.filter (fun c : κ → δ → Bool => (onesOff R c : ℝ) < K) := by
    intro c hc
    obtain ⟨N, hN, hg⟩ := (mem_filter.mp hc).2
    rcases le_or_gt K (onesOff R c : ℝ) with h | h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨N, hN, mem_filter.mpr ⟨mem_univ _, hg, h⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hG : ∀ N, ∑ c ∈ G N, Wt p c ≤ p ^ K := fun N =>
    heart h0 h1 R K (G N)
      (fun c hc c' hc' => hdet N c c' (mem_filter.mp hc).2.1 (mem_filter.mp hc').2.1)
      fun c hc => (mem_filter.mp hc).2.2
  have hb : ∑ c ∈ (nets D n B).biUnion G, Wt p c ≤ 2 ^ B * p ^ K := by
    calc _ ≤ ∑ N ∈ nets D n B, ∑ c ∈ G N, Wt p c := sum_biUnion_le hW _ _
      _ ≤ ∑ _N ∈ nets D n B, p ^ K := sum_le_sum fun N _ => hG N
      _ = (nets D n B).card * p ^ K := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_nets D n B) (Real.rpow_nonneg h0.le _)
  calc _ ≤ ∑ c ∈ (nets D n B).biUnion G ∪ univ.filter (fun c : κ → δ → Bool => (onesOff R c : ℝ) < K), Wt p c :=
        sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hW c
    _ ≤ ∑ c ∈ (nets D n B).biUnion G, Wt p c
        + ∑ c ∈ univ.filter (fun c : κ → δ → Bool => (onesOff R c : ℝ) < K), Wt p c := by
        rw [← sum_union_inter]
        linarith [sum_nonneg (s := (nets D n B).biUnion G ∩ univ.filter
          (fun c : κ → δ → Bool => (onesOff R c : ℝ) < K)) fun c _ => hW c]
    _ ≤ _ := add_le_add hb (tail h0.le h1 R)

open Classical in
/-- Theorem 3(c), input code independent of the output code (fixed here): `M = m`. -/
theorem lower_c_indep {D n : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (B : ℕ) (inp : κ → Fin n → ℤ)
    (out : (δ → Bool) → Fin n → ℤ) (hout : Function.Injective out) (π : Equiv.Perm κ) :
    ∑ c' ∈ univ.filter (fun c' : κ → δ → Bool => ∃ N ∈ nets D n B, ∀ k, N.eval (inp k) = out (c' (π k))),
      Wt p c' ≤ 2 ^ B * p ^ (p * Fintype.card δ * Fintype.card κ / 2)
        + Real.exp (-(p * Fintype.card δ * Fintype.card κ / 8)) := by
  have := lower_core (D := D) (n := n) h0 h1 B (∅ : Finset κ)
    (fun N (c' : κ → δ → Bool) => ∀ k, N.eval (inp k) = out (c' (π k))) ?_
  · simp only [compl_empty, card_univ] at this
    convert this
  · intro N c c' hc hc' _
    funext k
    have a := hc (π.symm k); have b := hc' (π.symm k)
    rw [Equiv.apply_symm_apply] at a b
    exact hout (a.symm.trans b)

open Classical in
/-- Theorem 3(c), equal input and output code: `M = m - r`. -/
theorem lower_c_same {D n : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (B : ℕ)
    (emb : (δ → Bool) → Fin n → ℤ) (hemb : Function.Injective emb) (π : Equiv.Perm κ) :
    ∑ c ∈ univ.filter (fun c : κ → δ → Bool => ∃ N ∈ nets D n B, ∀ k, N.eval (emb (c k)) = emb (c (π k))),
      Wt p c ≤ 2 ^ B * p ^ (p * Fintype.card δ * (Fintype.card κ - cycles π : ℕ) / 2)
        + Real.exp (-(p * Fintype.card δ * (Fintype.card κ - cycles π : ℕ) / 8)) := by
  have := lower_core (D := D) (n := n) h0 h1 B (reps π)
    (fun N (c : κ → δ → Bool) => ∀ k, N.eval (emb (c k)) = emb (c (π k))) ?_
  · rw [card_compl, card_reps] at this
    convert this
  · intro N c c' hc hc' he
    exact determined π (fun x y => N.eval (emb x) = emb y) (fun x y y' a b => hemb (a.symm.trans b)) hc hc' he
end Bernoulli
end SuperGap
