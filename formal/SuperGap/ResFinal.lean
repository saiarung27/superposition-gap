import SuperGap.ResMain
/-!
# Theorem K: statements

The state after a step is a fixed linear map `R` applied to one layer of ReLU units. For almost every relabelling of the outputs, each layer
of AND gates, and so each reshuffling of the features, then costs one layer of `O(√m)` units.
-/
open Finset
namespace SuperGap.Res
open SuperGap.Depth SuperGap.Edge SuperGap.And2
set_option linter.unusedSectionVars false

lemma st_cases {m P Q : ℕ} (K : Bool → Fin m → Fin P) (g : Fin Q → Option (Fin m)) (x : V Q P) : st K g x = 0 ∨ st K g x = 1 := by
  unfold st; split_ifs <;> simp

/-- Every number of the input vector is zero or a copy of a number of the state. -/
lemma enc_copy {m P Q κ : ℕ} (K : Bool → Fin m → Fin P) (h : H Q P κ) :
    (∀ g : Fin Q → Option (Fin m), enc K g h = 0) ∨ ∃ x, ∀ g : Fin Q → Option (Fin m), enc K g h = st K g x := by
  by_cases hc : h.2.1.1 = ∅ ∧ h.2.1.2.1.val = 0 ∧ h.2.1.2.2 = false ∧ h.2.2 = 0
  · exact .inr ⟨h.1, fun g => if_pos hc⟩
  · exact .inl fun g => if_neg hc

/-- How the state is read. -/
lemma st_read {m P Q : ℕ} {K : Bool → Fin m → Fin P} (hK : ∀ j k, (∀ b, K b j = K b k) → j = k) (g : Fin Q → Option (Fin m)) (j : Fin m) :
    j ∈ active g ↔ ∃ s, ∀ b, st K g (s, b, K b j) = 1 := by
  rw [mem_active]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, fun b => by simp [st, hs]⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h : ∀ b, (g s).map (K b) = some (K b j) := fun b => by
      by_contra hn
      have h0 := hs b
      unfold st at h0; rw [if_neg hn] at h0; exact absurd h0 (by norm_num)
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp (h true)
    rw [hk]; congr 1
    exact hK _ _ fun b => by have := h b; rw [hk] at this; exact Option.some.inj this

/-- Union bound for independent choices. -/
lemma union_pi {G : Type*} [Fintype G] [DecidableEq G] {T : ℕ} (B : Fin T → Finset G) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ t, c * ((B t).card : ℝ) ≤ Fintype.card G) :
    c * ((univ.filter fun π : Fin T → G => ∃ t, π t ∈ B t).card : ℝ) ≤ T * (Fintype.card G : ℝ) ^ T := by
  classical
  have h1 : (univ.filter fun π : Fin T → G => ∃ t, π t ∈ B t) ⊆ univ.biUnion fun t => Fintype.piFinset fun s => if s = t then B t else univ := by
    intro π hπ
    obtain ⟨t, ht⟩ := (mem_filter.mp hπ).2
    refine mem_biUnion.mpr ⟨t, mem_univ _, Fintype.mem_piFinset.mpr fun s => ?_⟩
    by_cases hs : s = t
    · subst hs; simpa using ht
    · simp [hs]
  have h2 : ∀ t, c * ((Fintype.piFinset fun s => if s = t then B t else univ).card : ℝ) ≤ (Fintype.card G : ℝ) ^ T := by
    intro t
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ t)]
    have e : ∏ s ∈ univ.erase t, (if s = t then B t else univ).card = Fintype.card G ^ (T - 1) := by
      rw [prod_congr rfl fun s hs => by rw [if_neg (ne_of_mem_erase hs), card_univ], prod_const, card_erase_of_mem (mem_univ t), card_univ, Fintype.card_fin]
    rw [e, if_pos rfl]; push_cast
    have hT : T = (T - 1) + 1 := by have := t.isLt; omega
    calc _ = (c * ((B t).card : ℝ)) * (Fintype.card G : ℝ) ^ (T - 1) := by ring
      _ ≤ Fintype.card G * (Fintype.card G : ℝ) ^ (T - 1) := by gcongr; exact h t
      _ = _ := by conv_rhs => rw [hT, pow_succ]
                  ring
  calc _ ≤ c * ((∑ t, (Fintype.piFinset fun s => if s = t then B t else univ).card : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        exact_mod_cast (card_le_card h1).trans card_biUnion_le
    _ ≤ ∑ _t : Fin T, (Fintype.card G : ℝ) ^ T := by push_cast; rw [mul_sum]; exact sum_le_sum fun t _ => h2 t
    _ = _ := by simp

/-- The format, in one place: keys, input vector, fixed linear map. -/
structure Format (m Q P n : ℕ) where
  /-- the two keys of a feature -/
  K : Bool → Fin m → Fin P
  /-- the input vector of the network -/
  E : (Fin Q → Option (Fin m)) → Fin n → ℤ
  /-- the linear map that is applied after the last layer -/
  R : Fin Q × Bool × Fin P → Fin n → ℤ

/-- The network `N` applies the layers `Ls` to every set of features that fits. -/
def Format.Runs {m Q P n D r : ℕ} (f : Format m Q P n) (v : ℕ) (Ls : List (Layer (Fin m) r)) (N : Net D n) : Prop :=
  ∀ g : Fin Q → Option (Fin m), Distinct g → Fits v Ls (active g) → ∃ g' : Fin Q → Option (Fin m), Distinct g' ∧
    active g' = run Ls (active g) ∧ ∀ x, ∑ i, f.R x i * N.eval (f.E g) i = st f.K g' x

/-- What holds for the format whatever the layers are. -/
structure Format.Ok {m Q P n : ℕ} (f : Format m Q P n) : Prop where
  read : ∀ (g : Fin Q → Option (Fin m)) j, j ∈ active g ↔ ∃ s, ∀ b, st f.K g (s, b, f.K b j) = 1
  start : ∀ (g : Fin Q → Option (Fin m)) x, ∑ i, f.R x i * f.E g i = st f.K g x
  small : ∀ x i, |f.R x i| ≤ 2
  /-- every input number is constantly zero or a copy of one number of the state, so the input holds nothing else -/
  copy : ∀ i, (∀ g : Fin Q → Option (Fin m), f.E g i = 0) ∨ ∃ x, ∀ g : Fin Q → Option (Fin m), f.E g i = st f.K g x

theorem format_exists (r F v m : ℕ) (hF : 1 ≤ F) (hv : 1 ≤ v) (hm : 0 < m) : ∃ (P n : ℕ) (f : Format m (v ^ (r + 1)) P n),
    0 < P ∧ P ^ 2 ≤ 2 * m ∧ m ≤ P ^ 2 ∧ n = 60 * (v ^ (r + 1) * 2 ^ v ^ (r + 1)) * F * P ∧ f.Ok ∧
    (∀ j k, (∀ b, f.K b j = f.K b k) → j = k) ∧
    ∀ Ls : List (Layer (Fin m) (r + 1)), (∀ L ∈ Ls, Good f.K (5 * F) L) →
      ∃ N : Net Ls.length n, (∀ i, |N i| ≤ (v ^ (r + 1) + 6) * (2 * m) ^ (r + 1)) ∧ f.Runs v Ls N := by
  obtain ⟨P, hP, h1, h2, K, hK⟩ := exists_keys m hm
  have hc : Fintype.card (H (v ^ (r + 1)) P (5 * F)) = 60 * (v ^ (r + 1) * 2 ^ v ^ (r + 1)) * F * P := by rw [card_H]; ring
  let e : H (v ^ (r + 1)) P (5 * F) ≃ Fin (60 * (v ^ (r + 1) * 2 ^ v ^ (r + 1)) * F * P) := Fintype.equivFinOfCardEq hc
  refine ⟨P, _, ⟨K, fun g i => enc K g (e.symm i), fun x i => rd x (e.symm i)⟩, hP, h1, h2, rfl, ⟨?_, ?_, ?_, ?_⟩, hK, ?_⟩
  · exact fun g j => st_read hK g j
  · intro g x; rw [← rd_enc (κ := 5 * F) (by omega) K g x, ← Equiv.sum_comp e]; simp
  · exact fun x i => rd_abs _ _
  · exact fun i => enc_copy K (e.symm i)
  · intro Ls hLs
    obtain ⟨N, hN, h⟩ := good_stack (κ := 5 * F) (by omega) (Nat.le_self_pow (by omega) v) hK finFunctionFinEquiv.symm e Ls.length Ls rfl hLs
    refine ⟨N, fun i => (hN i).trans ?_, h⟩
    push_cast
    have : ((P : ℤ) ^ 2) ^ (r + 1) ≤ (2 * m) ^ (r + 1) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) _
    exact mul_le_mul_of_nonneg_left this (by positivity)

lemma runs_cast {m Q P n D D' v r : ℕ} (h : D = D') {f : Format m Q P n} {l : List (Layer (Fin m) r)} {W : ℤ} :
    (∃ N : Net D n, (∀ i, |N i| ≤ W) ∧ f.Runs v l N) → ∃ N : Net D' n, (∀ i, |N i| ≤ W) ∧ f.Runs v l N := by subst h; exact id

open Classical in
/-- **Theorem K.** For all but a fraction `T / (5 m)` of the relabellings, a stack of `T` layers of AND gates runs on `T` layers of
`n = O(√m)` ReLU units, followed by a fixed linear map. -/
theorem one_hidden (r F v T m : ℕ) (hF : 1 ≤ F) (hv : 1 ≤ v) (hm : 0 < m) : ∃ (P n : ℕ) (f : Format m (v ^ (r + 1)) P n),
    P ^ 2 ≤ 2 * m ∧ n = 60 * (v ^ (r + 1) * 2 ^ v ^ (r + 1)) * F * P ∧ f.Ok ∧
    ∀ L : Fin T → Layer (Fin m) (r + 1), (∀ t, Fan F (L t)) →
      5 * (m : ℝ) * ((univ.filter fun π : Fin T → Equiv.Perm (Fin m) => ¬ ∃ N : Net T n,
        (∀ i, |N i| ≤ (v ^ (r + 1) + 6) * (2 * m) ^ (r + 1)) ∧ f.Runs v (List.ofFn fun t => rel (π t) (L t)) N).card : ℝ) ≤
      T * (m.factorial : ℝ) ^ T := by
  classical
  obtain ⟨P, n, f, hP, h1, h2, hn, hok, hK, h⟩ := format_exists r F v m hF hv hm
  refine ⟨P, n, f, h1, hn, hok, fun L hL => ?_⟩
  have hu := union_pi (fun t => univ.filter fun π : Equiv.Perm (Fin m) => ¬ (∀ p : Bool × Fin P, ∀ A : Finset (Bool × Fin P),
      ((rel π (L t)).dom.filter fun k => f.K p.1 k = p.2 ∧ ∀ b, (b, f.K b ((rel π (L t)).S k 0)) ∈ A).card ≤ 5 * F * A.card)) (5 * (m : ℝ))
      (by positivity) fun t => by rw [Fintype.card_perm, Fintype.card_fin]; exact good_rel hK hP h1 h2 hF (L t) (hL t)
  rw [Fintype.card_perm, Fintype.card_fin] at hu
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun π hπ => ?_)) (by positivity)) hu
  rw [mem_filter] at hπ ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hno
  refine hπ.2 ?_
  have hg : ∀ M ∈ List.ofFn fun t => rel (π t) (L t), Good f.K (5 * F) M := by
    intro M hM
    obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hM
    by_contra hb
    exact hno ⟨t, mem_filter.mpr ⟨mem_univ _, fun h' => hb fun p A => by convert h' p A⟩⟩
  obtain ⟨N, hN⟩ := h _ hg
  have hl : (List.ofFn fun t => rel (π t) (L t)).length = T := List.length_ofFn
  exact runs_cast hl ⟨N, hN⟩

/-! ## Reshufflings of the features -/

/-- The layer that copies feature `j`. -/
def idL (m : ℕ) : Layer (Fin m) 1 := ⟨univ, fun k _ => k, fun _ _ _ _ h => congrFun h 0⟩

lemma gate_perm {m : ℕ} (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) : gate (rel π (idL m)) A = A.map π.toEmbedding := by
  rw [gate_rel]; congr 1; ext k; simp [gate, idL]

lemma run_perm {m : ℕ} (l : List (Equiv.Perm (Fin m))) (A : Finset (Fin m)) :
    run (l.map fun π => rel π (idL m)) A = l.foldl (fun B π => B.map π.toEmbedding) A := by
  induction l generalizing A with
  | nil => rfl
  | cons π l ih => simp only [List.map_cons, run, gate_perm, List.foldl_cons, ih]

lemma fits_perm {m v : ℕ} (l : List (Equiv.Perm (Fin m))) (A : Finset (Fin m)) (h : A.card ≤ v) : Fits v (l.map fun π => rel π (idL m)) A := by
  induction l generalizing A with
  | nil => exact h
  | cons π l ih => exact ⟨h, ih _ (by rw [gate_perm, card_map]; exact h)⟩

/-- The network applies the permutations `l`, one after the other, to every set of at most `v` features. -/
def Format.Moves {m Q P n D : ℕ} (f : Format m Q P n) (v : ℕ) (l : List (Equiv.Perm (Fin m))) (N : Net D n) : Prop :=
  ∀ g : Fin Q → Option (Fin m), Distinct g → (active g).card ≤ v → ∃ g' : Fin Q → Option (Fin m), Distinct g' ∧
    active g' = l.foldl (fun B π => B.map π.toEmbedding) (active g) ∧ ∀ x, ∑ i, f.R x i * N.eval (f.E g) i = st f.K g' x

lemma moves_cast {m Q P n D D' v : ℕ} (h : D = D') {f : Format m Q P n} {l : List (Equiv.Perm (Fin m))} {W : ℤ} :
    (∃ N : Net D n, (∀ i, |N i| ≤ W) ∧ f.Moves v l N) → ∃ N : Net D' n, (∀ i, |N i| ≤ W) ∧ f.Moves v l N := by subst h; exact id

lemma moves_of_runs {m Q P n D v : ℕ} {f : Format m Q P n} {l : List (Equiv.Perm (Fin m))} {N : Net D n}
    (h : f.Runs v (l.map fun π => rel π (idL m)) N) : f.Moves v l N := by
  intro g hg hv
  obtain ⟨g', a, b, c⟩ := h g hg (fits_perm l _ hv)
  exact ⟨g', a, by rw [b, run_perm], c⟩

open Classical in
/-- **Theorem K for reshufflings.** One format of width `n = O(√m)` such that
* all but a fraction `T / (5 m)` of the lists of `T` permutations run on `T` layers of ReLU units, followed by the fixed linear map;
* every list of `T` permutations runs on `2 T` layers. -/
theorem one_hidden_perm (v T m : ℕ) (hv : 1 ≤ v) (hm : 0 < m) : ∃ (P n : ℕ) (f : Format m v P n),
    P ^ 2 ≤ 2 * m ∧ n = 60 * (v * 2 ^ v) * P ∧ f.Ok ∧
    (5 * (m : ℝ) * ((univ.filter fun π : Fin T → Equiv.Perm (Fin m) => ¬ ∃ N : Net T n,
        (∀ i, |N i| ≤ (v + 6) * (2 * m)) ∧ f.Moves v (List.ofFn π) N).card : ℝ) ≤ T * (m.factorial : ℝ) ^ T) ∧
    ∀ π : Fin T → Equiv.Perm (Fin m), ∃ (N : Net (2 * T) n), (∀ i, |N i| ≤ (v + 6) * (2 * m)) ∧ f.Moves v (List.ofFn π) N := by
  classical
  have hfan : Fan 1 (idL m) := fun j => by
    refine (card_le_card (t := {j}) fun k hk => ?_).trans (by simp)
    simpa [idL] using (mem_filter.mp hk).2
  have key : ∃ (P n : ℕ) (f : Format m (v ^ (0 + 1)) P n), P ^ 2 ≤ 2 * m ∧ n = 60 * (v ^ (0 + 1) * 2 ^ v ^ (0 + 1)) * P ∧ f.Ok ∧
      (5 * (m : ℝ) * ((univ.filter fun π : Fin T → Equiv.Perm (Fin m) => ¬ ∃ N : Net T n,
        (∀ i, |N i| ≤ (v + 6) * (2 * m)) ∧ f.Moves v (List.ofFn π) N).card : ℝ) ≤ T * (m.factorial : ℝ) ^ T) ∧
      ∀ π : Fin T → Equiv.Perm (Fin m), ∃ (N : Net (2 * T) n), (∀ i, |N i| ≤ (v + 6) * (2 * m)) ∧ f.Moves v (List.ofFn π) N := by
    obtain ⟨P, n, f, hP, h1, h2, hn, hok, hK, h⟩ := format_exists 0 1 v m le_rfl hv hm
    set B : Finset (Equiv.Perm (Fin m)) := univ.filter fun π => ¬ (∀ p : Bool × Fin P, ∀ A : Finset (Bool × Fin P),
      ((rel π (idL m)).dom.filter fun k => f.K p.1 k = p.2 ∧ ∀ b, (b, f.K b ((rel π (idL m)).S k 0)) ∈ A).card ≤ 5 * 1 * A.card) with hB
    have hb : 5 * (m : ℝ) * (B.card : ℝ) ≤ m.factorial := good_rel hK hP h1 h2 le_rfl (idL m) hfan
    have good : ∀ l : List (Equiv.Perm (Fin m)), (∀ π ∈ l, π ∉ B) →
        ∃ N : Net l.length n, (∀ i, |N i| ≤ (v + 6) * (2 * m)) ∧ f.Moves v l N := by
      intro l hl
      obtain ⟨N, hN, hr⟩ := h (l.map fun π => rel π (idL m)) (by
        intro M hM
        obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hM
        have := hl π hπ
        rw [hB, mem_filter, not_and, not_not] at this
        intro p A
        convert this (mem_univ _) p A)
      have hl' : (l.map fun π => rel π (idL m)).length = l.length := List.length_map _
      have : ∃ N : Net (l.map fun π => rel π (idL m)).length n, (∀ i, |N i| ≤ (v + 6) * (2 * m)) ∧ f.Moves v l N :=
        ⟨N, by simpa using hN, moves_of_runs hr⟩
      exact moves_cast hl' this
    refine ⟨P, n, f, h1, by rw [hn]; ring, hok, ?_, ?_⟩
    · have hu := union_pi (T := T) (fun _ => B) (5 * (m : ℝ)) (by positivity) fun t => by rw [Fintype.card_perm, Fintype.card_fin]; exact hb
      rw [Fintype.card_perm, Fintype.card_fin] at hu
      refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun π hπ => ?_)) (by positivity)) hu
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      by_contra hno
      push Not at hno
      refine hπ.2 ?_
      have := good (List.ofFn π) fun σ hσ => by obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hσ; exact hno t
      exact moves_cast List.length_ofFn this
    · have hB2 : 2 * B.card < m.factorial := by
        have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
        have : 5 * (B.card : ℝ) ≤ m.factorial := le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) B.card]) hb
        have : 2 * (B.card : ℝ) < m.factorial := by linarith [Nat.cast_nonneg (α := ℝ) B.card]
        exact_mod_cast this
      have split : ∀ σ : Equiv.Perm (Fin m), ∃ α β, α ∉ B ∧ β ∉ B ∧ α.trans β = σ := by
        intro σ
        have : ((B ∪ B.image fun β => σ.trans β.symm)).card < (univ : Finset (Equiv.Perm (Fin m))).card := by
          rw [card_univ, Fintype.card_perm, Fintype.card_fin]
          have h3 := card_union_le B (B.image fun β => σ.trans β.symm)
          have h4 : (B.image fun β => σ.trans β.symm).card ≤ B.card := card_image_le
          omega
        obtain ⟨α, -, hα⟩ := exists_mem_notMem_of_card_lt_card this
        rw [mem_union, not_or] at hα
        refine ⟨α, α.symm.trans σ, hα.1, fun hβ => hα.2 (mem_image.mpr ⟨_, hβ, ?_⟩), ?_⟩
        · ext x; simp
        · ext x; simp
      choose α β h3 h4 h5 using split
      have fold : ∀ (l : List (Equiv.Perm (Fin m))) (A : Finset (Fin m)),
          (l.flatMap fun σ => [α σ, β σ]).foldl (fun B π => B.map π.toEmbedding) A = l.foldl (fun B π => B.map π.toEmbedding) A := by
        intro l
        induction l with
        | nil => intro A; rfl
        | cons σ l ih =>
          intro A
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons, ih, map_map]
          congr 2
          conv_rhs => rw [← h5 σ]
          rfl
      have len : ∀ l : List (Equiv.Perm (Fin m)), (l.flatMap fun σ => [α σ, β σ]).length = 2 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons σ l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; ring
      intro π
      obtain ⟨N, hN, hm'⟩ := good ((List.ofFn π).flatMap fun σ => [α σ, β σ]) (by
        intro τ hτ
        obtain ⟨σ, -, hσ⟩ := List.mem_flatMap.mp hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with rfl | rfl
        · exact h3 σ
        · exact h4 σ)
      have hl : ((List.ofFn π).flatMap fun σ => [α σ, β σ]).length = 2 * T := by rw [len, List.length_ofFn]
      have : ∃ N : Net ((List.ofFn π).flatMap fun σ => [α σ, β σ]).length n, (∀ i, |N i| ≤ (v + 6) * (2 * m)) ∧ f.Moves v (List.ofFn π) N :=
        ⟨N, hN, fun g hg hv' => by obtain ⟨g', a, b, c⟩ := hm' g hg hv'; exact ⟨g', a, by rw [b, fold], c⟩⟩
      exact moves_cast hl this
  have e : v ^ (0 + 1) = v := by simp
  rw [e] at key; exact key

/-- The number of bits of such a network: `O(log m)` for each of its `T n (n + 1)` parameters. -/
theorem size_le {T n W : ℕ} (hW : 1 ≤ W) (N : Net T n) (h : ∀ i, |N i| ≤ W) : N.size ≤ T * (n * (n + 1)) * (3 + 2 * Nat.log 2 W) := by
  calc N.size ≤ ∑ _e : Fin T × Fin n × Option (Fin n), (3 + 2 * Nat.log 2 W) := sum_le_sum fun e _ => cost_le hW (h e)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; simp [Fintype.card_prod]
end SuperGap.Res
