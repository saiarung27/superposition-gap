import SuperGap.AndUpper
/-!
# Theorem J: stacks of AND layers with two layers per step
-/
open Finset
namespace SuperGap.And2
open SuperGap.Depth SuperGap.Edge
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {Q m r F v : ℕ}

/-- The active features of a slot assignment. -/
def active (g : Fin Q → Option (Fin m)) : Finset (Fin m) := univ.filter fun j => ∃ P, g P = some j

lemma mem_active {g : Fin Q → Option (Fin m)} {j : Fin m} : j ∈ active g ↔ ∃ P, g P = some j := by simp [active]

/-- Every feature is the first input of at most `F` gates of the layer. -/
def Fan (F : ℕ) (L : Layer (Fin m) (r + 1)) : Prop := ∀ j, (L.dom.filter fun k => L.S k 0 = j).card ≤ F

lemma card_occ {g : Fin Q → Option (Fin m)} (hg : Distinct g) : (occ g).card = (active g).card := by
  classical
  refine card_bij (fun P hP => (g P).get (by simpa [occ] using hP)) ?_ ?_ ?_
  · intro P hP; exact mem_active.mpr ⟨P, by simp⟩
  · intro P hP P' hP' h
    exact hg P P' ((g P).get (by simpa [occ] using hP)) (by simp) (by rw [h]; simp)
  · intro j hj
    obtain ⟨P, hP⟩ := mem_active.mp hj
    exact ⟨P, by simp [occ, hP], by simp [hP]⟩

/-- A list of a small set. -/
lemma exists_list {α : Type*} [DecidableEq α] (B : Finset α) (h : B.card ≤ F) : ∃ f : Fin F → Option α,
    (∀ k, k ∈ B ↔ ∃ c, f c = some k) ∧ ∀ c c' k, f c = some k → f c' = some k → c = c' := by
  refine ⟨fun c => if h : c.val < B.card then some (B.equivFin.symm ⟨c, h⟩).val else none, fun k => ⟨fun hk => ?_, ?_⟩, ?_⟩
  · refine ⟨⟨(B.equivFin ⟨k, hk⟩).val, (B.equivFin ⟨k, hk⟩).isLt.trans_le h⟩, ?_⟩
    simp
  · rintro ⟨c, hc⟩
    by_cases h' : c.val < B.card
    · simp only [h', dite_true, Option.some.injEq] at hc; rw [← hc]; exact (B.equivFin.symm ⟨c, h'⟩).2
    · simp [h'] at hc
  · intro c c' k h1 h2
    by_cases a : c.val < B.card
    · by_cases b : c'.val < B.card
      · simp only [a, b, dite_true, Option.some.injEq] at h1 h2
        have := B.equivFin.symm.injective (Subtype.ext (h1.trans h2.symm))
        simpa [Fin.ext_iff] using this
      · simp [b] at h2
    · simp [a] at h1

/-- The table of a layer. -/
lemma exists_G (L : Layer (Fin m) (r + 1)) (hF : Fan F L) : ∃ G : Fin F → Fin m → Option (Fin m × (Fin r → Fin m)),
    (∀ c j k, G c j = some k → k.1 ∈ L.dom ∧ L.S k.1 0 = j ∧ ∀ i : Fin r, L.S k.1 i.succ = k.2 i) ∧
    (∀ k ∈ L.dom, ∃ c, G c (L.S k 0) = some (k, fun i => L.S k i.succ)) ∧
    ∀ c c' j k k', G c j = some k → G c' j = some k' → k.1 = k'.1 → c = c' := by
  choose f hf hf' using fun j => exists_list (L.dom.filter fun k => L.S k 0 = j) (hF j)
  refine ⟨fun c j => (f j c).map fun k => (k, fun i => L.S k i.succ), ?_, ?_, ?_⟩
  · intro c j k hk
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hk
    have := mem_filter.mp ((hf j a).mpr ⟨c, ha⟩)
    exact ⟨this.1, this.2, fun i => rfl⟩
  · intro k hk
    obtain ⟨c, hc⟩ := (hf (L.S k 0) k).mp (mem_filter.mpr ⟨hk, rfl⟩)
    exact ⟨c, by simp only [hc, Option.map_some]⟩
  · intro c c' j k k' h1 h2 h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h2
    simp only at h; rw [← h] at hb
    exact hf' j c c' a ha hb

/-- An enumeration of every small pattern. -/
lemma exists_rk (hvQ : v ≤ Q) : ∃ rk : Finset (Fin Q) → Fin v → Fin Q,
    ∀ o : Finset (Fin Q), o.card ≤ v → Function.Injective (rk o) ∧ ∀ P ∈ o, ∃ t, rk o t = P := by
  classical
  have : ∀ o : Finset (Fin Q), ∃ f : Fin v → Fin Q, o.card ≤ v → Function.Injective f ∧ ∀ P ∈ o, ∃ t, f t = P := by
    intro o
    by_cases h : o.card ≤ v
    · obtain ⟨X, hX, -, hc⟩ := exists_subsuperset_card_eq (subset_univ o) h (by simpa using hvQ)
      let e := X.equivFinOfCardEq hc
      refine ⟨fun t => (e.symm t).val, fun _ => ⟨fun a b hab => e.symm.injective (Subtype.ext hab), fun P hP => ?_⟩⟩
      exact ⟨e ⟨P, hX hP⟩, by simp⟩
    · exact ⟨fun t => ⟨t.val, t.isLt.trans_le hvQ⟩, fun h' => absurd h' h⟩
  choose rk h using this
  exact ⟨rk, h⟩

/-- What the output slots hold: exactly the active gates, each in one slot. -/
lemma out_spec {sl : Fin Q ≃ (Fin (r + 1) → Fin v) × Fin F} {rk : Finset (Fin Q) → Fin v → Fin Q}
    (hrk : ∀ o : Finset (Fin Q), o.card ≤ v → Function.Injective (rk o) ∧ ∀ P ∈ o, ∃ t, rk o t = P)
    {L : Layer (Fin m) (r + 1)} {G : Fin F → Fin m → Option (Fin m × (Fin r → Fin m))}
    (h1 : ∀ c j k, G c j = some k → k.1 ∈ L.dom ∧ L.S k.1 0 = j ∧ ∀ i : Fin r, L.S k.1 i.succ = k.2 i)
    (h2 : ∀ k ∈ L.dom, ∃ c, G c (L.S k 0) = some (k, fun i => L.S k i.succ))
    (h3 : ∀ c c' j k k', G c j = some k → G c' j = some k' → k.1 = k'.1 → c = c')
    {g : Fin Q → Option (Fin m)} (hg : Distinct g) (hv : (active g).card ≤ v) :
    Distinct (out sl rk G g) ∧ active (out sl rk G g) = gate L (active g) := by
  obtain ⟨hr1, hr2⟩ := hrk (occ g) (by rw [card_occ hg]; exact hv)
  have key : ∀ σ k, out sl rk G g σ = some k → (∀ i, g (rk (occ g) ((sl σ).1 i)) = some (L.S k i)) ∧
      k ∈ L.dom ∧ ∃ k', k'.1 = k ∧ G (sl σ).2 (L.S k 0) = some k' := by
    intro σ k h
    unfold out at h
    obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', hk', h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    obtain ⟨a, b, c⟩ := h1 _ _ _ hk'
    refine ⟨fun i => ?_, a, k', rfl, by rw [b]; exact hk'⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [b]; exact hj
    · rw [c]; exact hall i
  constructor
  · intro σ σ' k hσ hσ'
    obtain ⟨a, -, k1, e1, b⟩ := key σ k hσ
    obtain ⟨a', -, k2, e2, b'⟩ := key σ' k hσ'
    apply sl.injective
    refine Prod.ext (funext fun i => hr1 (hg _ _ _ (a i) (a' i))) (h3 _ _ _ _ _ b b' (e1.trans e2.symm))
  · ext k
    simp only [mem_active, gate, mem_filter]
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨a, b, -⟩ := key σ k hσ
      exact ⟨b, fun i => ⟨_, a i⟩⟩
    · rintro ⟨hk, hS⟩
      choose P hP using hS
      choose t ht using fun i => hr2 (P i) (by simp [occ, hP i])
      obtain ⟨c, hc⟩ := h2 k hk
      refine ⟨sl.symm (t, c), ?_⟩
      unfold out src
      simp only [Equiv.apply_symm_apply, ht, hP, Option.bind_some, hc, implies_true, if_true]

section state
variable {s D l q : ℕ} {dig : Fin m → Fin (s + 2) → Fin D}

lemma sta_dig (r' : Fin Q) (t : Fin (s + 2)) (z : Fin D) (g : Fin Q → Option (Fin m)) :
    sta dig (r', (.inl (t, z) : Co s D l)) g = st dig (r', t, z) g := by
  unfold sta st; cases g r' <;> simp [val]

lemma sta_injective (hinj : ∀ j k, dig j 0 = dig k 0 → dig j 1 = dig k 1 → j = k) {g g' : Fin Q → Option (Fin m)}
    (h : ∀ x : Fin Q × Co s D l, sta dig x g = sta dig x g') : g = g' :=
  st_injective hinj fun x => by have := h (x.1, .inl x.2); rwa [sta_dig, sta_dig] at this
end state

/-- Every small set of features has a slot assignment. -/
lemma exists_slots (hvQ : v ≤ Q) (A : Finset (Fin m)) (hA : A.card ≤ v) :
    ∃ g : Fin Q → Option (Fin m), Distinct g ∧ active g = A := by
  obtain ⟨f, h1, h2⟩ := exists_list A (hA.trans hvQ)
  exact ⟨f, fun P P' j a b => h2 P P' j a b, by ext j; rw [mem_active, h1]⟩

/-- **Stacks of AND layers, two network layers for each.** The code `c` supports them on `n` neurons if there are a state `S g` for
slot assignments `g` that determines `g`, and a fixed linear map (each output adds neurons `rd` with weight `w`), such that
* every set of at most `v` features has a slot assignment, and the threshold rule for `c` reads every such state correctly;
* for every list of layers of AND gates of fan-in `r + 1` in which no feature is the first input of more than `F` gates of a layer, one
  network with two layers for each applies them all, whenever at most `v` features are active at every stage. -/
def AndStacks2 {m d : ℕ} (v s r F n : ℕ) (c : Fin m → Fin d → Bool) : Prop :=
  ∃ (Q w : ℕ) (S : (Fin Q → Option (Fin m)) → Fin n → ℤ) (rd : Fin Q → Fin s → Fin d → Fin n),
    Function.Injective S ∧
    (∀ A : Finset (Fin m), A.card ≤ v → ∃ g : Fin Q → Option (Fin m), Distinct g ∧ active g = A) ∧
    (∀ g, Distinct g → (active g).card ≤ v → ∀ j, thr (fun i => w * ∑ P, ∑ t, S g (rd P t i)) (c j) ↔ j ∈ active g) ∧
    ∀ Ls : List (Layer (Fin m) (r + 1)), (∀ L ∈ Ls, Fan F L) →
      ∃ N : Net (2 * Ls.length) n, N.Small ∧ N.size ≤ 2 * Ls.length * (12 * n ^ 2) ∧
        ∀ g, Distinct g → Fits v Ls (active g) →
          ∃ g', Distinct g' ∧ active g' = run Ls (active g) ∧ N.eval (S g) = S g' ∧
            ∀ j, thr (fun i => w * ∑ P, ∑ t, N.eval (S g) (rd P t i)) (c j) ↔ j ∈ run Ls (active g)

/-- The number of slots, and the constant of the width. -/
def slots (v r F : ℕ) : ℕ := v ^ (r + 1) * F
def cAnd (v s r F : ℕ) : ℕ := 28 * (2 * (slots v r F * 2 ^ slots v r F * (2 * (s + 2) * (r + 1) + 1))) + 24

/-- The construction for one set of positions `E` that is read correctly. -/
lemma build {m : ℕ} (hm : 2 ≤ m) (v s r F : ℕ) (hv : 1 ≤ v) (hF : 1 ≤ F) : ∃ n : ℕ,
    (n : ℝ) ≤ (cAnd v s r F : ℕ) * √(m * Real.logb 2 m) ∧
    ∀ d : ℕ, (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) → ∀ (c : Fin m → Fin d → Bool) (w : ℕ) (E : Fin m → Fin s ↪ Fin d),
      (∀ A : Finset (Fin m), A.card ≤ v → ∀ j, thr (SuperGap.rep E w A) (c j) ↔ j ∈ A) → AndStacks2 v s r F n c := by
  set Q := slots v r F with hQdef
  have hQv : v ≤ Q := by
    calc v = v ^ 1 * 1 := by simp
      _ ≤ v ^ (r + 1) * F := Nat.mul_le_mul (Nat.pow_le_pow_right hv (by omega)) hF
  set u := 2 * (s + 2) * (r + 1) + 1 with hu
  set K := 2 * (Q * 2 ^ Q * u) with hK
  obtain ⟨D, q, l, n, hqD, hD, hln, hmD, hq, hdD, k1, k2, hn⟩ := sizes hm K
  refine ⟨n, hn, fun d hd c w E hread => ?_⟩
  have hd' := hdD d hd
  have hl : 0 < l := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · have h1 : D ≤ 1 := by simpa using hD
      have : D * q ≤ 1 * 1 := Nat.mul_le_mul h1 (hqD.trans h1)
      omega
    · exact h
  have hD0 : 0 < D := hq.trans_le hqD
  have h2Q : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
  have hQn : Q + 1 ≤ n := by
    have a : Q * 1 * 1 ≤ Q * 2 ^ Q * u := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2Q) (by omega)
    have b : K * 1 ≤ K * D := Nat.mul_le_mul_left _ hD0
    omega
  obtain ⟨sl⟩ : Nonempty (Fin Q ≃ (Fin (r + 1) → Fin v) × Fin F) :=
    ⟨Fintype.equivOfCardEq (by simp [hQdef, slots])⟩
  obtain ⟨rk, hrk⟩ := exists_rk hQv
  have cV : Fintype.card (Fin Q × Co s D l) ≤ n := by
    have e : Fintype.card (Fin Q × Co s D l) = Q * ((s + 2) * D + ((s + 2) * l * 2 + 1)) := by simp
    rw [e]
    have a : Q * (s + 2) ≤ Q * 2 ^ Q * u := by
      calc Q * (s + 2) = Q * 1 * (s + 2) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2Q) (by rw [hu]; nlinarith [Nat.zero_le (s * r)])
    have b : Q * (2 * (s + 2)) ≤ Q * 2 ^ Q * u := by
      calc Q * (2 * (s + 2)) = Q * 1 * (2 * (s + 2)) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2Q) (by rw [hu]; nlinarith [Nat.zero_le (s * r)])
    have c1 : Q * (s + 2) * D ≤ Q * 2 ^ Q * u * D := Nat.mul_le_mul_right _ a
    have c2 : Q * (2 * (s + 2)) * (l + 1) ≤ Q * 2 ^ Q * u * ((l + 1) * q) :=
      Nat.mul_le_mul b (Nat.le_mul_of_pos_right _ hq)
    have c3 : Q * ((s + 2) * D + ((s + 2) * l * 2 + 1)) ≤ Q * (s + 2) * D + Q * (2 * (s + 2)) * (l + 1) := by
      nlinarith [Nat.zero_le (Q * s), Nat.zero_le Q]
    have d1 : 2 * (Q * 2 ^ Q * u * D) ≤ n := by rw [hK] at k1; linarith
    have d2 : 2 * (Q * 2 ^ Q * u * ((l + 1) * q)) ≤ n := by rw [hK] at k2; linarith
    omega
  have cY : Fintype.card (Mi Q s l q r) ≤ n := by
    have e : Fintype.card (Mi Q s l q r) = Q * (2 ^ Q * (q * (1 + ((s + 2) * l * 2 + r * ((s + 2) * l * 2))))) := by
      simp
    rw [e]
    have a : 1 + ((s + 2) * l * 2 + r * ((s + 2) * l * 2)) ≤ u * (l + 1) := by
      rw [hu]; nlinarith [Nat.zero_le (s * r), Nat.zero_le (l * s), Nat.zero_le (l * r)]
    calc Q * (2 ^ Q * (q * (1 + ((s + 2) * l * 2 + r * ((s + 2) * l * 2))))) ≤ Q * (2 ^ Q * (q * (u * (l + 1)))) := by gcongr
      _ = Q * 2 ^ Q * u * ((l + 1) * q) := by ring
      _ ≤ K * ((l + 1) * q) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := k2
  obtain ⟨e⟩ := emb cV
  obtain ⟨e'⟩ := emb cY
  let dig := digs hq hqD hmD hd' fun j => E j
  have hinj := digs_inj hq hqD hmD hd' fun j => E j
  let S : (Fin Q → Option (Fin m)) → Fin n → ℤ := fun g => pad e fun x => sta dig x g
  have hrd : ∀ g, Distinct g → (fun i => (w : ℤ) * ∑ P, ∑ t : Fin s, S g (e (P, .inl (t.succ.succ, Fin.castLE hd' i))))
      = SuperGap.rep E w (active g) := by
    intro g hg; funext i
    simp only [S, pad_apply, sta_dig]
    exact display hq hqD hmD hd' E w g hg i
  have hR : ∀ g, Distinct g → (active g).card ≤ v →
      ∀ j, thr (fun i => (w : ℤ) * ∑ P, ∑ t : Fin s, S g (e (P, .inl (t.succ.succ, Fin.castLE hd' i)))) (c j) ↔ j ∈ active g := by
    intro g hg hA j; rw [hrd g hg]; exact hread _ hA j
  refine ⟨Q, w, S, fun P t i => e (P, .inl (t.succ.succ, Fin.castLE hd' i)), ?_, fun A hA => exists_slots hQv A hA, hR, ?_⟩
  · intro g g' h
    refine sta_injective (l := l) hinj fun x => ?_
    have := congrFun h (e x)
    simpa only [S, pad_apply] using this
  have hchain : ∀ Ls : List (Layer (Fin m) (r + 1)), (∀ L ∈ Ls, Fan F L) → ∃ N : Net (2 * Ls.length) n, N.Small ∧
      ∀ g, Distinct g → Fits v Ls (active g) → ∃ g', Distinct g' ∧ active g' = run Ls (active g) ∧ N.eval (S g) = S g' := by
    intro Ls
    induction Ls with
    | nil => intro _; exact ⟨fun z => z.1.elim0, fun l => l.elim0, fun g hg _ => ⟨g, hg, rfl, by simp [Net.eval]⟩⟩
    | cons L Ls ih =>
      intro hLs
      obtain ⟨N₂, hN₂, he₂⟩ := ih fun L' h => hLs L' (List.mem_cons_of_mem _ h)
      obtain ⟨G, g1, g2, g3⟩ := exists_G L (hLs L List.mem_cons_self)
      obtain ⟨N₁, hN₁, he₁⟩ := and_step dig sl rk G hinj (digs_one hq hqD hmD hd' _) hqD hD hl hln hQn e e'
      obtain ⟨N, hN, hev⟩ := net_append N₁ hN₁ _ N₂ hN₂
      have hlen : 2 + 2 * Ls.length = 2 * (L :: Ls).length := by simp; ring
      rw [← hlen]
      refine ⟨N, hN, fun g hg hfit => ?_⟩
      obtain ⟨a, b⟩ := out_spec (sl := sl) hrk g1 g2 g3 hg hfit.1
      obtain ⟨g', c1, c2, c3⟩ := he₂ (out sl rk G g) a (by rw [b]; exact hfit.2)
      exact ⟨g', c1, by rw [c2, b]; rfl, by rw [hev]; exact (congrArg N₂.eval (he₁ g)).trans c3⟩
  intro Ls hLs
  obtain ⟨N, hN, he⟩ := hchain Ls hLs
  refine ⟨N, hN, hN.size_le (by omega), fun g hg hfit => ?_⟩
  obtain ⟨g', a, b, c1⟩ := he g hg hfit
  refine ⟨g', a, b, c1, fun j => ?_⟩
  rw [c1, ← b]
  exact hR g' a (by rw [b]; exact hfit.stop) j

/-- **Theorem J.** Stacks of layers of AND gates of fan-in `r + 1`, with two network layers for each layer of gates, on
`O(√(m log m))` neurons with `O(1)` bits per parameter, for the random codes of Theorem E. In each layer a feature may be the first input
of at most `F` gates. -/
theorem and_two_layers (v r F : ℕ) (hv : 1 ≤ v) (hF : 1 ≤ F) (a : ℝ) (ha : 1 < a) : ∃ C s : ℕ, ∀ η > 0, ∃ m₀ : ℕ,
    ∀ m ≥ m₀, ∃ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) ∧
      ∀ d : ℕ, m ≤ d ^ 2 → (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) →
        ∀ p : ℝ, 0 ≤ p → p ≤ 1 → a * Real.log m ≤ p * d → p * d ≤ Real.log m ^ 2 →
          1 - η ≤ Pr p (fun c : Fin m → Fin d → Bool => AndStacks2 v s r F n c) := by
  obtain ⟨C, s, h⟩ := stacking v hv a ha
  refine ⟨cAnd v s r F, s, fun η hη => ?_⟩
  obtain ⟨m₀, h⟩ := h η hη
  refine ⟨max 2 m₀, fun m hm => ?_⟩
  obtain ⟨n₁, -, h⟩ := h m ((le_max_right _ _).trans hm)
  obtain ⟨n, hn, hb⟩ := build ((le_max_left _ _).trans hm) v s r F hv hF
  refine ⟨n, hn, fun d hd1 hd2 p hp0 hp1 hpa hpb => ?_⟩
  obtain ⟨hdn, h⟩ := h d hd1 hd2
  refine (h (Fin.castLEEmb hdn) p hp0 hp1 hpa hpb).trans (Pr_mono hp0 hp1 fun c hc => ?_)
  obtain ⟨w, E, -, hread, -, -⟩ := hc
  exact hb d hd2 c w E hread

end SuperGap.And2
