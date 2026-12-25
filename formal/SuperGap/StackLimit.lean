import SuperGap.StackBlock
open Finset
namespace SuperGap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Stacking, part 4: random codes, widths, and the limit theorem

* `exists_compact`: a code with typical pattern sizes and small pairwise shares has a compact format.
* `widths`: all width conditions of `block` hold with `n = C · N`, `N` near `√(m log m)`.
* `stacking`: for a random code, with probability tending to 1, every permutation is a block of
  depth 24 and width `O(√(m log m))` on the compact format, and any number of blocks can be stacked.
-/

section Prob
variable {d : ℕ} [NeZero d] {κ : Type} [Fintype κ] [DecidableEq κ]
open Classical

lemma exists_compact (c : κ → Fin d → Bool) (o : Fin d) {s v r u w ℓ : ℕ}
    (h1 : ∀ j, ℓ ≤ ones (c j)) (h2 : ∀ j, ones (c j) ≤ u)
    (h3 : ∀ j k, j ≠ k → (spt (c j) ∩ firstS s o (c k)).card ≤ r)
    (hs : s ≤ ℓ) (hi : u ≤ 2 * s * w) (lo : 2 * (v * r * w) < ℓ) (sep : v * r < s) (hw : 1 ≤ w) :
    ∃ E : κ → Fin s ↪ Fin d, Compact c E v r u w := by
  have hc : ∀ j, (firstS s o (c j)).card = s := fun j =>
    le_antisymm (card_firstS_le s o (c j)) (card_firstS_ge s o (c j) (hs.trans (h1 j)))
  let E : κ → Fin s ↪ Fin d := fun j => ((firstS s o (c j)).orderEmbOfFin (hc j)).toEmbedding
  have hE : ∀ j, univ.map (E j) = firstS s o (c j) := fun j => by
    simp only [E]; exact map_orderEmbOfFin_univ _ _
  exact ⟨E, ⟨fun j => by rw [hE]; exact firstS_sub s o (c j), fun j k hjk => by
    rw [hE]; exact h3 j k hjk, h2, hi, fun j => lo.trans_le (h1 j), sep, hw⟩⟩

/-- A random code has the property needed by `exists_compact`, up to three small terms. -/
lemma Pr_compact {p l b : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) (hb : 1 ≤ b)
    (o : Fin d) (s r u ℓ : ℕ) :
    Pr p (fun c : κ → Fin d → Bool => ¬ ((∀ j, ℓ ≤ ones (c j)) ∧ (∀ j, ones (c j) ≤ u) ∧
        ∀ j k, j ≠ k → (spt (c j) ∩ firstS s o (c k)).card ≤ r))
      ≤ Fintype.card κ * (Real.exp (p * d * (l - 1)) / l ^ ℓ)
        + Fintype.card κ * (Real.exp (p * d * (b - 1)) / b ^ (u + 1))
        + (Fintype.card κ * Fintype.card κ : ℕ) * ((s.choose (r + 1) : ℝ) * p ^ (r + 1)) := by
  have e1 : Pr p (fun c : κ → Fin d → Bool => ∃ j ∈ (univ : Finset κ), ones (c j) < ℓ)
      ≤ Fintype.card κ * (Real.exp (p * d * (l - 1)) / l ^ ℓ) := by
    rw [← card_univ (α := κ)]
    refine Pr_ex_le h0 h1 univ (fun j c => ones (c j) < ℓ) _ fun j _ => ?_
    rw [Pr_col p j (fun x => ones x < ℓ)]
    have := tail_lo (δ := Fin d) h0 h1 hl0 hl1 ℓ
    rw [Fintype.card_fin] at this
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) this
    congr 1; split_ifs <;> rfl
  have e2 : Pr p (fun c : κ → Fin d → Bool => ∃ j ∈ (univ : Finset κ), u < ones (c j))
      ≤ Fintype.card κ * (Real.exp (p * d * (b - 1)) / b ^ (u + 1)) := by
    rw [← card_univ (α := κ)]
    refine Pr_ex_le h0 h1 univ (fun j c => u < ones (c j)) _ fun j _ => ?_
    rw [Pr_col p j (fun x => u < ones x)]
    have := tail_hi (δ := Fin d) h0 h1 hb u
    rw [Fintype.card_fin] at this
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) this
    congr 1; split_ifs <;> rfl
  have e3 : Pr p (fun c : κ → Fin d → Bool => ∃ z ∈ (univ : Finset κ).offDiag,
      (firstS s o (c z.2)).card ≤ s ∧ r + 1 ≤ (spt (c z.1) ∩ firstS s o (c z.2)).card)
      ≤ (Fintype.card κ * Fintype.card κ : ℕ) * ((s.choose (r + 1) : ℝ) * p ^ (r + 1)) := by
    refine (Pr_ex_le h0 h1 (univ : Finset κ).offDiag
      (fun z c => (firstS s o (c z.2)).card ≤ s ∧
        r + 1 ≤ (spt (c z.1) ∩ firstS s o (c z.2)).card)
      ((s.choose (r + 1) : ℝ) * p ^ (r + 1)) fun z hz => ?_).trans ?_
    · exact Pr_share h0 h1 z.1 (fun c => firstS s o (c z.2)) (fun c c' h => by
        have := h z.2 (Ne.symm (mem_offDiag.mp hz).2.2)
        simp only [this]) s (r + 1)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [offDiag_card, card_univ]; exact_mod_cast Nat.sub_le _ _
  refine (Pr_mono h0 h1 (Q := fun c => (∃ j ∈ (univ : Finset κ), ones (c j) < ℓ) ∨
    ((∃ j ∈ (univ : Finset κ), u < ones (c j)) ∨ ∃ z ∈ (univ : Finset κ).offDiag,
      (firstS s o (c z.2)).card ≤ s ∧ r + 1 ≤ (spt (c z.1) ∩ firstS s o (c z.2)).card)) ?_).trans ?_
  · intro c hc
    by_contra hn
    simp only [not_or, not_exists, not_and, mem_univ, true_implies, not_lt, Prod.forall] at hn
    obtain ⟨n1, n2, n3⟩ := hn
    refine hc ⟨n1, n2, fun j k hjk => ?_⟩
    have := n3 j k (by simp [hjk]) (card_firstS_le s o (c k)); omega
  · refine (Pr_or h0 h1 _ _).trans ?_
    have := Pr_or h0 h1 (fun c : κ → Fin d → Bool => ∃ j ∈ (univ : Finset κ), u < ones (c j))
      (fun c => ∃ z ∈ (univ : Finset κ).offDiag,
        (firstS s o (c z.2)).card ≤ s ∧ r + 1 ≤ (spt (c z.1) ∩ firstS s o (c z.2)).card)
    linarith
end Prob

/-- The constant in the width of a block. -/
noncomputable def cBlock (v s : ℕ) : ℕ := (Fintype.card (Fin s ↪ Fin (v * s)) + 1) * (400 * (s + 1) * (v * s + 4))

section Widths

set_option maxRecDepth 20000 in
/-- **All width conditions**, for `n = cBlock v s · N`. -/
theorem block_exists {m d s v r u w : ℕ} {c : Fin m → Fin d → Bool} {E : Fin m → Fin s ↪ Fin d}
    (hC : Compact c E v r u w) (hv : 1 ≤ v) {h l N : ℕ} (hN : N = 2 ^ h) (hl2 : 2 ≤ l) (hl : l ≤ N)
    (hll : l ^ 2 ≤ 4 * N) (h1 : 2 ^ l * l ≤ 4 * N ^ 2) (hm : 2 * m ≤ 2 ^ l) (hhl : h + 2 ≤ 3 * l)
    (hd : d ≤ 4 * N) (hw2 : w ^ 2 ≤ N) (e₀ : Fin d ↪ Fin (cBlock v s * N)) (π : Equiv.Perm (Fin m)) :
    Realized e₀ (fun i (A : Act (Fin m) v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (A.1.image π) i) := by
  obtain ⟨A₁, B₁, hA, a1, a2⟩ := split_bits h l l N hN 4 h1 (by omega)
  obtain ⟨A₂, B₂, hA', b1, b2⟩ := split_bits h (l + 3) l N hN 32 (by rw [pow_add]; nlinarith) (by omega)
  have a3 : 2 ^ B₁ ≤ 4 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans a2
  have b3 : 2 ^ B₂ ≤ 32 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans b2
  have hN1 : 1 ≤ N := by omega
  have hs1 : 1 ≤ s := by have := hC.sep; omega
  set a := (h + 2) / 2
  set b := (h + 2) - a
  have hab : a + b = h + 2 := by omega
  have hb2 : 2 * b ≤ h + 3 := by omega
  have hle : a ≤ b := by omega
  have hdN : d ≤ 2 ^ (a + b) := by rw [hab, pow_add, ← hN]; omega
  have hw3 : w * 2 ^ b ≤ 3 * N := by
    have h2 : (w * 2 ^ b) ^ 2 ≤ (3 * N) ^ 2 := by
      have e1 : (2 ^ b) ^ 2 ≤ 8 * N := by
        rw [← pow_mul, hN, show 8 * 2 ^ h = 2 ^ (h + 3) by rw [pow_add]; ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (w * 2 ^ b) ^ 2 = w ^ 2 * (2 ^ b) ^ 2 := by ring
        _ ≤ N * (8 * N) := Nat.mul_le_mul hw2 e1
        _ ≤ (3 * N) ^ 2 := by nlinarith
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h2
  have hwa : w * (2 ^ a + 2 ^ b) ≤ 6 * N := by
    have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hle
    have := Nat.mul_le_mul_left w this
    rw [mul_add]; omega
  set T := v * s
  set J := Fintype.card (Fin s ↪ Fin T)
  set n₁ := 400 * (s + 1) * (T + 4) * N with hn₁
  have hbig : 400 * (s + 1) * N ≤ n₁ := by
    calc _ = 400 * (s + 1) * 1 * N := by ring
      _ ≤ 400 * (s + 1) * (T + 4) * N := by gcongr; omega
  have hbigT : 400 * (T + 4) * N ≤ n₁ := by
    calc _ = 400 * 1 * (T + 4) * N := by ring
      _ ≤ 400 * (s + 1) * (T + 4) * N := by gcongr; omega
  have hsN : 0 ≤ s * N := Nat.zero_le _
  have g1 : s * (a + b) ≤ 3 * (s * l) := by
    rw [hab]; calc _ ≤ s * (3 * l) := Nat.mul_le_mul_left _ hhl
      _ = _ := by ring
  have g2 : s * l ≤ s * N := Nat.mul_le_mul_left _ hl
  have hbig' : 400 * (s * N) + 400 * N ≤ n₁ := by
    calc _ = 400 * (s + 1) * N := by ring
      _ ≤ _ := hbig
  have hbigT' : 400 * (T * N) + 1600 * N ≤ n₁ := by
    calc _ = 400 * (T + 4) * N := by ring
      _ ≤ _ := hbigT
  have tN : T ≤ T * N := Nat.le_mul_of_pos_right _ hN1
  have sN : s ≤ s * N := Nat.le_mul_of_pos_right _ hN1
  have hn : cBlock v s * N = J * n₁ + n₁ := by simp only [cBlock, hn₁, J, T]; ring
  have hnn : n₁ ≤ cBlock v s * N := by rw [hn]; exact Nat.le_add_left _ _
  have hdn : d ≤ n₁ := by omega
  have hJ : ∀ x, x ≤ n₁ → J * x ≤ cBlock v s * N := fun x hx => by
    rw [hn]; exact (Nat.mul_le_mul_left J hx).trans (Nat.le_add_right _ _)
  have hdT : d * T ≤ 4 * (T * N) := by
    calc d * T ≤ 4 * N * T := Nat.mul_le_mul_right _ hd
      _ = _ := by ring
  refine block (T := T) hC hv (dig := digits (a + b)) (digits_inj hdN) π
    (Fin.castLEEmb hdn) e₀ le_rfl (R := l) (by rw [Fintype.card_fin]; omega) hA hA' ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ (hJ n₁ le_rfl) ?_ ?_ ?_ ?_ ?_
  · calc d * (T + 2) + 2 * d = d * T + 4 * d := by ring
      _ ≤ n₁ := by omega
  · have : T * (a + b) ≤ 3 * (T * N) := by
      rw [hab]; calc _ ≤ T * (3 * N) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  · rw [mul_comm]; omega
  · omega
  · omega
  · omega
  · have : (l + 3) * (s * (a + b)) ≤ 9 * (s * l ^ 2) := by
      calc _ ≤ (3 * l) * (3 * (s * l)) := Nat.mul_le_mul (by omega) g1
        _ = _ := by ring
    have h5 : s * l ^ 2 ≤ 4 * (s * N) := by
      calc _ ≤ s * (4 * N) := Nat.mul_le_mul_left _ hll
        _ = _ := by ring
    omega
  · omega
  · have : 2 ^ B₁ * (s * (a + b) + 3 * (l + 3)) ≤ 12 * (s * N) + 36 * N := by
      calc _ ≤ 2 ^ B₁ * ((3 * s + 9) * l) := Nat.mul_le_mul_left _ (by
            have : (3 * s + 9) * l = 3 * (s * l) + 9 * l := by ring
            omega)
        _ = (3 * s + 9) * (2 ^ B₁ * l) := by ring
        _ ≤ (3 * s + 9) * (4 * N) := Nat.mul_le_mul_left _ a2
        _ = _ := by ring
    omega
  · omega
  · have : 2 ^ B₂ * (s * (a + b) + s * (a + b) + 1) ≤ 192 * (s * N) + 32 * N := by
      calc _ ≤ 2 ^ B₂ * ((6 * s + 1) * l) := Nat.mul_le_mul_left _ (by
            have : (6 * s + 1) * l = 6 * (s * l) + l := by ring
            omega)
        _ = (6 * s + 1) * (2 ^ B₂ * l) := by ring
        _ ≤ (6 * s + 1) * (32 * N) := Nat.mul_le_mul_left _ b2
        _ = _ := by ring
    omega
  · exact hnn
  · calc J * (s * w) * (2 ^ a + 2 ^ b) = J * (s * (w * (2 ^ a + 2 ^ b))) := by ring
      _ ≤ _ := hJ _ (by
        calc s * (w * (2 ^ a + 2 ^ b)) ≤ s * (6 * N) := Nat.mul_le_mul_left _ hwa
          _ = 6 * (s * N) := by ring
          _ ≤ n₁ := by omega)
  · refine hJ _ ?_
    calc s * d ≤ s * (4 * N) := Nat.mul_le_mul_left _ hd
      _ = 4 * (s * N) := by ring
      _ ≤ n₁ := by omega
  · exact le_trans (by omega) hnn
  · exact le_trans (by omega) hnn
  · have : w ≤ N := (Nat.le_self_pow (by norm_num) w).trans hw2
    exact le_trans (by omega) hnn
end Widths

section Est

/-- For `a > 1` some `ε` makes patterns with fewer than `εL` ones rare. -/
lemma exists_eps {a : ℝ} (ha : 1 < a) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 1 < a * (1 - ε + ε * Real.log ε) := by
  have hcont : Continuous fun ε : ℝ => a * (1 - ε + ε * Real.log ε) :=
    continuous_const.mul ((continuous_const.sub continuous_id).add Real.continuous_mul_log)
  have h0 : (1 : ℝ) < (fun ε : ℝ => a * (1 - ε + ε * Real.log ε)) 0 := by simpa using ha
  have hev := hcont.continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  apply H
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact (min_le_left _ _).trans_lt (by linarith)

lemma est_lo {x L ε a : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (hε1 : ε < 1)
    (hg : 1 < a * (1 - ε + ε * Real.log ε)) (ha : 1 < a) (hL : a * x ≤ L) :
    Real.exp x * (Real.exp (L * (ε - 1)) / ε ^ ⌈ε * L⌉₊)
      ≤ 1 / ε * x ^ 0 * Real.exp (-((a * (1 - ε + ε * Real.log ε) - 1) * x)) := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hlog : Real.log ε < 0 := Real.log_neg hε hε1
  have hc : ((⌈ε * L⌉₊ : ℕ) : ℝ) ≤ ε * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : 1 / ε = Real.exp (-Real.log ε) := by rw [Real.exp_neg, Real.exp_log hε, one_div]
  have hpos : 0 < 1 - ε + ε * Real.log ε := by
    by_contra hn; push_neg at hn; nlinarith
  rw [pow_eq_exp hε, h1, ← Real.exp_sub, ← Real.exp_add, pow_zero, mul_one, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 : (ε * L + 1) * Real.log ε ≤ (⌈ε * L⌉₊ : ℕ) * Real.log ε :=
    mul_le_mul_of_nonpos_right hc hlog.le
  have h3 : a * x * (1 - ε + ε * Real.log ε) ≤ L * (1 - ε + ε * Real.log ε) :=
    mul_le_mul_of_nonneg_right hL hpos.le
  nlinarith

lemma est_pairs {x L D p : ℝ} (s : ℕ) (hL2 : L ≤ x ^ 2) (hp0 : 0 ≤ p)
    (hD : Real.exp (x / 2) ≤ D) (hp : p * D = L) :
    Real.exp x * Real.exp x * ((s.choose (4 + 1) : ℝ) * p ^ (4 + 1))
      ≤ (s : ℝ) ^ 5 * x ^ 10 * Real.exp (-(0.5 * x)) := by
  have h1 := choose_mul_pow_le s (4 + 1) hp0
  have h4 := est_p hL2 hD hp
  calc _ ≤ Real.exp x * Real.exp x * ((s : ℝ) * (x ^ 2 * Real.exp (-(x / 2)))) ^ (4 + 1) := by
        have := h1.trans (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg s)) (4 + 1))
        gcongr
    _ = (s : ℝ) ^ 5 * x ^ 10 * (Real.exp x * Real.exp x * Real.exp (-(x / 2)) ^ 5) := by ring
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 2; push_cast; ring

end Est

/-- Apply the permutations of a list one after the other. -/
def act {κ : Type} [DecidableEq κ] (πs : List (Equiv.Perm κ)) (A : Finset κ) : Finset κ :=
  πs.foldl (fun (B : Finset κ) (π : Equiv.Perm κ) => B.image π) A

lemma card_act {κ : Type} [DecidableEq κ] (πs : List (Equiv.Perm κ)) (A : Finset κ) :
    (act πs A).card = A.card := by
  induction πs generalizing A with
  | nil => rfl
  | cons π πs ih =>
    simp only [act, List.foldl_cons] at ih ⊢
    rw [ih, card_image_of_injective _ π.injective]

/-- **What stacking means.** Every feature has `s` positions inside its own pattern such that
* the sum of the active features' positions, with weight `w`, is read correctly by the threshold
  readout of the code `c`;
* every permutation is computed on this format by a block of depth 24 and at most `288 n²` bits,
  with input and output on the same neurons;
* for every list of permutations one network of depth `24 · length` applies them all, and its
  output is read correctly. -/
def Stacks {m d : ℕ} (v s n : ℕ) (e₀ : Fin d ↪ Fin n) (c : Fin m → Fin d → Bool) : Prop :=
  ∃ (w : ℕ) (E : Fin m → Fin s ↪ Fin d),
    (∀ j σ, c j (E j σ) = true) ∧
    (∀ A : Finset (Fin m), A.card ≤ v → ∀ j, thr (rep E w A) (c j) ↔ j ∈ A) ∧
    (∀ π : Equiv.Perm (Fin m), ∃ B : Net 24 n, B.size ≤ 288 * n ^ 2 ∧
      ∀ A : Finset (Fin m), A.card ≤ v → B.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (A.image π))) ∧
    ∀ πs : List (Equiv.Perm (Fin m)), ∃ M : Net (24 * πs.length) n,
      M.size ≤ πs.length * (288 * n ^ 2) ∧ ∀ A : Finset (Fin m), A.card ≤ v →
        M.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (act πs A)) ∧
        ∀ j, thr (fun i => M.eval (pad e₀ (rep E w A)) (e₀ i)) (c j) ↔ j ∈ act πs A

/-- From blocks to stacks. -/
theorem stacks_of_blocks {m d v s r u w n : ℕ} (hn : 1 ≤ n) {e₀ : Fin d ↪ Fin n}
    {c : Fin m → Fin d → Bool} {E : Fin m → Fin s ↪ Fin d} (hC : Compact c E v r u w)
    (hB : ∀ π : Equiv.Perm (Fin m), Realized e₀ (fun i (A : Act (Fin m) v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (A.1.image π) i)) : Stacks v s n e₀ c := by
  have hchain : ∀ πs : List (Equiv.Perm (Fin m)), ∃ M : Net (24 * πs.length) n, M.Small ∧
      ∀ A : Finset (Fin m), A.card ≤ v →
        M.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (act πs A)) := by
    intro πs
    induction πs with
    | nil => exact ⟨fun z => z.1.elim0, fun l => l.elim0, fun A _ => by simp [Net.eval, act]⟩
    | cons π πs ih =>
      obtain ⟨M, hM, he⟩ := ih
      obtain ⟨B, hBs, hBe⟩ := hB π
      obtain ⟨N, hN, hNe⟩ := net_append B hBs _ M hM
      have e : 24 + 24 * πs.length = 24 * (π :: πs).length := by simp; ring
      rw [← e]
      refine ⟨N, hN, fun A hA => ?_⟩
      have h1 : B.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (A.image π)) := hBe ⟨A, hA⟩
      rw [hNe, h1, he _ (card_image_le.trans hA)]
      rfl
  refine ⟨w, E, fun j σ => ?_, fun A hA j => rep_read hC A hA j, fun π => ?_, fun πs => ?_⟩
  · have := hC.sub j (mem_map_of_mem (E j) (mem_univ σ)); simpa [spt] using this
  · obtain ⟨B, hBs, hBe⟩ := hB π
    exact ⟨B, (hBs.size_le hn).trans (by ring_nf; exact le_rfl), fun A hA => hBe ⟨A, hA⟩⟩
  · obtain ⟨M, hM, he⟩ := hchain πs
    refine ⟨M, (hM.size_le hn).trans (by ring_nf; exact le_rfl), fun A hA => ⟨he A hA, fun j => ?_⟩⟩
    rw [he A hA]
    simp only [pad_apply]
    exact rep_read hC _ ((card_act πs A).le.trans hA) j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **Theorem E (stacking).** For `a > 1` and fixed `v ≥ 1` there are constants `C, s` such that for
every `η > 0` and all large `m`, on `n ≤ C √(m log₂ m)` neurons, a random code of density between
`a log m` and `(log m)²` supports arbitrarily deep stacks with probability at least `1 - η`. -/
theorem stacking (v : ℕ) (hv : 1 ≤ v) (a : ℝ) (ha : 1 < a) : ∃ C s : ℕ, ∀ η > 0, ∃ m₀ : ℕ,
    ∀ m ≥ m₀, ∃ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) ∧
      ∀ d : ℕ, m ≤ d ^ 2 → (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) → d ≤ n ∧
        ∀ (e₀ : Fin d ↪ Fin n) (p : ℝ), 0 ≤ p → p ≤ 1 →
          a * Real.log m ≤ p * d → p * d ≤ Real.log m ^ 2 →
          1 - η ≤ Pr p (fun c : Fin m → Fin d → Bool => Stacks v s n e₀ c) := by
  obtain ⟨ε, hε, hε1, hg⟩ := exists_eps ha
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  set s := ⌈32 * v / ε⌉₊
  have hs1 : 32 * v / ε ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ 32 * v / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨4 * cBlock v s, s, fun η hη => ?_⟩
  set g := a * (1 - ε + ε * Real.log ε)
  obtain ⟨X1, hX1⟩ := ev_poly_le (1 / ε) 0 (a := g - 1) (η := η / 3) (by linarith) (by linarith)
  obtain ⟨X2, hX2⟩ := ev_poly_le 1 0 (a := 1) (η := η / 3) (by norm_num) (by linarith)
  obtain ⟨X3, hX3⟩ := ev_poly_le ((s : ℝ) ^ 5) 10 (a := 0.5) (η := η / 3) (by norm_num) (by linarith)
  obtain ⟨X4, hX4⟩ := ev_poly_le 16 4 (a := 0.5) (η := 1) (by norm_num) one_pos
  set X := max (max 1 ((32 * v / ε + 1) / ε)) (max X1 (max X2 (max X3 X4)))
  refine ⟨max 2 ⌈Real.exp X⌉₊, fun m hmX => ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hmX
  have hm0 : Real.exp X ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hmX)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm0
  set x := Real.log m with hxdef
  have hm : (m : ℝ) = Real.exp x := (Real.exp_log hmpos).symm
  have hxX : X ≤ x := by rw [hxdef, Real.le_log_iff_exp_le hmpos]; exact hm0
  simp only [X, max_le_iff] at hxX
  obtain ⟨⟨hx, g0⟩, g1, g2, g3, g4⟩ := hxX
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨h, l, N, hN, hl', hl2, hl, hll, hk1, hk2, hk3⟩ := pickN hm2
  set Y := (m : ℝ) * Real.logb 2 m
  have hY : 0 ≤ Y := by
    have : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
    positivity
  have hlogl : Real.logb 2 m ≤ l := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hmpos, Real.rpow_natCast]
    exact_mod_cast (by omega : m ≤ 2 ^ l)
  have hml : m * l ≤ 2 * N ^ 2 := by nlinarith [Nat.mul_le_mul_right l hk2]
  have hmN : m ≤ N ^ 2 := by nlinarith
  have hNx : Real.exp (x / 2) ≤ N := by
    refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg _) |>.2
    rw [← Real.exp_nat_mul]
    calc Real.exp (((2 : ℕ) : ℝ) * (x / 2)) = m := by rw [hm]; congr 1; push_cast; ring
      _ ≤ _ := by exact_mod_cast hmN
  have hhl : h + 2 ≤ 3 * l := by
    have h1 : (N : ℝ) ^ 2 ≤ (4 * m : ℝ) ^ 2 := by
      have h2 : Real.logb 2 m ≤ m := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) hmpos, Real.rpow_natCast]
        exact_mod_cast (Nat.lt_two_pow_self).le
      calc (N : ℝ) ^ 2 ≤ 12 * (m * Real.logb 2 m) := hk3
        _ ≤ 12 * (m * m) := by gcongr
        _ ≤ _ := by nlinarith
    have h2 : N ≤ 4 * m := by
      have := abs_le_of_sq_le_sq' h1 (by positivity) |>.2; exact_mod_cast this
    have h3 : 2 ^ h ≤ 2 ^ (l + 1) := by rw [← hN, pow_succ]; omega
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hNs := N_le_sqrt (c := (cBlock v s : ℝ)) hY hk3 (Nat.cast_nonneg _)
  have hN1 : 1 ≤ N := by omega
  have hcB : 1600 ≤ cBlock v s := by
    unfold cBlock
    calc 1600 = 1 * (400 * 1 * 4) := by norm_num
      _ ≤ _ := by gcongr <;> omega
  refine ⟨cBlock v s * N, ?_, fun d hd1 hd2 => ?_⟩
  · push_cast
    refine hNs.trans ?_
    have : 0 ≤ (cBlock v s : ℝ) * √Y := by positivity
    linarith
  have hd4 : d ≤ 4 * N := by
    have h1 : (d : ℝ) ^ 2 ≤ (4 * N : ℝ) ^ 2 := by
      have h2 : (m : ℝ) * l ≤ 2 * N ^ 2 := by exact_mod_cast hml
      calc (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) := hd2
        _ ≤ 8 * (m * l) := by gcongr
        _ ≤ _ := by nlinarith
    have := abs_le_of_sq_le_sq' h1 (by positivity) |>.2; exact_mod_cast this
  refine ⟨hd4.trans (Nat.mul_le_mul_right _ (by omega)), fun e₀ p hp0 hp1 hLa hL2 => ?_⟩
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hd1; simp at hd1; omega
    · exact h0
  haveI : NeZero d := ⟨hd0.ne'⟩
  have hdx : Real.exp (x / 2) ≤ d := by
    refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg _) |>.2
    rw [← Real.exp_nat_mul]
    calc Real.exp (((2 : ℕ) : ℝ) * (x / 2)) = m := by rw [hm]; congr 1; push_cast; ring
      _ ≤ _ := by exact_mod_cast hd1
  set L := p * d with hL
  have hLx : x ≤ L := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  set w := ⌈ε * L / (16 * v)⌉₊
  have hw1 : ε * L / (16 * v) ≤ w := Nat.le_ceil _
  have hw2 : (w : ℝ) ≤ ε * L / (16 * v) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hwpos : 1 ≤ w := Nat.ceil_pos.mpr (div_pos (mul_pos hε (by linarith)) (by positivity))
  have hεL : 32 * v / ε + 1 ≤ ε * L := by
    rw [div_le_iff₀ hε] at g0
    calc _ ≤ x * ε := g0
      _ ≤ L * ε := by gcongr
      _ = _ := mul_comm _ _
  have h32 : 32 * (v : ℝ) ≤ 32 * v / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hℓ : ε * L ≤ (⌈ε * L⌉₊ : ℕ) := Nat.le_ceil _
  have c1 : s ≤ ⌈ε * L⌉₊ := by
    have : (s : ℝ) ≤ (⌈ε * L⌉₊ : ℕ) := by linarith
    exact_mod_cast this
  have c2 : ⌊4 * L⌋₊ ≤ 2 * s * w := by
    have h1 : ((⌊4 * L⌋₊ : ℕ) : ℝ) ≤ 4 * L := Nat.floor_le (by positivity)
    have h2 : 4 * L ≤ 2 * s * w := by
      calc 4 * L = 2 * (32 * v / ε) * (ε * L / (16 * v)) := by field_simp; ring
        _ ≤ _ := by gcongr
    exact_mod_cast h1.trans h2
  have c3 : 2 * (v * 4 * w) < ⌈ε * L⌉₊ := by
    have h1 : 2 * ((v : ℝ) * 4 * w) < ε * L := by
      have e : 8 * (v : ℝ) * (ε * L / (16 * v)) = ε * L / 2 := by field_simp; ring
      have : 8 * (v : ℝ) * w ≤ 8 * v * (ε * L / (16 * v) + 1) := by gcongr
      rw [mul_add, e] at this
      linarith
    have : ((2 * (v * 4 * w) : ℕ) : ℝ) < (⌈ε * L⌉₊ : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have c4 : v * 4 < s := by
    have : ((v * 4 : ℕ) : ℝ) < (s : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have c5 : w ^ 2 ≤ N := by
    have h1 : (w : ℝ) ≤ 2 * x ^ 2 := by
      have h3 : ε * L / (16 * v) ≤ L := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    have h2 : (w : ℝ) ^ 2 ≤ 16 * x ^ 4 := by
      calc (w : ℝ) ^ 2 ≤ (2 * x ^ 2) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (x ^ 2)]
    have h3 : 16 * x ^ 4 ≤ Real.exp (x / 2) := by
      have h4 := hX4 x g4
      calc 16 * x ^ 4 = 16 * x ^ 4 * Real.exp (-(0.5 * x)) * Real.exp (x / 2) := by
            rw [mul_assoc, ← Real.exp_add, show -(0.5 * x) + x / 2 = 0 by ring]; simp
        _ ≤ 1 * Real.exp (x / 2) := by gcongr
        _ = _ := one_mul _
    have : (w : ℝ) ^ 2 ≤ N := h2.trans (h3.trans hNx)
    exact_mod_cast this
  have hbad := Pr_compact (κ := Fin m) (d := d) (p := p) (l := ε) (b := 4) hp0 hp1 hε hε1.le
    (by norm_num) (0 : Fin d) s 4 ⌊4 * L⌋₊ ⌈ε * L⌉₊
  rw [Fintype.card_fin] at hbad
  have t1 := est_lo hx0 hε hε1 hg ha hLa
  have t2 := est_hi hx0 (show 0.9 * x ≤ L by linarith)
  have t3 := est_pairs s hL2 hp0 hdx rfl
  have hb3 := hX1 x g1
  have hb4 := hX2 x g2
  have hb5 := hX3 x g3
  have hbad' : Pr p (fun c : Fin m → Fin d → Bool => ¬ ((∀ j, ⌈ε * L⌉₊ ≤ ones (c j)) ∧
      (∀ j, ones (c j) ≤ ⌊4 * L⌋₊) ∧
        ∀ j k, j ≠ k → (spt (c j) ∩ firstS s 0 (c k)).card ≤ 4)) ≤ η := by
    refine hbad.trans ?_
    push_cast
    rw [← hL, hm]
    linarith
  have hgood := Pr_compl p (fun c : Fin m → Fin d → Bool => ((∀ j, ⌈ε * L⌉₊ ≤ ones (c j)) ∧
      (∀ j, ones (c j) ≤ ⌊4 * L⌋₊) ∧
        ∀ j k, j ≠ k → (spt (c j) ∩ firstS s 0 (c k)).card ≤ 4))
  refine le_trans (by rw [hgood]; linarith) (Pr_mono hp0 hp1 (P := fun c : Fin m → Fin d → Bool =>
    ((∀ j, ⌈ε * L⌉₊ ≤ ones (c j)) ∧ (∀ j, ones (c j) ≤ ⌊4 * L⌋₊) ∧
        ∀ j k, j ≠ k → (spt (c j) ∩ firstS s 0 (c k)).card ≤ 4)) ?_)
  rintro c ⟨q1, q2, q3⟩
  obtain ⟨E, hE⟩ := exists_compact c 0 q1 q2 q3 c1 c2 c3 c4 hwpos
  exact stacks_of_blocks (Nat.mul_pos (by omega) hN1) hE fun π =>
    block_exists hE hv hN hl2 hl hll hk1 hk2 hhl hd4 c5 e₀ π

end SuperGap
