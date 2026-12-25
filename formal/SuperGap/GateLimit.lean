import SuperGap.GateBlock
open Finset
namespace SuperGap.Edge
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# Theorem G: stacking AND gates, part 2: the limit theorem
-/

set_option maxRecDepth 20000 in
/-- **All width conditions**, for `n = cBlock v s · N`. -/
theorem gblock_exists {m d s' s r v w : ℕ} (hs : r * s' = s) {c : Fin m → Fin d → Bool}
    {E : Fin m → Fin s' → Fin d}
    (hr : 1 ≤ r) (hC : Good c E v w) (hs1 : 1 ≤ s') (hv : 1 ≤ v) {h l N : ℕ} (hN : N = 2 ^ h) (hl2 : 2 ≤ l) (hl : l ≤ N)
    (hll : l ^ 2 ≤ 4 * N) (h1 : 2 ^ l * l ≤ 4 * N ^ 2) (hm : 2 * m ≤ 2 ^ l) (hhl : h + 3 ≤ 3 * l)
    (hd : d ≤ 4 * N) (hw2 : w ^ 2 ≤ N) (e₀ : Fin d ↪ Fin (cBlock v s * N)) (L : Layer (Fin m) r) :
    Realized e₀ (fun i (A : Act (Fin m) v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (gate L A.1) i) := by
  have hs2 : 1 ≤ s := hs ▸ Nat.mul_pos hr hs1
  have hss : s' ≤ s := hs ▸ Nat.le_mul_of_pos_left _ hr
  obtain ⟨A₁, B₁, hA, a1, a2⟩ := split_bits h l l N hN 4 h1 (by omega)
  obtain ⟨A₂, B₂, hA', b1, b2⟩ := split_bits h (l + 3) l N hN 32 (by rw [pow_add]; nlinarith) (by omega)
  have a3 : 2 ^ B₁ ≤ 4 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans a2
  have b3 : 2 ^ B₂ ≤ 32 * N := (Nat.le_mul_of_pos_right _ (by omega)).trans b2
  have hN1 : 1 ≤ N := by omega
  set a := (h + 3) / 2
  set b := (h + 3) - a
  have hab : a + b = h + 3 := by omega
  have hb2 : 2 * b ≤ h + 4 := by omega
  have hle : a ≤ b := by omega
  have hdN : d + 1 ≤ 2 ^ (a + b) := by rw [hab, pow_add, ← hN]; omega
  have hw3 : w * 2 ^ b ≤ 4 * N := by
    have h2 : (w * 2 ^ b) ^ 2 ≤ (4 * N) ^ 2 := by
      have e1 : (2 ^ b) ^ 2 ≤ 16 * N := by
        rw [← pow_mul, hN, show 16 * 2 ^ h = 2 ^ (h + 4) by rw [pow_add]; ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (w * 2 ^ b) ^ 2 = w ^ 2 * (2 ^ b) ^ 2 := by ring
        _ ≤ N * (16 * N) := Nat.mul_le_mul hw2 e1
        _ ≤ (4 * N) ^ 2 := by nlinarith
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h2
  have hwa : w * (2 ^ a + 2 ^ b) ≤ 8 * N := by
    have : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hle
    have := Nat.mul_le_mul_left w this
    rw [mul_add]; omega
  set T := v * s
  set J := Fintype.card (Fin s → Fin T)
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
  refine gblock_k (T := T) hs hr hC hv (dig := digits (a + b)) (digits_inj hdN) L
    (Fin.castLEEmb hdn) e₀ (Nat.mul_le_mul_left v hss) (R := l) (by rw [Fintype.card_fin]; omega) hA hA' ?_ ?_ ?_ ?_ ?_ ?_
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
        calc s * (w * (2 ^ a + 2 ^ b)) ≤ s * (8 * N) := Nat.mul_le_mul_left _ hwa
          _ = 8 * (s * N) := by ring
          _ ≤ n₁ := by omega)
  · refine hJ _ ?_
    calc s * d ≤ s * (4 * N) := Nat.mul_le_mul_left _ hd
      _ = 4 * (s * N) := by ring
      _ ≤ n₁ := by omega
  · exact le_trans (by omega) hnn
  · exact le_trans (by omega) hnn
  · have : w ≤ N := (Nat.le_self_pow (by norm_num) w).trans hw2
    exact le_trans (by omega) hnn

/-- Apply a list of layers. -/
def run {κ : Type} [DecidableEq κ] {r : ℕ} : List (Layer κ r) → Finset κ → Finset κ
  | [], A => A
  | L :: Ls, A => run Ls (gate L A)

/-- At most `v` features are active before the first layer and after every layer. -/
def Fits {κ : Type} [DecidableEq κ] {r : ℕ} (v : ℕ) : List (Layer κ r) → Finset κ → Prop
  | [], A => A.card ≤ v
  | L :: Ls, A => A.card ≤ v ∧ Fits v Ls (gate L A)

lemma Fits.start {κ : Type} [DecidableEq κ] {r v : ℕ} {Ls : List (Layer κ r)} {A : Finset κ}
    (h : Fits v Ls A) : A.card ≤ v := by cases Ls with | nil => exact h | cons L Ls => exact h.1

lemma Fits.stop {κ : Type} [DecidableEq κ] {r v : ℕ} {Ls : List (Layer κ r)} {A : Finset κ}
    (h : Fits v Ls A) : (run Ls A).card ≤ v := by
  induction Ls generalizing A with | nil => exact h | cons L Ls ih => exact ih h.2

/-- What it means that the random code `c` supports stacks of AND layers on `n` neurons: there is a compact
format (weight `w` on at most `s` ones of each pattern) such that
* every set of at most `v` active features is read correctly from its representation;
* every layer of AND gates of fan-in at most `r` is computed on this format by a block of depth 24 and at
  most `288 n²` bits, with input and output on the same neurons, for every input set of at most `v` features;
* for every list of layers one network of depth `24 · length` applies them all, and its output is read
  correctly, for every input for which at most `v` features are active at every stage. -/
def GateStacks {m d : ℕ} (v s r n : ℕ) (e₀ : Fin d ↪ Fin n) (c : Fin m → Fin d → Bool) : Prop :=
  ∃ (w : ℕ) (E : Fin m → Fin s → Fin d),
    (∀ j σ, c j (E j σ) = true) ∧
    (∀ A : Finset (Fin m), A.card ≤ v → ∀ j, thr (rep E w A) (c j) ↔ j ∈ A) ∧
    (∀ L : Layer (Fin m) r, ∃ B : Net 24 n, B.size ≤ 288 * n ^ 2 ∧
      ∀ A : Finset (Fin m), A.card ≤ v → B.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (gate L A))) ∧
    ∀ Ls : List (Layer (Fin m) r), ∃ M : Net (24 * Ls.length) n,
      M.size ≤ Ls.length * (288 * n ^ 2) ∧ ∀ A : Finset (Fin m), Fits v Ls A →
        M.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (run Ls A)) ∧
        ∀ j, thr (fun i => M.eval (pad e₀ (rep E w A)) (e₀ i)) (c j) ↔ j ∈ run Ls A

theorem gstacks_of_blocks {m d v s r w n : ℕ} (hn : 1 ≤ n) {e₀ : Fin d ↪ Fin n}
    {c : Fin m → Fin d → Bool} {E : Fin m → Fin s → Fin d} (hC : Good c E v w)
    (hsub : ∀ j σ, c j (E j σ) = true)
    (hB : ∀ L : Layer (Fin m) r, Realized e₀ (fun i (A : Act (Fin m) v) => rep E w A.1 i) 24 e₀
      (fun i A => rep E w (gate L A.1) i)) : GateStacks v s r n e₀ c := by
  have hchain : ∀ Ls : List (Layer (Fin m) r), ∃ M : Net (24 * Ls.length) n, M.Small ∧
      ∀ A : Finset (Fin m), Fits v Ls A →
        M.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (run Ls A)) := by
    intro Ls
    induction Ls with
    | nil => exact ⟨fun z => z.1.elim0, fun l => l.elim0, fun A _ => by simp [Net.eval, run]⟩
    | cons L Ls ih =>
      obtain ⟨M, hM, he⟩ := ih
      obtain ⟨B, hBs, hBe⟩ := hB L
      obtain ⟨N, hN, hNe⟩ := net_append B hBs _ M hM
      have e : 24 + 24 * Ls.length = 24 * (L :: Ls).length := by simp; ring
      rw [← e]
      refine ⟨N, hN, fun A hA => ?_⟩
      have h1 : B.eval (pad e₀ (rep E w A)) = pad e₀ (rep E w (gate L A)) := hBe ⟨A, hA.1⟩
      rw [hNe, h1, he _ hA.2]
      rfl
  refine ⟨w, E, hsub, fun A hA j => hC.read A hA j, fun L => ?_, fun Ls => ?_⟩
  · obtain ⟨B, hBs, hBe⟩ := hB L
    exact ⟨B, (hBs.size_le hn).trans (by ring_nf; exact le_rfl), fun A hA => hBe ⟨A, hA⟩⟩
  · obtain ⟨M, hM, he⟩ := hchain Ls
    refine ⟨M, (hM.size_le hn).trans (by ring_nf; exact le_rfl), fun A hA => ⟨he A hA, fun j => ?_⟩⟩
    rw [he A hA]
    simp only [pad_apply]
    exact hC.read _ hA.stop j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **Theorem G.** For fixed `v, r ≥ 1` there are constants `C, s` such that for every `η > 0` and all
large `m`, on `n ≤ C √(m log₂ m)` neurons, a random 0/1 code of any density with `p d ≤ (log m)²` supports
arbitrarily deep stacks of layers of AND gates of fan-in at most `r`, with probability at least
`(1 - (1-p)^d)^m - η`: the probability that no pattern is all zeros, up to `η`. -/
theorem gates_sharp (v r : ℕ) (hv : 1 ≤ v) (hr : 1 ≤ r) : ∃ C s : ℕ, ∀ η > 0, ∃ m₀ : ℕ,
    ∀ m ≥ m₀, ∃ n : ℕ, (n : ℝ) ≤ C * √(m * Real.logb 2 m) ∧
      ∀ d : ℕ, m ≤ d ^ 2 → (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) → d ≤ n ∧
        ∀ (e₀ : Fin d ↪ Fin n) (p : ℝ), 0 ≤ p → p ≤ 1 → p * d ≤ Real.log m ^ 2 →
          (1 - (1 - p) ^ d) ^ m - η
            ≤ Pr p (fun c : Fin m → Fin d → Bool => GateStacks v s r n e₀ c) := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  set s := 3200 * v with hs
  refine ⟨4 * cBlock v (r * s), s, fun η hη => ?_⟩
  obtain ⟨X1, hX1⟩ := ev_poly_le 1 0 (a := 1) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X2, hX2⟩ := ev_poly_le (Real.exp 5) 0 (a := 0.046) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X3, hX3⟩ := ev_poly_le (9 * Real.exp 10) 4 (a := 0.19) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X4, hX4⟩ := ev_poly_le 256 16 (a := 0.2) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X5, hX5⟩ := ev_poly_le ((s : ℝ) ^ 5) 10 (a := 0.5) (η := η / 5) (by norm_num) (by linarith)
  obtain ⟨X6, hX6⟩ := ev_poly_le 16 4 (a := 0.5) (η := 1) (by norm_num) one_pos
  obtain ⟨X7, hX7⟩ := ev_poly_le 0.9 1 (a := 0.5) (η := 0.04) (by norm_num) (by norm_num)
  obtain ⟨X8, hX8⟩ := ev_poly_le 1 0 (a := 0.05) (η := η) (by norm_num) hη
  set X := max (max 1 (400000 * (v : ℝ)))
    (max X1 (max X2 (max X3 (max X4 (max X5 (max X6 (max X7 X8)))))))
  refine ⟨max 2 ⌈Real.exp X⌉₊, fun m hmX => ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hmX
  have hm0 : Real.exp X ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hmX)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm0
  set x := Real.log m with hxdef
  have hm : (m : ℝ) = Real.exp x := (Real.exp_log hmpos).symm
  have hxX : X ≤ x := by rw [hxdef, Real.le_log_iff_exp_le hmpos]; exact hm0
  simp only [X, max_le_iff] at hxX
  obtain ⟨⟨hx, g0⟩, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hxX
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
  have hhl : h + 3 ≤ 3 * l := by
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
  have hNs := N_le_sqrt (c := (cBlock v (r * s) : ℝ)) hY hk3 (Nat.cast_nonneg _)
  have hN1 : 1 ≤ N := by omega
  have hs2 : 1 ≤ r * s := Nat.mul_pos hr (by omega)
  have hcB : 1600 ≤ cBlock v (r * s) := by
    unfold cBlock
    calc 1600 = 1 * (400 * 1 * 4) := by norm_num
      _ ≤ _ := by
        have h1 : 1 ≤ v * (r * s) := Nat.mul_pos hv hs2
        gcongr <;> omega
  refine ⟨cBlock v (r * s) * N, ?_, fun d hd1 hd2 => ?_⟩
  · push_cast
    refine hNs.trans ?_
    have : 0 ≤ (cBlock v (r * s) : ℝ) * √Y := by positivity
    linarith
  have hd4 : d ≤ 4 * N := by
    have h1 : (d : ℝ) ^ 2 ≤ (4 * N : ℝ) ^ 2 := by
      have h2 : (m : ℝ) * l ≤ 2 * N ^ 2 := by exact_mod_cast hml
      calc (d : ℝ) ^ 2 ≤ 8 * (m * Real.logb 2 m) := hd2
        _ ≤ 8 * (m * l) := by gcongr
        _ ≤ _ := by nlinarith
    have := abs_le_of_sq_le_sq' h1 (by positivity) |>.2; exact_mod_cast this
  refine ⟨hd4.trans (Nat.mul_le_mul_right _ (by omega)), fun e₀ p hp0 hp1 hL2 => ?_⟩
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
  have hL0 : 0 ≤ L := by positivity
  rcases lt_or_ge L (0.9 * x) with hsp | hL1
  · have h1 := est_sparse m d hm hx0 hp0 (small_p hp0 hdx hsp.le (hX7 x g7)) hsp.le
    have h2 := hX8 x g8
    have h3 := Pr_nonneg hp0 hp1 (fun c : Fin m → Fin d → Bool => GateStacks v s r (cBlock v (r * s) * N) e₀ c)
    linarith
  have hLb : 360000 * (v : ℝ) ≤ L := by linarith
  set w := ⌈L / (1600 * v)⌉₊
  have hw1 : L / (1600 * v) ≤ w := Nat.le_ceil _
  have hw2 : (w : ℝ) ≤ L / (1600 * v) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hwpos : 1 ≤ w := Nat.ceil_pos.mpr (div_pos (by linarith) (by positivity))
  have hℓ : L / 100 ≤ (⌈L / 100⌉₊ : ℕ) := Nat.le_ceil _
  have c1 : s + 3 ≤ ⌈L / 100⌉₊ := by
    have : ((s + 3 : ℕ) : ℝ) ≤ (⌈L / 100⌉₊ : ℕ) := by rw [hs]; push_cast; linarith
    exact_mod_cast this
  have c2 : ⌊4 * L⌋₊ ≤ 2 * s * w := by
    have h1 : ((⌊4 * L⌋₊ : ℕ) : ℝ) ≤ 4 * L := Nat.floor_le (by positivity)
    have h2 : 4 * L ≤ 2 * s * w := by
      calc 4 * L = 2 * (3200 * v) * (L / (1600 * v)) := by field_simp; ring
        _ ≤ 2 * (3200 * v) * w := by gcongr
        _ = _ := by rw [hs]; push_cast; ring
    exact_mod_cast h1.trans h2
  have c3 : 2 * (v * 4 * w) < ⌈L / 100⌉₊ := by
    have h1 : 2 * ((v : ℝ) * 4 * w) < L / 100 := by
      have e : 8 * (v : ℝ) * (L / (1600 * v)) = L / 200 := by field_simp; ring
      have : 8 * (v : ℝ) * w ≤ 8 * v * (L / (1600 * v) + 1) := by gcongr
      rw [mul_add, e] at this
      linarith
    have : ((2 * (v * 4 * w) : ℕ) : ℝ) < (⌈L / 100⌉₊ : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have c4 : v * 4 < s := by omega
  have c5 : w ^ 2 ≤ N := by
    have h1 : (w : ℝ) ≤ 2 * x ^ 2 := by
      have h3 : L / (1600 * v) ≤ L := div_le_self hL0 (by linarith)
      nlinarith
    have h2 : (w : ℝ) ^ 2 ≤ 16 * x ^ 4 := by
      calc (w : ℝ) ^ 2 ≤ (2 * x ^ 2) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (x ^ 2)]
    have h3 : 16 * x ^ 4 ≤ Real.exp (x / 2) := by
      have h4 := hX6 x g6
      calc 16 * x ^ 4 = 16 * x ^ 4 * Real.exp (-(0.5 * x)) * Real.exp (x / 2) := by
            rw [mul_assoc, ← Real.exp_add, show -(0.5 * x) + x / 2 = 0 by ring]; simp
        _ ≤ 1 * Real.exp (x / 2) := by gcongr
        _ = _ := one_mul _
    have : (w : ℝ) ^ 2 ≤ N := h2.trans (h3.trans hNx)
    exact_mod_cast this
  have hN0 : 0 < ⌈Real.exp (x / 5)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hbad := Pr_BadE (κ := Fin m) (d := d) (p := p) (l := 1 / 100) (b := 4) hp0 hp1
    (by norm_num) (by norm_num) (by norm_num) (tS := ⌈L / 100⌉₊) (s := s) (u := ⌊4 * L⌋₊) hN0
  rw [Fintype.card_fin] at hbad
  have hT := est_T hx0 hL1
  have hT0 : 0 ≤ Real.exp (L * (1 / 100 - 1)) / (1 / 100) ^ ⌈L / 100⌉₊ := by positivity
  have t1 := est_hi hx0 hL1
  have t2 := est_many hT
  have t3 := est_pair hx0 hL0 hL2 hdx rfl hT0 hT
  have t4 := est_res hx hL0 hL2 hp0 hdx rfl
  have t5 := est_pairs s hL2 hp0 hdx rfl
  have b1 := hX1 x g1
  have b2 := hX2 x g2
  have b3 := hX3 x g3
  have b4 := hX4 x g4
  have b5 := hX5 x g5
  have hbad' : Pr p (BadE (d := d) (κ := Fin m) ⌈L / 100⌉₊ s ⌈Real.exp (x / 5)⌉₊ ⌊4 * L⌋₊) ≤ η := by
    refine hbad.trans ?_
    push_cast at t2 t4 ⊢
    rw [← hL, hm]
    linarith
  have hz := Pr_no_zero (κ := Fin m) (δ := Fin d) p
  rw [Fintype.card_fin, Fintype.card_fin] at hz
  have hcov := (Pr_mono hp0 hp1 (P := fun c : Fin m → Fin d → Bool => ¬ ∃ j, ones (c j) = 0)
    (Q := fun c => GateStacks v s r (cBlock v (r * s) * N) e₀ c ∨
      BadE ⌈L / 100⌉₊ s ⌈Real.exp (x / 5)⌉₊ ⌊4 * L⌋₊ c) ?_).trans (Pr_or hp0 hp1 _ _)
  · rw [hz] at hcov; linarith
  intro c hc
  push_neg at hc
  by_cases hB : BadE ⌈L / 100⌉₊ s ⌈Real.exp (x / 5)⌉₊ ⌊4 * L⌋₊ c
  · exact Or.inr hB
  · left
    obtain ⟨E, hE, hsub⟩ := good_of_events c (fun j => Nat.pos_of_ne_zero (hc j)) hB c1 c2 c3 c4 hwpos
    exact gstacks_of_blocks (Nat.mul_pos (by omega) hN1) hE hsub fun L =>
      gblock_exists rfl hr hE (by omega) hv hN hl2 hl hll hk1 hk2 hhl hd4 c5 e₀ L


/-- **Nothing does better**: a pattern of zeros is never read. -/
theorem gates_upper {m d v s r n : ℕ} (hv : 1 ≤ v) (e₀ : Fin d ↪ Fin n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    Pr p (fun c : Fin m → Fin d → Bool => GateStacks v s r n e₀ c) ≤ (1 - (1 - p) ^ d) ^ m := by
  have hz := Pr_no_zero (κ := Fin m) (δ := Fin d) p
  rw [Fintype.card_fin, Fintype.card_fin] at hz
  rw [← hz]
  refine Pr_mono hp0 hp1 fun c hc => ?_
  obtain ⟨w, E, -, h, -⟩ := hc
  intro hzero
  obtain ⟨A, hA, hn⟩ := zero_pattern_fails c 1 (fun A => rep E w A) hzero
  apply hn; intro j
  rw [h A (hA.trans hv) j]; simp

end SuperGap.Edge
