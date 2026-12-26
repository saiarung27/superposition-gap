import SuperGap.OneStep
/-!
# Theorems L and M: one layer per step, for every program, in one format

The state of a set of active features is the sum of their vectors, so there are no slots. One layer of `O(√m · log m)` ReLU units and a fixed linear
map do every reshuffling exactly, and every layer of two-input gates (AND, OR, XOR, "a and not b", copy) up to an error that the next step removes.
-/
open Finset
noncomputable section
namespace SuperGap.One

lemma cube_le_two_pow (x : ℕ) (hx : 10 ≤ x) : x ^ 3 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2]
    have : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul_right n (Nat.mul_le_mul hn hn)]
    omega

/-- Good keys with explicit sizes. -/
lemma setup (D M m : ℕ) (hD : 8 ≤ D) (hM : 1 ≤ M) (hm : 0 < m) :
    ∃ K : Keys (D * (Nat.log 2 m + 3)) m (6 * D * ((2 * (20 * D + M) + M) * (Nat.sqrt m + 1))),
      Expands K ((2 * (20 * D + M) + M) * (Nat.sqrt m + 1)) D ∧ ∀ p, deg K univ p < (20 * D + M) * (Nat.sqrt m + 1) := by
  set r := Nat.sqrt m + 1 with hr
  set T := 20 * D + M with hT
  have hr1 : 1 ≤ r := by omega
  have hmr : m < r ^ 2 := by rw [hr, pow_two]; exact Nat.lt_succ_sqrt m
  have hlog : Nat.log 2 m < 2 * r := by
    refine Nat.log_lt_of_lt_pow hm.ne' (hmr.trans_le ?_)
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  refine exists_good_keys _ D _ (T * r) (by omega) (by omega) (by positivity) (by positivity) le_rfl ?_ ?_ ?_
  · calc 6 * m ≤ 6 * r ^ 2 := by omega
      _ = r * (6 * 1 * (1 * r)) := by ring
      _ ≤ T * r * (6 * D * ((2 * T + M) * r)) := by gcongr <;> nlinarith
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
    calc 4 * m ≤ 4 * 2 ^ (Nat.log 2 m + 1) := by omega
      _ = 2 ^ (Nat.log 2 m + 3) := by ring
  · have h1 : Nat.log 2 m + 3 ≤ 5 * r := by omega
    calc 4 * (D * (Nat.log 2 m + 3) * (6 * D * ((2 * T + M) * r))) ≤ 4 * (D * (5 * r) * (6 * D * ((3 * T) * r))) := by gcongr; omega
      _ = (360 * D ^ 2) * (T * r ^ 2) := by ring
      _ ≤ T ^ 2 * (T * r ^ 3) := by
          gcongr
          · nlinarith
          · norm_num
      _ = (T * r) ^ 3 := by ring
      _ ≤ _ := cube_le_two_pow _ (by nlinarith)

/-- The states of a network with one layer per step. Before step `t` the errors `e t` are added to the state. -/
def traj {I U : Type*} [Fintype I] [Fintype U] (R : I → U → ℝ) (W : ℕ → U → I → ℝ) (c : ℕ → U → ℝ) (e : ℕ → I → ℝ) (x : I → ℝ) : ℕ → I → ℝ
  | 0 => x
  | t + 1 => layerOut R (W t) (c t) fun p => traj R W c e x t p + e t p

/-- The active features after `t` layers of gates. -/
def runs {m : ℕ} (L : ℕ → GLayer m) (A : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => A
  | t + 1 => (L t).run (runs L A t)

/-- The active features after `t` reshufflings. -/
def moved {m : ℕ} (π : ℕ → Equiv.Perm (Fin m)) (A : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => A
  | t + 1 => (moved π A t).map (π t).toEmbedding

lemma card_moved {m : ℕ} (π : ℕ → Equiv.Perm (Fin m)) (A : Finset (Fin m)) (t : ℕ) : (moved π A t).card = A.card := by
  induction t with
  | zero => rfl
  | succ t ih => rw [moved, card_map, ih]

lemma overlap {m C P s D : ℕ} {K : Fin C → Fin m → Fin P} (hE : Expands K s D) (hs : 2 ≤ s) {j k : Fin m} (hjk : j ≠ k) :
    (D : ℝ) * val K (vec K k) j ≤ 2 * C := by
  have h1 := card_shared hE (Z := {j, k}) (by rw [card_pair hjk]; exact hs)
  rw [card_pair hjk] at h1
  have h2 : val K (vec K k) j ≤ ((univ.filter fun p => 2 ≤ deg K {j, k} p).card : ℝ) := by
    have e : val K (vec K k) j = ((univ.filter fun c => K c k = K c j).card : ℝ) := by simp [val, vec]
    rw [e, Nat.cast_le]
    refine card_le_card_of_injOn (fun c => (c, K c j)) (fun c hc => ?_) (fun a _ b _ h => (Prod.mk.inj h).1)
    have hc' := (mem_filter.mp (mem_coe.mp hc)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    have : ({j, k} : Finset (Fin m)).filter (fun i => K c i = K c j) = {j, k} := filter_true_of_mem fun i hi => by
      rcases mem_insert.mp hi with rfl | hi
      · rfl
      · rw [mem_singleton.mp hi]; exact hc'
    rw [deg, this, card_pair hjk]
  calc (D : ℝ) * val K (vec K k) j ≤ D * ((univ.filter fun p => 2 ≤ deg K {j, k} p).card : ℝ) := by gcongr
    _ ≤ 2 * C := by rw [mul_comm (2 : ℝ)]; exact_mod_cast h1

lemma val_self {m C P : ℕ} (K : Fin C → Fin m → Fin P) (k : Fin m) : val K (vec K k) k = C := by simp [val, vec]

/-- Active features are read by comparing a scalar product with a threshold. -/
lemma read {m C P s D v : ℕ} {K : Fin C → Fin m → Fin P} (hE : Expands K s D) (hs : 2 ≤ s) (hD : 128 * v ≤ D) (hv : 0 < v) {A : Finset (Fin m)}
    (hA : A.card ≤ v) {x : Fin C × Fin P → ℝ} (hx : ∑ p, |x p - st K A p| ≤ C / 96) (k : Fin m) :
    (k ∈ A → 3 / 4 * (C : ℝ) ≤ ∑ p, vec K k p * x p) ∧ (k ∉ A → ∑ p, vec K k p * x p ≤ 1 / 4 * (C : ℝ)) := by
  have hvn : ∀ j p, 0 ≤ vec K j p ∧ vec K j p ≤ 1 := fun j p => by unfold vec; split_ifs <;> norm_num
  have h1 : |∑ p, vec K k p * x p - ∑ j ∈ A, val K (vec K k) j| ≤ C / 96 := by
    rw [← sum_st, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun p _ => ?_) hx)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hvn k p).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hvn k p).2
  have h2 := abs_le.mp h1
  have h0 : ∀ j, 0 ≤ val K (vec K k) j := fun j => sum_nonneg fun c _ => (hvn _ _).1
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  constructor
  · intro hk
    have : (C : ℝ) ≤ ∑ j ∈ A, val K (vec K k) j := by rw [← val_self K k]; exact single_le_sum (fun j _ => h0 j) hk
    linarith [h2.1]
  · intro hk
    have hDr : (128 * v : ℝ) ≤ D := by exact_mod_cast hD
    have hvr : (0 : ℝ) < v := by exact_mod_cast hv
    have h3 : ∑ j ∈ A, val K (vec K k) j ≤ C / 64 := by
      have : ∀ j ∈ A, val K (vec K k) j ≤ C / (64 * v) := by
        intro j hj
        have h4 := overlap hE hs (j := j) (k := k) (fun h => hk (h ▸ hj))
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hDr (h0 j)]
      calc _ ≤ ∑ _j ∈ A, (C : ℝ) / (64 * v) := sum_le_sum this
        _ = A.card * ((C : ℝ) / (64 * v)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ v * ((C : ℝ) / (64 * v)) := by gcongr
        _ = C / 64 := by field_simp
    linarith [h2.2]

lemma certs {m C P s D q t : ℕ} {K : Fin C → Fin m → Fin P} (hE : Expands K s D) (hq : 0 < q) (hD : 2 * q ≤ D) (hD8 : 8 ≤ D) (hC : 0 < C)
    (hst : 2 * t + 1 ≤ s) (X : Finset (Fin m)) (hX : X.card ≤ t) : ∃ w, Cert K q X w := by
  obtain ⟨w, h1, h2, h3, h4⟩ := exists_cert hE hq hD hD8 hC X (by omega)
  exact ⟨w, h1, h2, h3, h4⟩

lemma near_of {m C P t : ℕ} {K : Fin C → Fin m → Fin P} {A : Finset (Fin m)} {a β : ℝ} {x e : Fin C × Fin P → ℝ} (h : ∑ p, |x p - st K A p| ≤ a)
    (he : Harmless t β e) : Near K A a t β fun p => x p + e p :=
  ⟨e, he, by simpa [add_sub_right_comm] using h⟩

lemma bias_abs {n : ℕ} (i : Fin n) (b : Bool) : |-((i : ℕ) + 1 : ℝ) + bias b| ≤ n := by
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h3 : 0 ≤ bias b ∧ bias b ≤ 3 / 4 := by unfold bias; split_ifs <;> norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The constants of the construction. -/
def DD (v F : ℕ) : ℕ := 96 * ((16 + v * F) * (v * F))
def TT (v F : ℕ) : ℕ := 20 * DD v F + (v * F + 2)
def cc (v F : ℕ) : ℕ := 144 * TT v F + DD v F * (6 * DD v F * (2 * TT v F + (v * F + 2)))

section Core
variable {m C P s t v F : ℕ} {K : Fin C → Fin m → Fin P} {β : ℝ}

lemma DD_ge (hF : 0 < F) : 128 * v ≤ DD v F := by
  have hvle : v ≤ v * F := Nat.le_mul_of_pos_right _ hF
  unfold DD; nlinarith

lemma core_cert (hv : 0 < v) (hF : 0 < F) (hC : 0 < C) (hE : Expands K s (DD v F)) (hst : 2 * t + 1 ≤ s) (X : Finset (Fin m)) (hX : X.card ≤ t) :
    ∃ w, Cert K (64 * v) X w := by
  have := DD_ge (v := v) hF
  exact certs (q := 64 * v) hE (by omega) (by omega) (by omega) hC hst X hX

lemma core_budget (hv : 0 < v) (hC : 0 < C) (hβ : β ≤ 1 / 36) :
    3 * ((v : ℝ) * (2 / (64 * v : ℕ)) + 2 / C * (C / 96) + β) ≤ 1 / 4 := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have h1 : (v : ℝ) * (2 / (64 * v : ℕ)) = 1 / 32 := by push_cast; field_simp; norm_num
  have h2 : (2 : ℝ) / C * (C / 96) = 1 / 48 := by field_simp; norm_num
  rw [h1, h2]; linarith

/-- Theorem L for given keys. -/
lemma core_perm (hv : 0 < v) (hF : 0 < F) (hC : 0 < C) (hE : Expands K s (DD v F)) (hst : 2 * t + 1 ≤ s) (hdeg : ∀ p, deg K univ p ≤ t) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 1 / 36) (π : ℕ → Equiv.Perm (Fin m)) :
    ∃ (W : ℕ → UP C P v → Fin C × Fin P → ℝ) (b : ℕ → UP C P v → ℝ), (∀ t u p, |W t u p| ≤ 2 / C) ∧ (∀ t u, |b t u| ≤ v) ∧
      ∀ A : Finset (Fin m), A.card ≤ v → ∀ e : ℕ → Fin C × Fin P → ℝ, (∀ i, Harmless t β (e i)) → ∀ t, traj (RP v) W b e (st K A) t = st K (moved π A t) := by
  have hw := fun i p => core_cert hv hF hC hE hst (src K (π i) p) ((card_src K (π i) p).trans_le (hdeg p))
  choose w hw using hw
  refine ⟨fun t u => w t u.1, fun _ u => -((u.2.1 : ℕ) + 1 : ℝ) + bias u.2.2, fun t u p => (hw t u.1).small p, fun t u => bias_abs _ _, ?_⟩
  intro A hA e he i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [traj, moved, ih]
    have hn : Near K (moved π A i) (C / 96) t β fun p => st K (moved π A i) p + e i p := near_of (by simp; positivity) (he i)
    have hb := core_budget hv hC hβ
    exact perm_step K v hdeg (π i) (w i) (hw i) ((card_moved π A i).trans_le hA) hn (by
      have : (0 : ℝ) ≤ (v : ℝ) * (2 / (64 * v : ℕ)) + 2 / C * (C / 96) + β := by positivity
      linarith)

/-- The states of the gate network, in closed form. -/
def ideal (K : Fin C → Fin m → Fin P) (L : ℕ → GLayer m) (A : Finset (Fin m)) : ℕ → Fin C × Fin P → ℝ
  | 0 => st K A
  | t + 1 => outG K (L t) (runs L A t)

lemma ideal_err (hv : 0 < v) (hF : 0 < F) (hE : Expands K s (DD v F)) (hs : v * F ≤ s) {L : ℕ → GLayer m} (hL : ∀ t, (L t).Fan F)
    {A : Finset (Fin m)} (hA : ∀ t, (runs L A t).card ≤ v) (i : ℕ) : ∑ p, |ideal K L A i p - st K (runs L A i) p| ≤ C / 96 := by
  cases i with
  | zero => simp [ideal, runs]; positivity
  | succ i =>
    have hvr : (0 : ℝ) < v := by exact_mod_cast hv
    have hFr : (0 : ℝ) < F := by exact_mod_cast hF
    have h0 := DD_ge (v := v) hF
    refine (outG_err K hE (by omega) (L i) (hL i) (hA i) hs).trans (le_of_eq ?_)
    have : (DD v F : ℝ) = 96 * ((16 + v * F) * (v * F)) := by unfold DD; push_cast; ring
    rw [this]; field_simp

/-- Theorem M for given keys. -/
lemma core_gate (hv : 0 < v) (hF : 0 < F) (hC : 0 < C) (hE : Expands K s (DD v F)) (hst : 2 * t + 1 ≤ s) (hs : v * F ≤ s) (hdeg : ∀ p, deg K univ p ≤ t)
    (hβ : β ≤ 1 / 36) (L : ℕ → GLayer m) (hL : ∀ t, (L t).Fan F) :
    ∃ (W : ℕ → UG C P → Fin C × Fin P → ℝ) (b : ℕ → UG C P → ℝ), (∀ t u p, |W t u p| ≤ 6 / C) ∧ (∀ t u, |b t u| ≤ 3) ∧
      ∀ A : Finset (Fin m), (∀ t, (runs L A t).card ≤ v) → ∀ i (x e : Fin C × Fin P → ℝ), x = ideal K L A i → Harmless t β e →
        layerOut RG (W i) (b i) (fun p => x p + e p) = ideal K L A (i + 1) := by
  have hw := fun i τ p b => core_cert hv hF hC hE hst (srcG K (L i) τ p b) ((card_srcG K (L i) τ p b).trans (hdeg p))
  choose w hw using hw
  refine ⟨fun t u q => w t u.2.1 u.1 false q + 2 * w t u.2.1 u.1 true q, fun _ u => -((u.2.2.1 : ℕ) + 1 : ℝ) + bias u.2.2.2, fun t u p => ?_, fun t u => ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    have h1 := (hw t u.2.1 u.1 false).small p
    have h2 := (hw t u.2.1 u.1 true).small p
    calc _ ≤ 2 / (C : ℝ) + 2 * (2 / C) := by gcongr
      _ = 6 / C := by ring
  · exact_mod_cast bias_abs u.2.2.1 u.2.2.2
  · intro A hA i x e hx he
    subst hx
    exact gate_step K hdeg (L i) (w i) (hw i) (hA i) (near_of (ideal_err hv hF hE hs hL hA i) he) (core_budget hv hC hβ)

lemma traj_ideal {L : ℕ → GLayer m} {W : ℕ → UG C P → Fin C × Fin P → ℝ} {b : ℕ → UG C P → ℝ} {A : Finset (Fin m)}
    (h : ∀ i (x e : Fin C × Fin P → ℝ), x = ideal K L A i → Harmless t β e → layerOut RG (W i) (b i) (fun p => x p + e p) = ideal K L A (i + 1))
    {e : ℕ → Fin C × Fin P → ℝ} (he : ∀ i, Harmless t β (e i)) (i : ℕ) : traj RG W b e (st K A) i = ideal K L A i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [traj]; exact h i _ _ ih (he i)

end Core

/-- **Theorems L and M.** For `v` active features and gates in which every feature is used at most `F` times there is, for every number `m` of features,
one format: a vector `φ j` of zeros and ones for every feature, with `d ≤ c (√m + 1)(log₂ m + 3)` numbers, and two fixed linear maps. The state of a set
of features is the sum of their vectors. One layer of ReLU units per step, with small weights, then runs

* every sequence of reshufflings, exactly, and
* every sequence of layers of two-input gates, up to an error of total size at most `C / 96`, where every vector has `C` ones.

Before every step an error of size up to `1 / (c (√m + 1))` may be added to every number of the state. It has no effect on any later state. -/
theorem one_layer_per_step (v F : ℕ) (hv : 0 < v) (hF : 0 < F) : ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∃ (C P : ℕ) (φ : Fin m → Fin C × Fin P → ℝ)
    (R₁ : Fin C × Fin P → UP C P v → ℝ) (R₂ : Fin C × Fin P → UG C P → ℝ),
    0 < C ∧ C * P ≤ c * (Nat.sqrt m + 1) * (Nat.log 2 m + 3) ∧
    (∀ j p, φ j p = 0 ∨ φ j p = 1) ∧ (∀ j, ∑ p, φ j p = C) ∧ (∀ p u, |R₁ p u| ≤ 2) ∧ (∀ p u, |R₂ p u| ≤ 2) ∧
    (∀ π : ℕ → Equiv.Perm (Fin m), ∃ (W : ℕ → UP C P v → Fin C × Fin P → ℝ) (b : ℕ → UP C P v → ℝ),
      (∀ t u p, |W t u p| ≤ 2 / C) ∧ (∀ t u, |b t u| ≤ v) ∧
      ∀ A : Finset (Fin m), A.card ≤ v → ∀ e : ℕ → Fin C × Fin P → ℝ, (∀ t p, |e t p| ≤ 1 / (c * (Nat.sqrt m + 1))) →
        ∀ t, traj R₁ W b e (fun p => ∑ j ∈ A, φ j p) t = fun p => ∑ j ∈ moved π A t, φ j p) ∧
    ∀ L : ℕ → GLayer m, (∀ t, (L t).Fan F) → ∃ (W : ℕ → UG C P → Fin C × Fin P → ℝ) (b : ℕ → UG C P → ℝ),
      (∀ t u p, |W t u p| ≤ 6 / C) ∧ (∀ t u, |b t u| ≤ 3) ∧
      ∀ A : Finset (Fin m), (∀ t, (runs L A t).card ≤ v) → ∀ e : ℕ → Fin C × Fin P → ℝ, (∀ t p, |e t p| ≤ 1 / (c * (Nat.sqrt m + 1))) →
        ∀ t, traj R₂ W b e (fun p => ∑ j ∈ A, φ j p) t = traj R₂ W b (fun _ _ => 0) (fun p => ∑ j ∈ A, φ j p) t ∧
          ∑ p, |traj R₂ W b e (fun p => ∑ j ∈ A, φ j p) t p - ∑ j ∈ runs L A t, φ j p| ≤ C / 96 ∧
          ∀ k, (k ∈ runs L A t → 3 / 4 * (C : ℝ) ≤ ∑ p, φ k p * traj R₂ W b e (fun p => ∑ j ∈ A, φ j p) t p) ∧
            (k ∉ runs L A t → ∑ p, φ k p * traj R₂ W b e (fun p => ∑ j ∈ A, φ j p) t p ≤ 1 / 4 * (C : ℝ)) := by
  have hvF : 0 < v * F := Nat.mul_pos hv hF
  have hD1 := DD_ge (v := v) hF
  have hT0 : 0 < TT v F := by unfold TT; omega
  refine ⟨cc v F, by unfold cc; omega, fun m hm => ?_⟩
  obtain ⟨K, hE, hdeg⟩ := setup (DD v F) (v * F + 2) m (by omega) (by omega) hm
  have hr1 : 1 ≤ Nat.sqrt m + 1 := by omega
  have hdeg' : ∀ p, deg K univ p ≤ TT v F * (Nat.sqrt m + 1) := fun p => (hdeg p).le
  have hs1 : 2 * (TT v F * (Nat.sqrt m + 1)) + 1 ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by unfold TT; nlinarith
  have hs2 : v * F ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by nlinarith
  have hs3 : 2 ≤ (2 * (20 * DD v F + (v * F + 2)) + (v * F + 2)) * (Nat.sqrt m + 1) := by nlinarith
  have hC : 0 < DD v F * (Nat.log 2 m + 3) := Nat.mul_pos (by omega) (by omega)
  have hTr : (0 : ℝ) < TT v F := by exact_mod_cast hT0
  have hcc : (144 * TT v F : ℝ) ≤ cc v F := by
    unfold cc; push_cast; nlinarith [show (0 : ℝ) ≤ DD v F * (6 * DD v F * (2 * TT v F + (v * F + 2))) by positivity]
  have hcc0 : (0 : ℝ) < cc v F := by linarith
  have hrr : (0 : ℝ) < (Nat.sqrt m : ℝ) + 1 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (cc v F * (Nat.sqrt m + 1)) := by positivity
  have hε : 4 * ((TT v F * (Nat.sqrt m + 1) : ℕ) : ℝ) * (1 / (cc v F * (Nat.sqrt m + 1))) ≤ 1 / 36 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcc hrr.le]
  refine ⟨_, _, vec K, RP v, RG, hC, ?_, fun j p => ?_, fun j => ?_, fun p u => ?_, RG_abs, fun π => ?_, fun L hL => ?_⟩
  · calc _ = DD v F * (6 * DD v F * (2 * TT v F + (v * F + 2))) * (Nat.sqrt m + 1) * (Nat.log 2 m + 3) := by unfold TT; ring
      _ ≤ _ := by gcongr; unfold cc; omega
  · unfold vec; split_ifs <;> simp
  · have := sum_vec K (fun _ => 1) j; simpa [val] using this
  · unfold RP sg; split_ifs <;> norm_num
  · obtain ⟨W, b, h1, h2, h3⟩ := core_perm hv hF hC hE hs1 hdeg' (β := 1 / 36) (by norm_num) le_rfl π
    exact ⟨W, b, h1, h2, fun A hA e he => h3 A hA e fun i => harmless_of_le hε0 hε (he i)⟩
  · obtain ⟨W, b, h1, h2, h3⟩ := core_gate hv hF hC hE hs1 hs2 hdeg' (β := 1 / 36) le_rfl L hL
    refine ⟨W, b, h1, h2, fun A hA e he t => ?_⟩
    have e1 : traj RG W b e (st K A) t = ideal K L A t := traj_ideal (h3 A hA) (fun i => harmless_of_le hε0 hε (he i)) t
    have e2 : traj RG W b (fun _ _ => 0) (st K A) t = ideal K L A t := traj_ideal (h3 A hA) (fun _ => harmless_of_le hε0 hε (fun _ => by simpa using hε0)) t
    have hx := ideal_err hv hF hE hs2 hL hA t
    change traj RG W b e (st K A) t = traj RG W b (fun _ _ => 0) (st K A) t ∧ ∑ p, |traj RG W b e (st K A) t p - st K (runs L A t) p| ≤ _ ∧
      ∀ k, (k ∈ runs L A t → _ ≤ ∑ p, vec K k p * traj RG W b e (st K A) t p) ∧ (k ∉ runs L A t → ∑ p, vec K k p * traj RG W b e (st K A) t p ≤ _)
    rw [e1, e2]
    exact ⟨rfl, hx, fun k => read hE hs3 hD1 hv (hA t) hx k⟩

end SuperGap.One
