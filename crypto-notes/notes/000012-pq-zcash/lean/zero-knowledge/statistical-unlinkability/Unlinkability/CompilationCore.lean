import Unlinkability.CosetLeafDefs
import Unlinkability.Pinsker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
/-! Compilation theorem, core: real run vs ideal run, KL + Pinsker, sharp constant. -/
set_option linter.unusedSectionVars false
namespace HashProofs.CompileCore
open Finset
section leaf
variable {M V K Z : Type*} [AddCommGroup M] [Fintype M] [Fintype V] [Fintype K] [Fintype Z]
  [DecidableEq Z] [Nonempty V] (T : K → V → M) (h : M × V → Z)

theorem cardV_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos

theorem Pk_nonneg (k m z) : 0 ≤ Pk T h k m z := by unfold Pk; positivity
theorem P0_nonneg (z) : 0 ≤ P0 h z := by unfold P0; positivity

theorem Pk_eq (k m z) :
    Pk T h k m z = ∑ s : V, (if h (m + T k s, s) = z then 1 else 0) / (Fintype.card V : ℝ) := by
  unfold Pk; rw [← sum_div]; simp

theorem sum_Pk_mul (k m) (g : Z → ℝ) :
    ∑ z, Pk T h k m z * g z = (∑ s : V, g (h (m + T k s, s))) / (Fintype.card V : ℝ) := by
  simp only [Pk_eq, sum_mul]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (h (m + T k s, s))]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sum_Pk (k m) : ∑ z, Pk T h k m z = 1 := by
  have := sum_Pk_mul T h k m (fun _ => 1)
  simpa [(cardV_pos (V := V)).ne'] using this

theorem sum_P0 : ∑ z, P0 h z = 1 := by
  unfold P0
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := h) (s := univ) (t := univ) (by simp)]
  have : (0 : ℝ) < Fintype.card (M × V) := by exact_mod_cast Fintype.card_pos
  rw [card_univ, div_self this.ne']

theorem chi2_eq (k m) :
    chi2 (Pk T h k m) (P0 h) = ∑ z, Pk T h k m z * (Pk T h k m z / P0 h z - 1) := by
  unfold chi2
  have : ∀ z, (Pk T h k m z - P0 h z) ^ 2 / P0 h z
      = Pk T h k m z * (Pk T h k m z / P0 h z - 1) - Pk T h k m z + P0 h z := by
    intro z
    by_cases hz : P0 h z = 0
    · simp [hz, Pk_eq_zero_of_P0 T h k m z hz]
    · field_simp; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, sum_Pk, sum_P0]; ring

/-- conditional law of the salt given (key, leaf, digest); uniform off the support -/
noncomputable def cond (k : K) (m : M) (z : Z) (s : V) : ℝ :=
  if Pk T h k m z = 0 then 1 / (Fintype.card V : ℝ)
  else (if h (m + T k s, s) = z then 1 else 0) / (Fintype.card V : ℝ) / Pk T h k m z

theorem cond_nonneg (k m z s) : 0 ≤ cond T h k m z s := by
  have := Pk_nonneg T h k m z
  unfold cond; split_ifs <;> positivity

theorem sum_cond (k m z) : ∑ s, cond T h k m z s = 1 := by
  unfold cond
  by_cases hz : Pk T h k m z = 0
  · simp [hz, (cardV_pos (V := V)).ne']
  · simp only [hz, ite_false]
    rw [← sum_div, ← Pk_eq, div_self hz]

theorem Pk_mul_cond (k m z s) : Pk T h k m z * cond T h k m z s
    = (if h (m + T k s, s) = z then 1 else 0) / (Fintype.card V : ℝ) := by
  unfold cond
  by_cases hz : Pk T h k m z = 0
  · have h2 := hz
    rw [Pk_eq, sum_eq_zero_iff_of_nonneg (fun s _ => by split_ifs <;> positivity)] at h2
    rw [hz, h2 s (mem_univ _)]; simp
  · simp only [hz, ite_false]; field_simp
end leaf

section main
variable {J M V K K0 Z W Ω : Type*} [Fintype K0] [Fintype J] [DecidableEq J] [AddCommGroup M] [Fintype M]
  [Fintype V] [Fintype K] [Fintype Z] [DecidableEq Z] [DecidableEq V] [Nonempty V] [Nonempty K]
  [Fintype Ω] [Nonempty Ω]

/-- salts revealed: those of the opened leaves -/
def mask (O : J → Bool) (s : J → V) : J → Option V := fun j => if O j then some (s j) else none

theorem sum_prod_one (a : J → V → ℝ) (ha : ∀ j, ∑ v, a j v = 1) :
    ∑ s : J → V, ∏ j, a j (s j) = 1 := by
  rw [← Fintype.prod_sum]; simp [ha]

theorem mask_sum (O : J → Bool) (a : J → V → ℝ) (F : (J → Option V) → ℝ) :
    ∑ s : J → V, (∏ j, a j (s j)) * F (mask O s)
     = ∑ t : J → Option V, (∏ j, ∑ v, a j v *
        (if (if O j then some v else none) = t j then 1 else 0)) * F t := by
  simp only [Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (mask O s)]
  · simp [mask]
  · intro t _ ht
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
    rw [prod_eq_zero (mem_univ j), zero_mul]
    rw [if_neg (fun e => hj e.symm), mul_zero]
  · simp

theorem mask_congr (O : J → Bool) (a b : J → V → ℝ) (ha : ∀ j, ∑ v, a j v = 1)
    (hb : ∀ j, ∑ v, b j v = 1) (hab : ∀ j, O j → a j = b j) (F : (J → Option V) → ℝ) :
    ∑ s : J → V, (∏ j, a j (s j)) * F (mask O s) = ∑ s : J → V, (∏ j, b j (s j)) * F (mask O s) := by
  rw [mask_sum, mask_sum]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : O j
  · rw [hab j hj]
  · simp only [hj, Bool.false_eq_true, ite_false, ← sum_mul, ha, hb]

/-- A compiled prover (fixed x, w). k = all public keys/nonces, r = IOP coins, s = salts,
d = all leaf digests.  Roots, node hashes, challenges and grinding are arbitrary functions of
(k, d, messages), absorbed in f and view. -/
structure Prover (T : K0 → V → M) (key : J → K → K0) (h : J → M × V → Z) (opened : W → J → Bool)
    (ans : W → J → M) (Ω : Type*) [Fintype Ω] where
  /-- leaf contents (may depend on digests, through earlier challenges) -/
  f : K → Ω → (J → Z) → J → M
  /-- digest vector of the real run -/
  D : K → Ω → (J → V) → (J → Z)
  /-- IOP view (messages, challenges, answers, abort flags) when the digests are d -/
  view : K → Ω → (J → Z) → W
  /-- D is the unique solution of the commitment equations (follows from causality) -/
  hD : ∀ k r s d, D k r s = d ↔ ∀ j, h j (f k r d j + T (key j k) (s j), s j) = d j
  /-- in the real run (key of leaf j, leaf j, salt j) is uniform -/
  hU : ∀ j (g : K0 → M → V → ℝ),
    (∑ k, ∑ r, ∑ s : J → V, g (key j k) (f k r (D k r s) j) (s j))
        / (Fintype.card K * Fintype.card Ω * Fintype.card (J → V))
      = (∑ t, ∑ m, ∑ v, g t m v) / (Fintype.card K0 * Fintype.card M * Fintype.card V)
  /-- opened leaves are part of the view -/
  hans : ∀ k r d j, opened (view k r d) j → ans (view k r d) j = f k r d j

variable {T : K0 → V → M} {key : J → K → K0} {h : J → M × V → Z} {opened : W → J → Bool} {ans : W → J → M}

/-- acceptance probability of test φ on the real output (keys, ALL digests, view, opened salts) -/
noncomputable def Prover.real (P : Prover T key h opened ans Ω)
    (φ : K → (J → Z) → W → (J → Option V) → ℝ) : ℝ :=
  (∑ k, ∑ r, ∑ s : J → V, φ k (P.D k r s) (P.view k r (P.D k r s))
      (mask (opened (P.view k r (P.D k r s))) s))
    / (Fintype.card K * Fintype.card Ω * Fintype.card (J → V))

noncomputable def psi (T : K0 → V → M) (key : J → K → K0) (h : J → M × V → Z) (opened : W → J → Bool)
    (φ : K → (J → Z) → W → (J → Option V) → ℝ) (k : K) (d : J → Z) (v : W) (m : J → M) : ℝ :=
  ∑ s : J → V, (∏ j, cond T (h j) (key j k) (m j) (d j) (s j)) * φ k d v (mask (opened v) s)

/-- ideal run: d_j ~ h_j(U) independent; opened salts sampled from (k, view, d) only -/
noncomputable def Prover.ideal (P : Prover T key h opened ans Ω)
    (φ : K → (J → Z) → W → (J → Option V) → ℝ) : ℝ :=
  (∑ k, ∑ d : J → Z, (∏ j, P0 (h j) (d j)) *
      ((∑ r, psi T key h opened φ k d (P.view k r d) (ans (P.view k r d))) / Fintype.card Ω))
    / Fintype.card K

theorem Prover.change (P : Prover T key h opened ans Ω) (k r) (G : (J → Z) → (J → V) → ℝ) :
    (∑ s, G (P.D k r s) s) / Fintype.card (J → V)
     = ∑ d : J → Z, (∏ j, Pk T (h j) (key j k) (P.f k r d j) (d j)) *
        ∑ s : J → V, (∏ j, cond T (h j) (key j k) (P.f k r d j) (d j) (s j)) * G d s := by
  simp only [mul_sum, ← mul_assoc, ← prod_mul_distrib, Pk_mul_cond]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (P.D k r s)]
  · have := (P.hD k r s _).mp rfl
    simp [this]; ring
  · intro d _ hd
    have : ¬ ∀ j, h j (P.f k r d j + T (key j k) (s j), s j) = d j :=
      fun e => hd ((P.hD k r s d).mpr e).symm
    obtain ⟨j, hj⟩ := not_forall.mp this
    rw [prod_eq_zero (mem_univ j), zero_mul]
    simp [hj]
  · simp

theorem Prover.change' (P : Prover T key h opened ans Ω) (k r) (G : (J → Z) → ℝ) :
    (∑ s, G (P.D k r s)) / Fintype.card (J → V)
     = ∑ d : J → Z, (∏ j, Pk T (h j) (key j k) (P.f k r d j) (d j)) * G d := by
  rw [P.change k r (fun d _ => G d)]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul, sum_prod_one (fun j v => cond T (h j) (key j k) (P.f k r d j) (d j) v)
    (fun j => sum_cond _ _ _ _ _), one_mul]

theorem prod_log_le (p q : J → ℝ) (c : ℝ) (hc : 0 < c) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hac : ∀ j, q j = 0 → p j = 0) :
    (∏ j, p j) / c * Real.log (((∏ j, p j) / c) / ((∏ j, q j) / c))
      ≤ (∏ j, p j) / c * ∑ j, (p j / q j - 1) := by
  by_cases h0 : ∏ j, p j = 0
  · simp [h0]
  have hp' : ∀ j, 0 < p j := fun j =>
    lt_of_le_of_ne (hp j) (fun e => h0 (prod_eq_zero (mem_univ j) e.symm))
  have hq' : ∀ j, 0 < q j := fun j =>
    lt_of_le_of_ne (hq j) (fun e => (hp' j).ne' (hac j e.symm))
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (prod_nonneg fun j _ => hp j) hc.le)
  rw [div_div_div_cancel_right₀ hc.ne', ← prod_div_distrib,
    Real.log_prod (fun j _ => (div_pos (hp' j) (hq' j)).ne')]
  exact sum_le_sum fun j _ => Real.log_le_sub_one_of_pos (div_pos (hp' j) (hq' j))

theorem Prover.leaf_avg (P : Prover T key h opened ans Ω) (j : J) :
    ∑ k, ∑ r, ∑ d : J → Z, (∏ j, Pk T (h j) (key j k) (P.f k r d j) (d j))
        / (Fintype.card K * Fintype.card Ω)
        * (Pk T (h j) (key j k) (P.f k r d j) (d j) / P0 (h j) (d j) - 1) = avgChi2 T (h j) := by
  unfold avgChi2
  have hU := P.hU j (fun t m v =>
    Pk T (h j) t m (h j (m + T t v, v)) / P0 (h j) (h j (m + T t v, v)) - 1)
  have hD : ∀ k r s, h j (P.f k r (P.D k r s) j + T (key j k) (s j), s j) = P.D k r s j :=
    fun k r s => (P.hD k r s _).mp rfl j
  simp only [hD] at hU
  have e1 : ∀ k r, ∑ d : J → Z, (∏ j, Pk T (h j) (key j k) (P.f k r d j) (d j))
        / (Fintype.card K * Fintype.card Ω)
        * (Pk T (h j) (key j k) (P.f k r d j) (d j) / P0 (h j) (d j) - 1)
      = (∑ s, (Pk T (h j) (key j k) (P.f k r (P.D k r s) j) (P.D k r s j)
          / P0 (h j) (P.D k r s j) - 1))
         / (Fintype.card K * Fintype.card Ω * Fintype.card (J → V)) := by
    intro k r
    rw [mul_comm _ (Fintype.card (J → V) : ℝ), ← div_div,
      P.change' k r (fun d => Pk T (h j) (key j k) (P.f k r d j) (d j) / P0 (h j) (d j) - 1),
      sum_div]
    exact sum_congr rfl fun d _ => by ring
  have e2 : ∀ t m, chi2 (Pk T (h j) t m) (P0 (h j)) = (∑ v,
      (Pk T (h j) t m (h j (m + T t v, v)) / P0 (h j) (h j (m + T t v, v)) - 1))
      / Fintype.card V := fun t m => by
    rw [chi2_eq, sum_Pk_mul T (h j) t m (fun z => Pk T (h j) t m z / P0 (h j) z - 1)]
  simp only [e1, e2, ← sum_div]
  rw [hU]; ring

/-- Real versus ideal, L1 form. -/
theorem Prover.real_ideal (P : Prover T key h opened ans Ω)
    (φ : K → (J → Z) → W → (J → Option V) → ℝ)
    (h0 : ∀ k d v t, 0 ≤ φ k d v t) (h1 : ∀ k d v t, φ k d v t ≤ 1) :
    (P.real φ - P.ideal φ) ^ 2 ≤ (∑ j, avgChi2 T (h j)) / 2 := by
  have cK := cardV_pos (V := K)
  have cO := cardV_pos (V := Ω)
  have cS := cardV_pos (V := J → V)
  have hc : (0 : ℝ) < Fintype.card K * Fintype.card Ω := mul_pos cK cO
  have hcond : ∀ k (m : J → M) (d : J → Z) (s : J → V),
      0 ≤ ∏ j, cond T (h j) (key j k) (m j) (d j) (s j) :=
    fun k m d s => prod_nonneg fun j _ => cond_nonneg _ _ _ _ _ _
  have pk := pinsker (X := K × Ω × (J → Z))
    (fun x => (∏ j, Pk T (h j) (key j x.1) (P.f x.1 x.2.1 x.2.2 j) (x.2.2 j))
        / (Fintype.card K * Fintype.card Ω))
    (fun x => (∏ j, P0 (h j) (x.2.2 j)) / (Fintype.card K * Fintype.card Ω))
    (fun x => psi T key h opened φ x.1 x.2.2 (P.view x.1 x.2.1 x.2.2) (P.f x.1 x.2.1 x.2.2))
    (fun x => div_nonneg (prod_nonneg fun j _ => Pk_nonneg _ _ _ _ _) hc.le)
    (fun x => div_nonneg (prod_nonneg fun j _ => P0_nonneg _ _) hc.le)
    (by
      have : ∀ k r, ∑ d : J → Z, (∏ j, Pk T (h j) (key j k) (P.f k r d j) (d j)) = 1 := by
        intro k r
        have := P.change' k r (fun _ => 1)
        simp only [mul_one, sum_const, card_univ, nsmul_eq_mul, div_self cS.ne'] at this
        exact this.symm
      simp only [Fintype.sum_prod_type, ← sum_div, this]
      simp [hc.ne'])
    (by
      have : ∑ d : J → Z, (∏ j, P0 (h j) (d j)) = 1 := by
        rw [← Fintype.prod_sum]; simp [sum_P0]
      simp only [Fintype.sum_prod_type, ← sum_div, this]
      simp [hc.ne'])
    (fun x hx => by
      rcases div_eq_zero_iff.mp hx with e | e
      · obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp e
        have := prod_eq_zero
          (f := fun j => Pk T (h j) (key j x.1) (P.f x.1 x.2.1 x.2.2 j) (x.2.2 j)) (mem_univ j)
          (Pk_eq_zero_of_P0 T (h j) _ _ _ hj)
        exact div_eq_zero_iff.mpr (Or.inl this)
      · exact absurd e hc.ne')
    (fun x => sum_nonneg fun s _ => mul_nonneg (hcond _ _ _ _) (h0 _ _ _ _))
    (fun x => by
      refine le_trans (sum_le_sum fun s _ => mul_le_of_le_one_right (hcond _ _ _ _) (h1 _ _ _ _)) ?_
      exact (sum_prod_one (fun j v => cond T (h j) (key j x.1) (P.f x.1 x.2.1 x.2.2 j) (x.2.2 j) v)
        (fun j => sum_cond _ _ _ _ _)).le)
  simp only [Fintype.sum_prod_type] at pk
  have er : P.real φ = ∑ k, ∑ r, ∑ d : J → Z, (∏ j, Pk T (h j) (key j k) (P.f k r d j) (d j))
        / (Fintype.card K * Fintype.card Ω) * psi T key h opened φ k d (P.view k r d) (P.f k r d) := by
    unfold Prover.real psi
    simp only [sum_div (s := (univ : Finset K)), sum_div (s := (univ : Finset Ω))]
    refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
    rw [mul_comm, ← div_div,
      P.change k r (fun d s => φ k d (P.view k r d) (mask (opened (P.view k r d)) s)), sum_div]
    exact sum_congr rfl fun d _ => by ring
  have ei : P.ideal φ = ∑ k, ∑ r, ∑ d : J → Z, (∏ j, P0 (h j) (d j))
        / (Fintype.card K * Fintype.card Ω) * psi T key h opened φ k d (P.view k r d) (P.f k r d) := by
    unfold Prover.ideal
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun d _ => ?_
    have : ∀ r, psi T key h opened φ k d (P.view k r d) (ans (P.view k r d))
        = psi T key h opened φ k d (P.view k r d) (P.f k r d) := fun r =>
      mask_congr _ (fun j v => cond T (h j) (key j k) (ans (P.view k r d) j) (d j) v)
        (fun j v => cond T (h j) (key j k) (P.f k r d j) (d j) v)
        (fun j => sum_cond _ _ _ _ _) (fun j => sum_cond _ _ _ _ _)
        (fun j hj => by rw [P.hans k r d j hj]) _
    simp only [this, ← mul_sum]; ring
  rw [er, ei]
  refine le_trans pk (div_le_div_of_nonneg_right ?_ (by norm_num))
  simp only [← P.leaf_avg]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun r _ => ?_
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_sum]
  exact prod_log_le (fun j => Pk T (h j) (key j k) (P.f k r d j) (d j)) (fun j => P0 (h j) (d j)) _ hc
    (fun j => Pk_nonneg _ _ _ _ _) (fun j => P0_nonneg _ _) (fun j => Pk_eq_zero_of_P0 _ _ _ _ _)

/-- The ideal law depends only on the law of the view given (k, d). -/
theorem Prover.ideal_eq {Ω' : Type*} [Fintype Ω'] (P : Prover T key h opened ans Ω)
    (P' : Prover T key h opened ans Ω')
    (hW : ∀ k d (g : W → ℝ), (∑ r, g (P.view k r d)) / Fintype.card Ω
      = (∑ r, g (P'.view k r d)) / Fintype.card Ω')
    (φ : K → (J → Z) → W → (J → Option V) → ℝ) : P.ideal φ = P'.ideal φ := by
  unfold Prover.ideal
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
  rw [hW k d (fun v => psi T key h opened φ k d v (ans v))]

/-- Compilation theorem, core: with per-leaf bound ε, real is within sqrt(N ε / 2) of ideal. -/
theorem Prover.compile_core (P : Prover T key h opened ans Ω) (ε : ℝ)
    (hε : ∀ j, avgChi2 T (h j) ≤ ε) (φ : K → (J → Z) → W → (J → Option V) → ℝ)
    (h0 : ∀ k d v t, 0 ≤ φ k d v t) (h1 : ∀ k d v t, φ k d v t ≤ 1) :
    |P.real φ - P.ideal φ| ≤ Real.sqrt (Fintype.card J * ε / 2) := by
  apply Real.abs_le_sqrt
  refine le_trans (P.real_ideal φ h0 h1) (div_le_div_of_nonneg_right ?_ (by norm_num))
  refine le_trans (sum_le_sum fun j _ => hε j) (by simp)

theorem Prover.compile_two_provers {Ω' : Type*} [Fintype Ω'] [Nonempty Ω'] (P : Prover T key h opened ans Ω)
    (P' : Prover T key h opened ans Ω')
    (hW : ∀ k d (g : W → ℝ), (∑ r, g (P.view k r d)) / Fintype.card Ω
      = (∑ r, g (P'.view k r d)) / Fintype.card Ω') (ε : ℝ)
    (hε : ∀ j, avgChi2 T (h j) ≤ ε) (φ : K → (J → Z) → W → (J → Option V) → ℝ)
    (h0 : ∀ k d v t, 0 ≤ φ k d v t) (h1 : ∀ k d v t, φ k d v t ≤ 1) :
    |P.real φ - P'.real φ| ≤ 2 * Real.sqrt (Fintype.card J * ε / 2) := by
  have a := P.compile_core ε hε φ h0 h1
  have b := P'.compile_core ε hε φ h0 h1
  rw [← P.ideal_eq P' hW φ] at b
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2]
end main
end HashProofs.CompileCore
#print axioms HashProofs.CompileCore.Prover.real_ideal
#print axioms HashProofs.CompileCore.Prover.compile_core
#print axioms HashProofs.CompileCore.Prover.compile_two_provers
