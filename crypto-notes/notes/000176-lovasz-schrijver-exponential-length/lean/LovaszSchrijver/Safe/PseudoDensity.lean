import LovaszSchrijver.Juntas
import Shared.Probability.Part

/-!
# Safe assignments and the pseudo-expectation (Section 5.1)

A pseudo-density takes both signs, but to anyone who reads at most `D` coordinates it looks like the uniform
distribution on the safe assignments to them.
-/

noncomputable section

namespace LSLowerBound
open Finset
open scoped Classical

/-- A signed density `ν`, bounded by `N`, whose marginal on any `D` coordinates is uniform on the safe assignments. -/
structure PseudoDensity (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) (N : ℝ) where
  ν : (ι → Bool) → ℝ
  /-- The restriction of the point to the set of coordinates is safe. -/
  Safe : Finset ι → (ι → Bool) → Prop
  bounded : ∀ z, |ν z| ≤ N
  safe_empty : ∀ z, Safe ∅ z
  safe_congr : ∀ {U z z'}, (∀ i ∈ U, z i = z' i) → Safe U z → Safe U z'
  safe_mono : ∀ {U U' z}, U ⊆ U' → Safe U' z → Safe U z
  marginal : ∀ U : Finset ι, #U ≤ D → ∃ c : ℝ, 1 ≤ c ∧ ∀ z : ι → Bool,
    ((unif (ι → Bool)).ex fun z' => ν fun i => if i ∈ U then z i else z' i) = if Safe U z then c else 0

namespace PseudoDensity
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D l : ℕ} {N : ℝ} (P : PseudoDensity ι D N)
variable {U U' : Finset ι} {f g r J : (ι → Bool) → ℝ} {z : ι → Bool}

/-- The pseudo-expectation. -/
def pE (f : (ι → Bool) → ℝ) : ℝ := (unif (ι → Bool)).ex fun z => P.ν z * f z

theorem pE_congr (h : ∀ z, f z = g z) : P.pE f = P.pE g := congrArg _ (funext h)

theorem pE_add (f g : (ι → Bool) → ℝ) : (P.pE fun z => f z + g z) = P.pE f + P.pE g := by
  simp only [pE, mul_add, Law.ex_add]

theorem pE_sub (f g : (ι → Bool) → ℝ) : (P.pE fun z => f z - g z) = P.pE f - P.pE g := by
  simp only [pE, mul_sub, Law.ex_sub]

theorem pE_const_mul (c : ℝ) (f : (ι → Bool) → ℝ) : (P.pE fun z => c * f z) = c * P.pE f := by
  simp only [pE, mul_left_comm _ c, Law.ex_const_mul]

/-- The pseudo-expectation of a local function is its average over the safe assignments. -/
theorem pE_local (hU : #U ≤ D) (hf : DependsOn f U) :
    ∃ c : ℝ, 1 ≤ c ∧ P.pE f = (unif (ι → Bool)).ex fun z => (if P.Safe U z then c else 0) * f z := by
  obtain ⟨c, hc, marginal⟩ := P.marginal U hU
  refine ⟨c, hc, ?_⟩
  rw [pE, ← ex_unif_comp (law_piecewise (K := fun _ : ι => Bool) (· ∈ U)) fun z => P.ν z * f z, ex_unif_pair,
    Law.ex_comm]
  refine Law.ex_congr _ fun z => ?_
  rw [← marginal, ← Law.ex_mul_const]
  exact Law.ex_congr _ fun z' => congrArg _ (hf fun i hi => ite_eq_left hi)

theorem pE_eq_zero (hU : #U ≤ D) (hf : DependsOn f U) (h : ∀ z, P.Safe U z → f z = 0) : P.pE f = 0 := by
  obtain ⟨c, -, e⟩ := P.pE_local hU hf
  rw [e, Law.ex_congr _ (ψ := fun _ => 0) fun z => by by_cases hz : P.Safe U z <;> simp [hz, h z], Law.ex_const]

/-- A safe assignment to `U` has pseudo-probability at least `2 ^ (-#U)`. -/
theorem le_pE (hU : #U ≤ D) (hf : DependsOn f U) (nonneg : ∀ z, 0 ≤ f z) (z : ι → Bool) :
    (if P.Safe U z then f z else 0) ≤ 2 ^ #U * P.pE f := by
  obtain ⟨c, hc, e⟩ := P.pE_local hU hf
  have agree : ((unif (ι → Bool)).pr fun z' => ∀ i ∈ U, z' i = z i) = (1 / 2) ^ #U := by
    rw [unif_pi, Law.pr_pi_forall_mem _ U fun i b => b = z i]
    simp [pr_unif_eq]
  have : (1 / 2) ^ #U * (if P.Safe U z then f z else 0) ≤ P.pE f := by
    rw [e, ← agree, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun z' => ?_
    have h0 : 0 ≤ (if P.Safe U z' then c else 0) * f z' := mul_nonneg (by split_ifs <;> linarith) (nonneg z')
    by_cases same : ∀ i ∈ U, z' i = z i
    · by_cases safe : P.Safe U z
      · rw [ite_eq_left same, ite_eq_left safe, ite_eq_left (P.safe_congr (fun i hi => (same i hi).symm) safe), hf same]
        exact mul_le_mul_of_nonneg_right hc (nonneg z)
      · rwa [ite_eq_right safe, mul_zero]
    · rwa [ite_eq_right same, zero_mul]
  rwa [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at this

theorem pE_nonneg (hJ : ConicalJunta l J) (hl : l ≤ D) : 0 ≤ P.pE J := by
  induction hJ with
  | @piece f U hU hf nonneg =>
    have : 0 ≤ 2 ^ #U * P.pE f :=
      le_trans (by split_ifs; exacts [nonneg _, le_rfl]) (P.le_pE (hU.trans hl) hf nonneg fun _ => false)
    exact nonneg_of_mul_nonneg_right this (by positivity)
  | add _ _ hf hg => rw [pE_add]; exact add_nonneg hf hg

theorem pE_pos (hU : #U ≤ D) (hf : DependsOn f U) (nonneg : ∀ z, 0 ≤ f z) (safe : P.Safe U z) (pos : 0 < f z) :
    0 < P.pE f :=
  pos_of_mul_pos_right (pos.trans_le ((ite_eq_left safe).ge.trans (P.le_pE hU hf nonneg z))) (by positivity)

/-- A safe assignment has a safe extension to any few more coordinates. -/
theorem exists_safe_extension (safe : P.Safe U z) (small : #U + #U' ≤ D) :
    ∃ z', (∀ i ∈ U, z' i = z i) ∧ P.Safe U' z' := by
  by_contra! none
  have dep : DependsOn (fun z' : ι → Bool => if ∀ i ∈ U, z' i = z i then (1 : ℝ) else 0) U := fun σ τ e =>
    if_congr (forall₂_congr fun i hi => by rw [e i hi]) rfl rfl
  refine (P.pE_pos (by omega) dep (fun _ => by split_ifs <;> norm_num) safe (by simp)).ne' ?_
  exact P.pE_eq_zero ((card_union_le U U').trans small) (dep.mono (by simp)) fun z' h =>
    ite_eq_right fun same => none z' same (P.safe_mono subset_union_right h)

/-- Where a conical junta is positive, one of its pieces is. If that piece is safe, the pseudo-expectation is positive. -/
theorem _root_.LSLowerBound.ConicalJunta.exists_witness (hJ : ConicalJunta l J) (hl : l ≤ D) (pos : 0 < J z) :
    ∃ U : Finset ι, #U ≤ l ∧ ∀ P : PseudoDensity ι D N, P.Safe U z → 0 < P.pE J := by
  induction hJ with
  | piece U hU hf nonneg => exact ⟨U, hU, fun P safe => P.pE_pos (hU.trans hl) hf nonneg safe pos⟩
  | @add f g hf hg ihf ihg =>
    simp only [pE_add]
    rcases lt_or_ge 0 (f z) with h | h
    · obtain ⟨U, hU, H⟩ := ihf h
      exact ⟨U, hU, fun P safe => add_pos_of_pos_of_nonneg (H P safe) (P.pE_nonneg hg hl)⟩
    · obtain ⟨U, hU, H⟩ := ihg (by linarith [show 0 < f z + g z from pos])
      exact ⟨U, hU, fun P safe => add_pos_of_nonneg_of_pos (P.pE_nonneg hf hl) (H P safe)⟩

/-! ## Factors that keep the unsafe terms level -/

/-- An unsafe term on at most `l` coordinates still has pseudo-expectation zero after multiplication by `r`. -/
def Level (l : ℕ) (r : (ι → Bool) → ℝ) : Prop :=
  ∀ (U : Finset ι) (g : (ι → Bool) → ℝ), #U ≤ l → DependsOn g U → (∀ z, P.Safe U z → g z = 0) →
    (P.pE fun z => r z * g z) = 0

variable {P}

theorem Level.sub_one (h : P.Level l r) (hl : l ≤ D) : P.Level l fun z => r z - 1 := fun U g hU dep zero => by
  simp only [sub_mul, one_mul, pE_sub, h U g hU dep zero, P.pE_eq_zero (hU.trans hl) dep zero, sub_zero]

/-- **Terms that cannot cancel.** If `r` keeps the unsafe terms level, then only the safe terms of a conical junta are
left, and on these a factor that is small on average has a small effect. -/
theorem Level.abs_pE_mul_le (h : P.Level l r) (hl : l ≤ D) (hN : 2 ^ l ≤ N) (hJ : ConicalJunta l J) :
    |P.pE fun z => r z * J z| ≤ N ^ 2 * ((unif (ι → Bool)).ex fun z => |r z|) * P.pE J := by
  induction hJ with
  | @piece f U hU dep nonneg =>
    have N0 : 0 ≤ N := le_trans (by positivity) hN
    have drop := h U (fun z => f z - if P.Safe U z then f z else 0) hU (fun σ τ e => by
      simp only [dep e, show P.Safe U σ ↔ P.Safe U τ from
        ⟨P.safe_congr e, P.safe_congr fun i hi => (e i hi).symm⟩]) fun z safe => by simp [safe]
    simp only [mul_sub, pE_sub, sub_eq_zero] at drop
    have small (z) : |if P.Safe U z then f z else 0| ≤ N * P.pE f := by
      rw [abs_of_nonneg (by split_ifs; exacts [nonneg z, le_rfl])]
      exact (P.le_pE (hU.trans hl) dep nonneg z).trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ one_le_two hU).trans hN) (P.pE_nonneg (.piece U hU dep nonneg) hl))
    rw [drop, ← Law.ex_const_mul, ← Law.ex_mul_const]
    refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun z => ?_)
    rw [abs_mul, abs_mul]
    calc _ ≤ N * (|r z| * (N * P.pE f)) := by gcongr; exacts [P.bounded z, small z]
      _ = _ := by ring
  | add _ _ hf hg =>
    simp only [mul_add, pE_add]
    exact (abs_add_le _ _).trans (add_le_add hf hg)

end PseudoDensity
end LSLowerBound
