import SeededPolynomialPin.OpeningHalfInteractive
import SeededPolynomialPin.RigidSetCount
/-! Soundness of the opening with eps1 = (w/Q)^ρ C(n,A) / C(A*-ρ, k+r). -/
open Polynomial Finset EvaluationGadget
set_option linter.unusedSectionVars false
namespace OneTreeOpening
variable {B F ι : Type} [Field B] [Field F] [Algebra B F] [Fintype F] {w : ℕ} {α : Type} [Fintype α]
  {B2 Ω : Type} [Field B2] [Algebra B B2] [Fintype B2] [Fintype ι] [Fintype Ω]
open Classical in
theorem opening_sound_sharp {π : Par B F ι} {lr : List ℕ} {r As : ℕ} (hπ : π.OK lr (Fintype.card ι))
    (h1 : π.mu * π.H + 2 * r + 1 ≤ As) (h2 : π.mu * π.H + 3 * r ≤ As)
    (hw : 0 < w) (U : Fin w → ι → B) (U0 : ι → B2) {θ : α → F} (hθ : LinearIndependent B θ)
    (rf : Idx lr → Fin w) (rp rm : α → Fin w)
    (hcov : ∀ i, (∃ t, rf t = i) ∨ (∃ j, rp j = i) ∨ ∃ j, rm j = i)
    (g : (Fin (r + 1) → B2 × B2) → B2[X])
    (a : (Fin (r + 1) → B2 × B2) → Ω → Idx lr → ℕ → F) (c0 : (Fin (r + 1) → B2 × B2) → Ω → F)
    (P : (Fin (r + 1) → B2 × B2) → Ω → Prover B F) :
    (∑ s, (∑ ω, if (g s).degree < (π.mu * π.H + r : ℕ) ∧ ¬ ∃ q, Extracts π.pt (π.mu * π.H) r As U
          (SeededPinCounts.agree π.pt U U0 s (g s)) rf (a s ω) (c0 s ω) q
        then acc π (P s ω) U (SeededPinCounts.agree π.pt U U0 s (g s)) θ rf rp rm (a s ω) (c0 s ω) else 0)
        / Fintype.card Ω) / Fintype.card (Fin (r + 1) → B2 × B2) ≤
      ((w : ℚ) / Fintype.card B2) ^ (r + 1) * (Fintype.card ι).choose (π.mu * π.H + 2 * r + 1)
          / (As - (r + 1)).choose (π.mu * π.H + r)
        + ((((lr.map fun R => 2 * (R - 1)).sum + 3 : ℕ) : ℚ) / Fintype.card F
        + (((π.lg.map fun R => 2 * (R - 1)).sum : ℕ) / (Fintype.card F : ℚ)
        + (((r + π.H - 1 : ℕ) : ℚ) / #π.Fo
        + (((max As (π.kTot + r) - 1 : ℕ) : ℚ) / Fintype.card ι) ^ π.t))) := by
  refine (avg_le univ {s | SeededPinCounts.Bad π.pt U U0 (π.mu * π.H) r As s} _ _ _ (by positivity) le_rfl
    (fun s => avg_const univ _ 1 zero_le_one fun ω => ?_)
    fun s _ hs => avg_const univ _ _ (by positivity) fun ω => ?_).trans (add_le_add ?_ le_rfl)
  · split_ifs
    · exact valRows_const π _ _ 1 zero_le_one (fun A _ => qVal_le_one π A) _ _ _ _ _ _ _ _
    · exact zero_le_one
  · split_ifs with hc
    · refine after_g hπ _ hw U _ hθ rf rp rm hcov (fun hA => ?_) _ _ hc.2
      by_contra hno
      exact hs (mem_filter.2 ⟨mem_univ _, g s, hc.1, hA, hno⟩)
    · positivity
  · have h := SeededPinCounts.pin_sharp hπ.pt U U0 (π.mu * π.H) r As h1 h2 (iy := id) Function.injective_id
      (ia := id) Function.injective_id
    have e : Fintype.card B2 + (w - 1) * Fintype.card B2 = w * Fintype.card B2 := by
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [e] at h
    have hQ : (0 : ℚ) < Fintype.card B2 := by exact_mod_cast Fintype.card_pos
    have hC : (0 : ℚ) < (As - (r + 1)).choose (π.mu * π.H + r) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hcard : (#(univ : Finset (Fin (r + 1) → B2 × B2)) : ℚ)
        = (Fintype.card B2 * Fintype.card B2) ^ (r + 1) := by simp
    rw [hcard, div_le_div_iff₀ (by positivity) hC]
    have h' : (#{s | SeededPinCounts.Bad π.pt U U0 (π.mu * π.H) r As s} : ℚ) * (As - (r + 1)).choose (π.mu * π.H + r)
        ≤ (w * Fintype.card B2) ^ (r + 1) * (Fintype.card ι).choose (π.mu * π.H + 2 * r + 1) := by
      exact_mod_cast h
    refine h'.trans (le_of_eq ?_)
    have : ((w : ℚ) * Fintype.card B2) = w / Fintype.card B2 * (Fintype.card B2 * Fintype.card B2) := by
      field_simp
    rw [this, mul_pow]; ring
end OneTreeOpening
#print axioms OneTreeOpening.opening_sound_sharp
