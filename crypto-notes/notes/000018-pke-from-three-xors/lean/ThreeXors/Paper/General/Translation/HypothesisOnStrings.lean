import ThreeXors.Paper.General.Translation.Pads
import ThreeXors.Paper.General.Translation.Shallow
import ThreeXors.Paper.General.Statements
import ThreeXors.Paper.Translation.Assumptions

/-! # The hypothesis in the form that the proof uses -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography Bridges
variable {κ c₀ L : ℕ}

/-- A solver that reads one string gives an attacker that reads a description and labels. -/
theorem HintIsHardAt.on_strings {y : ℕ} (h : HintIsHardAt (2 ^ y) (2 ^ L)) : Generic.HintIsHard y L := by
  rintro ⟨r, A, size, solves⟩
  let answer (y : _ → F2) : Law F2 := law fun i => A i y ()
  obtain ⟨g, x, fails⟩ := h (fun p => answer (hintString p)) ⟨r, fun i p => A i (hintString p) (), fun i =>
    ((Bridges.hasCircuit_unit_iff fun y => A i y ()).1 (size i)).comp_proj selects_hintString.isProj, fun _ => rfl⟩
  refine fails.not_ge (le_success L.two_pow_pos le_rfl g x ?_)
  refine le_of_eq_of_le (by push_cast; rfl) (((Rat.cast_le (K := ℝ)).2 (solves g.flatten x)).trans_eq ?_)
  exact (((describes_finRange (r + 1)).pairs (((describes_bits _).tuples_unif 2).tuples_unif _)).prob_eq _).trans
    (Law.pr_prod' ..)

theorem Setting.Hypothesis.on_strings {s : Setting κ c₀} {z S : ℕ} (h : s.Hypothesis z S) (le : 2 ^ L ≤ S) :
    Generic.Hypothesis κ s.W s.j z L := by
  obtain ⟨pads, shallow, hint⟩ := h.mono L.two_pow_pos le
  rw [Nat.cast_pow, Nat.cast_ofNat] at pads shallow
  rw [← cast_inv, PadTree.hasPads_iff] at pads
  rw [Generic.Hypothesis, Generic.PadsAt, ← s.U_eq]
  exact ⟨pads, shallow.on_strings, hint.on_strings⟩

theorem Setting.HypothesisFor.on_strings {s : Setting κ c₀} {a m β : ℕ} (h : s.HypothesisFor a m β)
    (le : L ≤ a * (β + s.U ^ 2 * m)) : ∀ z ∈ [m, Generic.U κ s.j * m], Generic.Hypothesis κ s.W s.j z L :=
  fun z scale => (h z (s.U_eq ▸ scale)).on_strings (Nat.pow_le_pow_right two_pos le)

/-- If the hypothesis holds above all the sizes up to 2^(ℓ z), then it holds with ℓ z bits. -/
theorem Setting.HypothesisHolds.on_strings {s : Setting κ c₀} {ℓ : ℕ → ℕ}
    (h : s.HypothesisHolds (Above fun z L => L ≤ ℓ z)) : ∃ N, ∀ z ≥ N, Generic.Hypothesis κ s.W s.j z (ℓ z) := by
  refine eventually_atTop.1 (Eventually.mono h fun z ⟨S, _, holds, above⟩ => ?_)
  replace holds : s.Hypothesis (Nat.log 2 (2 ^ z)) S := holds z rfl
  rw [Nat.log_pow one_lt_two] at holds
  exact holds.on_strings (above _ le_rfl)

end ThreeXors.Paper
