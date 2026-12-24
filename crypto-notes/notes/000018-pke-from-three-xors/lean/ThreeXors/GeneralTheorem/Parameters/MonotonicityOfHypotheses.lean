import ThreeXors.IndependentFactors.ShallowCircuit.ShallowLabelsFromHypotheses

/-! # Weakening the hypotheses

The hypotheses (Shallow) and (Hint) of Definition 29.5, which are `HasWeakPrf` and `HintHardAt`, persist when the
security level is lowered. -/

open scoped Classical

namespace Pke.Kdm

variable {S S' : ℕ}

/-- A circuit that solves the hint problem with size S and advantage 1/S also does so for every larger S. -/
theorem hintSolved_mono {n s : ℕ} (h : Notions.HintSolved n s S) (pos : 0 < S) (le : S ≤ S') :
    Notions.HintSolved n s S' :=
  let ⟨r, A, circ, h⟩ := h
  ⟨r, A, fun ω => hasCircuit_mono (circ ω) le, fun g x =>
    (add_le_add le_rfl (one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 le))).trans (h g x)⟩

end Pke.Kdm

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs.Lin
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Pke.BiasedNoise.Node

/-- Losing a factor 2^x in the advantage lowers the level by x. -/
theorem lossx {x L L' : ℕ} (h : x + L ≤ L') : ((2 ^ x : ℕ) : ℝ) * lv L' ≤ lv L := by
  unfold lv
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two h

/-- (Shallow) persists at lower levels. -/
theorem HasWeakPrf.mono {n w D L L' : ℕ} (h : HasWeakPrf n w D L) (le : L' ≤ L) : HasWeakPrf n w D L' :=
  let ⟨κ, π, f, a, b, c, d, e⟩ := h
  ⟨κ, π, f, a, b, c, d, e.mono (Nat.pow_le_pow_right two_pos le) (lv_le le)⟩

/-- (Shallow) persists when the bound 2^w on keys, evaluation points and circuits grows. -/
theorem HasWeakPrf.wide {n w w' D L : ℕ} (h : HasWeakPrf n w D L) (le : w ≤ w') : HasWeakPrf n w' D L :=
  let ⟨κ, π, f, a, b, c, d, e⟩ := h
  have p := Nat.pow_le_pow_right (n := 2) two_pos le
  ⟨κ, π, f, a.trans p, b.trans p, c.mono le_rfl p, d.mono p, e⟩

/-- (Hint) persists at lower levels. -/
theorem HintHardAt.mono {y L L' : ℕ} (h : HintHardAt y L) (le : L' ≤ L) : HintHardAt y L' := fun g =>
  h (Kdm.hintSolved_mono g (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos le))

end Pke.WeakPrfs.Lin
