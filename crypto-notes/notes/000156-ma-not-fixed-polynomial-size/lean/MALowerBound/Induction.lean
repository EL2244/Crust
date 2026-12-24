import MALowerBound.Induction.Circuits

/-!
# Small circuits along a sequence of polynomials (Proposition 9.3)

This is the induction of Figure 1. If the polynomials so far have small circuits, then they have descriptions, so a slow
algorithm learns them all and evaluates the next one. Its input is short, so a circuit for one language in NP compresses
it. That gives a circuit for the next polynomial, as small as the earlier ones.
-/

namespace MALowerBound.Family

open Complexity

/-- **Proposition 9.3.** For every family there are a language `U` in NP and a constant `c` with this property. Let `U`,
padded with `s`, have a circuit of size `t` at a length `n` a little above `m + M² + I`, where `s` is a little above
`t`. Then all the polynomials for `m` have circuits of size `c t log s`, over a field of size polynomial in `s`.

The paper has `t = n ^ k` and `s` about `n ^ (k + 1)`. The padding `s` pays for the running time and does not count
toward the length `n`. -/
theorem small_circuits {W : World} (𝓕 : Family W) : ∃ U ∈ NPWith W.O, ∃ c, ∀ m n t s,
    c * (m + 𝓕.M m ^ 2 + 𝓕.I m + 1) * (s.log2 + 1) ^ 2 ≤ n → n ≤ s → c * (s.log2 + 1) * t ≤ s →
    InSize (gatesWith W.A t) (atLengthPadded U n s) t →
    ∃ κ, 3 * 𝓕.I m * 𝓕.D m ≤ 2 ^ (κ + 1) ∧ 2 ^ κ ≤ s ^ c ∧
      ∀ i ≤ 𝓕.I m, HasCircuit W.A (𝓕.f m κ i) (c * (s.log2 + 1) * t) := by
  obtain ⟨U, hU, a, compress⟩ := 𝓕.circuit_for_algorithm
  obtain ⟨b, short⟩ := 𝓕.exists_short
  refine ⟨U, hU, a + b, fun m n t s fits le room circuit => ?_⟩
  replace fits : (a + b) * 𝓕.inputLength m s ≤ n := by rwa [mul_assoc] at fits
  obtain ⟨field, -, point, -⟩ := short (a + b) (by omega) m s (fits.trans le)
  refine ⟨_, (𝓕.parameters m s).large, field, fun i => ?_⟩
  induction i using Nat.strongRecOn with | ind i earlier =>
  intro hi
  -- The earlier polynomials have small circuits, and so descriptions. So the algorithm evaluates this one,
  obtain ⟨ρ, evaluates⟩ := 𝓕.algorithm_correct m s hi fun j hj =>
    ((earlier j hj (by omega)).mono room).hasDescription (by omega) (by omega)
  -- and whatever it evaluates has a small circuit.
  exact evaluates ▸ compress (a + b) (by omega) m n t s fits le circuit ρ i hi

end MALowerBound.Family
