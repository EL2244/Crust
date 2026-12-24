import ThreeXors.PuncturedKeys.AnyNotion.FromPublicString
import ThreeXors.GeneralTheorem.ExplicitTree.SchemesForAllSettings
import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding

/-! # A scheme for every setting

The general construction (Theorem 29.11(a)) gives a scheme for each setting (W, j) and each scale m, on the tree of the
paper. Here it is carried out for any notion of security that survives packaging. This folder serves other papers, and
the theorems of this one do not need it. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Pke.GeneralProof
open Pke.Cca Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif Pke.Schemes

/-- A polynomial-time family of schemes in which all keys but a fraction 2^(-2^m) are correct, and which satisfy P at
each level β ≤ 2^m for which the hypothesis H holds. -/
def SchemesWith (P : Notion) {ι : Type} (e : ι → Unif.Tree) (m : ι → ℕ) (H : ι → ℕ → Prop) : Prop :=
  ExistsUCca e fun i _ _ _ _ E => E.Correct (lv (2 ^ m i)) ∧ ∀ β ≤ 2 ^ m i, H i β → P.Holds E (2 ^ β) (lv β)

/-- There is a scheme for each setting and scale. It meets the notion at the level β if the hypothesis holds at both
scales, at the level a (β + n), where n is the number of coordinates. -/
theorem schemes_for_all_settings {P : Notion} (chain : P.FromChain) (two_scales : TwoScalesForAllSettings) :
    ∃ c₀ a, Generic.Large Sig.ka c₀ ∧
      SchemesWith P (inp (Ok c₀) args top) (fun i => i.1.2.2) fun i β => Both i.1 (a * (β + top i.1)) := by
  obtain ⟨γ, e, n, p, ℓ, J, L, w, ok, Q, n₁, n₂, d, σ, N, c, Ω, K, K', A, R, X, G, small, k,
    ⟨hw, hn, hQ, tables, le, rows, cols, scale, hp, hJ, step⟩, rare, good, choice⟩ := two_scales
  obtain ⟨i, ω, κ, ρ, ct, E, computed, scheme⟩ := chain.of_public_string k hw hn hQ tables le rows cols scale hp hJ step
  -- The constants are chosen so that the compression saves the power i that the scheme asks for.
  obtain ⟨c₀, a, φ, best, large, hφ, facts⟩ := choice i
  refine ⟨c₀, a, large, _, _, _, _, fun x => E (φ x), computed.pull φ hφ, fun x => ?_⟩
  obtain ⟨long, coordinates, level, short, saving, secure⟩ := facts x
  have pos : 0 < n (φ x) := by
    rw [coordinates]
    exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (Nat.two_pow_pos _)))
      (lt_of_lt_of_le (by decide) (large.2.1.trans x.2.2))
  -- The encoding is correct and compresses enough, so the scheme is correct without any hypothesis.
  obtain ⟨correct, safe⟩ := scheme (φ x) (ℓ (φ x)) pos (rare _)
    (fun y => le_trans (Nat.add_le_add_left (Nat.two_pow_pos _) _) (short y))
    fun y h => let ⟨_, decodes, points, compresses, _⟩ := good ⟨⟨φ x, y⟩, h⟩
      ⟨(Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.two_pow_pos _) _) i).trans (saving y h), decodes, points,
        compresses⟩
  refine ⟨(correct fun y h => (good ⟨⟨φ x, y⟩, h⟩).1).trans (four_parts_le (by dsimp only; omega)), fun β hβ hyp => ?_⟩
  -- Under the hypothesis, the encoding and the generator are secure, and so is the scheme.
  obtain ⟨fine, below⟩ := secure β hyp
  refine P.mono (safe (L (φ x)) β (le_trans (Nat.mul_le_mul_left i (by omega)) level)
    fun y h => (good ⟨⟨φ x, y⟩, h⟩).2.2.2.2 fine).2 ?_
  -- Bad public strings add at most 2^-(β + 1) to the advantage.
  have errors := four_parts_le (J := J (φ x)) (x := β + 1) (by dsimp only at hβ; omega)
  have halves : lv (β + 1) + lv (β + 1) = lv β := NoisyTools.err_add_err β
  have : (0 : ℝ) ≤ 1 / 2 ^ J (φ x) := by positivity
  linarith

end Pke.GeneralProof
