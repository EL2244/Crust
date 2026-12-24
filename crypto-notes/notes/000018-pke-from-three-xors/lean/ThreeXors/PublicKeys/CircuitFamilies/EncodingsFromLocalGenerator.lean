import ThreeXors.Background.Translation.ObfuscatorsAndDescriptions
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.ThreeObjects.MatrixAndFunction.ComposingLocalGenerators

/-! # Encodings from a local generator

Section 29.5 for the obfuscators that are given by circuits. A local generator gives a lookup matrix and a shallow weak
pseudorandom function, and the matrix gives pads. So if these objects and a hard hint problem give path-hiding encodings
(`ThreeObjectsGiveEncodings`), then so do a local generator and a hard hint problem
(`local_generator_gives_encodings`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LookupMatrices
section
open Filter Finset Notions Pke.Keys Pke.NormalForm Pke.BiasedNoise.Node Pke.IndependentFactors Pke.Split
  Pke.LocalGenerators Pke.WeakPrfs.Lin Pke.BiasedNoise

/-- For all large `j`, where the setting has ω = 2^j, and all large `m`: suppose that (Pads), (Shallow) and (Hint) hold
at the scales from m to C m, at the level f (β + m). Then tree programs of size 2^m have path-hiding encodings of size
2^(c m) at the level β. The depth of the weak pseudorandom function may grow linearly in `j`, with any slope `x`. -/
def ThreeObjectsGiveEncodings : Prop :=
  ∃ E, 0 < E ∧ ∀ x, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j → ∃ C Y c f m₀, 0 < C ∧ 0 < Y ∧ ∀ m ≥ m₀, ∀ β,
    (∀ z, m ≤ z → z ≤ C * m →
      HasPads (2 ^ (E * j) * z) g (2 ^ j * z) (f * (β + m)) ∧
      (∃ D ≤ x * (j + 1), HasWeakPrf (2 ^ (E * j) * z) (x * (j + 1) * z) D (f * (β + m))) ∧
      HintHardAt (Y * z) (f * (β + m))) →
    CircuitObfuscation.Enc c m β

/-- The same conclusion follows from (Hint) and from `k`-local generators of stretch 1 + 1/d with the constant advantage
1/e, at the scales from m to C m. -/
def LocalGeneratorGivesEncodings : Prop :=
  ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ c, ∃ C Y c' f m₀, 0 < C ∧ 0 < Y ∧ ∀ m ≥ m₀, ∀ β, f * (β + m) ≤ 2 ^ m →
    (∀ u, m ≤ u → u ≤ C * m →
      (∃ p, HasLocalGenerator k u (u + u / d) p (2 ^ (f * (β + m))) (2 ^ (c * u)) (1 / e)) ∧
      HintHardAt (Y * u) (f * (β + m))) →
    CircuitObfuscation.Enc c' m β

end

open Filter Pke.LocalGenerators Pke.WeakPrfs.Lin

/-- We take the setting for which lookup matrices give pads, and get the matrix and the function at each scale from the
generators at a range of larger scales. Compare Proposition 29.14. -/
theorem local_generator_gives_encodings (pads : Halving.LookupsGivePads) (encode : ThreeObjectsGiveEncodings)
    (objects : LocalityGivesMatrix) : LocalGeneratorGivesEncodings := by
  intro k d hd
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Choose the setting. The generator is composed `e` times, so the depth of the function grows linearly in `j`.
  obtain ⟨x, hx, objects⟩ := objects k d hd
  obtain ⟨E, hE, encode⟩ := encode
  obtain ⟨j₀, encode⟩ := encode (x * (E + 4))
  obtain ⟨j, hj, g, g2, gg, z₁, pads⟩ := pads E x j₀
  obtain ⟨e, he⟩ : ∃ e, e = E * j + 3 := ⟨_, rfl⟩
  have shallow : x * (e + 1) ≤ x * (E + 4) * (j + 1) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : (E + 4) * (j + 1) = E * j + E + 4 * j + 4 := by ring
    omega
  -- Tables at the scale z have n = X z coordinates, and need generators at the scales up to 8 n.
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (E * j) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Nat.two_pow_pos _
  have e8 : 2 ^ e = 8 * X := by rw [he, hX, pow_add]; omega
  obtain ⟨C, Y, c', f, m₀, C0, Y0, encode⟩ := encode j hj g g2 gg
  rw [← hX] at encode pads
  rw [← he] at pads
  refine ⟨x * (e + 1), by positivity, fun c => ?_⟩
  obtain ⟨F, z₀, objects⟩ := objects e c
  refine ⟨8 * X * C, Y, c', (F + 16) * (f + (F + 2) * (X * C)), m₀ + z₀ + z₁ + 1,
    by positivity, Y0, fun m hm β room H => encode m (by omega) β fun z lo hi => ?_⟩
  -- Fix a scale `z`. The level of the generators covers the losses on the way to the level `L`.
  replace pads := pads z (by omega)
  have top : 8 * X * z ≤ 8 * X * C * m := by rw [mul_assoc _ C]; exact Nat.mul_le_mul_left _ hi
  have zn : z ≤ X * z := Nat.le_mul_of_pos_left _ X0
  have e1 : 8 * X * z = 8 * (X * z) := mul_assoc ..
  have nb : X * z ≤ X * C * (β + m) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_left _ (by omega)))
  have split : (F + 16) * (f + (F + 2) * (X * C)) * (β + m) =
      (F + 16) * (f * (β + m) + (F + 2) * (X * C * (β + m))) := by ring
  rw [split] at room H
  generalize f * (β + m) = L at *
  generalize X * C * (β + m) = w at *
  generalize hn : X * z = n at *
  have Fn : (F + 2) * n ≤ (F + 2) * w := Nat.mul_le_mul_left _ nb
  have ex : (F + 2) * n = F * n + 2 * n := by ring
  have level_le : F * (n + L + n) ≤ (F + 16) * (L + (F + 2) * w) := Nat.mul_le_mul (by omega) (by omega)
  have room_le : 16 * (n + L + F * n) ≤ (F + 16) * (L + (F + 2) * w) := Nat.mul_le_mul (by omega) (by omega)
  -- The generators give the matrix and the function, and the matrix gives pads.
  obtain ⟨⟨K, hK, look⟩, D, hD, prf⟩ := objects z (by omega) n (n + L) zn (by rw [e8]; omega)
    (room_le.trans (room.trans (pw lo)))
    fun u a b => (H u (by omega) (by omega)).1.imp fun p G =>
      G.mono le_rfl (pw level_le) le_rfl (le_of_eq (by first | (push_cast; done) | (push_cast; rfl) | norm_cast))
  exact ⟨pads K hK L (n + L) look le_rfl,
    ⟨D, hD.trans shallow, (prf.mono (by omega)).wide (Nat.mul_le_mul_right _ shallow)⟩,
    (H z lo (by omega)).2.mono (by omega)⟩

end Pke.LookupMatrices
