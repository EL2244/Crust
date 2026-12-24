import ThreeXors.AnyPredicate.ToParities.BlocksForListDecoder
import ThreeXors.Background.Arithmetic.SixthPowerBelowExponential
import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.GeneralTheorem.Parameters.ConclusionsFromLocalGenerator
import ThreeXors.PublicKeys.CircuitFamilies.EncodingsFromPads
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscationFromEncodings
import ThreeXors.ThreeObjects.HintProblem.HardnessWithStretchedLabels
import ThreeXors.ThreeObjects.HintProblem.LabelsFromOutputBlocks
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CircuitForPredictor

/-! # Perfectly correct obfuscators from a local generator

The result of this folder: the assumption of Theorem 11.3(a) gives the obfuscators of Theorems 11.1(b) and 11.2(b),
which are perfectly correct and are computed by circuits (`circuit_obfuscators_from_local_generator`).

The paper gets them by fixing a good string in its polynomial-time construction. Here the steps are taken again with
circuits: a noise system (`ParametersOfNoiseSystem`), compression schemes (`ShortEncodingsFromNoise`), path-hiding
encodings (`PathHidingFromCompression`, `EncodingsFromPads`) and obfuscators (`ObfuscationFromEncodings`). -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section

open ThreeXors Filter Pke.WeakPrfs.Lin Pke.LookupMatrices in
/-- The choice of levels in the proof of Theorem 11.3. Polynomial hardness gives encodings at the level j m for every j,
and subexponential hardness gives them at the level 2^(m/s) for some s. -/
theorem CircuitObfuscation.circuit_obfuscators_of_encodings (Co : LocalGeneratorGivesEncodings) :
    CircuitObfuscation.FromLocalGenerator := fun k d hd => by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨e, he, Co⟩ := Co k d hd
  refine ⟨⌈e⌉₊, Nat.pos_of_ne_zero fun h0 => absurd (Nat.le_ceil e) (by rw [h0, Nat.cast_zero]; exact not_le.2 he),
    fun c₀ => ?_⟩
  obtain ⟨C, Y, c, f, m₀, hC, hY, core⟩ := Co c₀
  refine ⟨fun T H => ?_, fun r r' hr hr' T ⟨N', H⟩ => ?_⟩
  -- The polynomial case. The level j m needs the hypotheses at the level q m, with q = f (j + 1).
  · refine CircuitObfuscation.shortObfuscation_of_polynomial_encodings (c := c) fun j => ?_
    obtain ⟨q, hq⟩ : ∃ q, q = f * (j + 1) := ⟨_, rfl⟩
    obtain ⟨N, T⟩ := hasLocalGenerator_of_hypothesis_real he (T q)
    obtain ⟨N', H⟩ := H q
    have ev : ∀ᶠ m : ℕ in atTop, q * m ≤ 2 ^ m := by growth
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine ⟨m₀ + m₁ + N + N' + j + 1, fun m hm => ?_⟩
    have W : f * (j * m + m) = q * m := by rw [hq]; ring
    refine core m (by omega) _ (W ▸ ev m (by omega)) fun z lo hi => ?_
    have zY : z ≤ Y * z := Nat.le_mul_of_pos_left _ hY
    rw [W]
    exact ⟨T z (by omega) _ (Nat.mul_le_mul_left q lo),
      HintHardAt.mono (L := q * (Y * z)) (fun g => H _ (by omega) (Bridge.hintSolved g))
        (Nat.mul_le_mul_left _ (by omega))⟩
  -- The subexponential case. We aim for the level B = 2^(m/s), with s more than twice r and r'.
  · obtain ⟨N, T⟩ := hasLocalGenerator_of_hypothesis_real he T
    obtain ⟨s, hs⟩ : ∃ s, s = 2 * (r + r' + 1) := ⟨_, rfl⟩
    have spos : 0 < s := by omega
    have ev : ∀ᶠ m : ℕ in atTop, f * (m + 1) ≤ 2 ^ (m / s) :=
      Pke.UpExp.eventually_le_two_pow (α := 1) (by growth) (Pke.LowExp.id.div_const one_pos spos) one_pos
    obtain ⟨m₁, ev⟩ := eventually_atTop.1 ev
    refine CircuitObfuscation.obfuscation_of_subexponential_encodings (c := c)
      (N := m₀ + m₁ + N + N' + 1) spos fun m hm => ?_
    have ev := ev m (by omega)
    have B := Nat.two_pow_pos (m / s)
    -- The hypotheses hold at the level B² at every scale from m on.
    have two {ρ x : ℕ} (pos : 0 < ρ) (le : 2 * ρ ≤ s) (hx : m ≤ x) : 2 ^ (m / s) * 2 ^ (m / s) ≤ 2 ^ (x / ρ) := by
      rw [← pow_add]
      refine pow ((Nat.le_div_iff_mul_le pos).2 (le_trans ?_ ((Nat.div_mul_le_self m s).trans hx)))
      rw [← two_mul, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ le
    -- The construction needs no more than this.
    have main : f * (2 ^ (m / s) + m) ≤ 2 ^ (m / s) * 2 ^ (m / s) := by
      refine le_trans ?_ (Nat.mul_le_mul_right _ ev)
      generalize 2 ^ (m / s) = B' at *
      rw [mul_assoc, add_mul, one_mul, add_comm]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ B) _)
    refine core m (by omega) _ (main.trans (by simpa using two one_pos (by omega) le_rfl)) fun z lo hi => ?_
    have zY : z ≤ Y * z := Nat.le_mul_of_pos_left _ hY
    exact ⟨T z (by omega) _ (main.trans (two hr (by omega) lo)),
      HintHardAt.mono (L := 2 ^ (Y * z / r')) (fun g => H _ (by omega) (Bridge.hintSolved g))
        (main.trans (two hr' (by omega) (lo.trans zY)))⟩

open Pke.LookupMatrices in
/-- A local generator and a hard hint problem give obfuscation for short inputs under polynomial hardness, and for all
circuits under subexponential hardness. -/
theorem CircuitObfuscation.circuit_obfuscators_from_local_generator : CircuitObfuscation.FromLocalGenerator :=
  CircuitObfuscation.circuit_obfuscators_of_encodings (local_generator_gives_encodings
    Pke.Halving.pads_from_lookup_matrices Pke.WeakPrfs.Lin.three_objects_give_encodings locality_gives_matrix)
