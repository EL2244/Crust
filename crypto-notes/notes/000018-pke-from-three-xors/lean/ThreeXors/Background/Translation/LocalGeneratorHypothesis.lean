import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Background.Translation.PositionsFromStrings
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples
import ThreeXors.ThreeObjects.MatrixAndFunction.ComposingLocalGenerators

/-! # The hypothesis of a local generator

The working statement `Local.LocalGenerator` assumes k-local generators with a public index (Definition 12.30), from 2^u
to 2^(u + u/d) bits. This file puts it in the form that the proof uses (`HasLocalGenerator`), where key bits and outputs
are indexed by strings. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.LookupMatrices
open Filter Pke.LocalGenerators Pke.Keys Pke.IndependentFactors Pke.WeakPrfs ThreeXors.Bridge ThreeXors.Split

/-- The hypothesis gives, for all large u and every j that the relation L allows, a generator with an index map of size
2^(cu) that fools circuits of size 2^j up to 1/e. -/
theorem hasLocalGenerator_of_hypothesis {k d c e : ℕ} {L : ℕ → ℕ → Prop} : Local.LocalGenerator k d c e L →
    ∃ N, ∀ u ≥ N, ∀ j, L u j → ∃ p, HasLocalGenerator k u (u + u / d) p (2 ^ j) (2 ^ (c * u)) (1 / e) := by
  rintro ⟨N, H⟩
  classical
  refine ⟨N, fun u hu j hj => ?_⟩
  obtain ⟨p, place, P, circ, sec⟩ := H u hu
  -- Number the key bits and the outputs by strings, in any way.
  obtain ⟨eu⟩ : Nonempty (V u ≃ Fin (2 ^ u)) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨em⟩ : Nonempty (V (u + u / d) ≃ Fin (2 ^ (u + u / d))) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  choose idx hidx using fun z : V k => List.get_of_mem ((ThreeXors.full_bits k).2 z)
  refine ⟨p, fun w i j => eu.symm (place w (em i) j), fun w i z => P w (em i) z, ?_, ?_⟩
  -- The new index map is a projection of the old one.
  · let pr (y : Fin (2 ^ (u + u / d)) × (Fin k × Fin (2 ^ u) ⊕ Fin (ThreeXors.bits k).length) → F2) :
        (V (u + u / d) → Fin k → V u → F2) × (V (u + u / d) → V k → F2) :=
      (fun i j x => y (em i, .inl (j, eu x)), fun i z => y (em i, .inr (idx z)))
    have hpr : IsProj pr := by fun_prop
    refine (hpr.comp_circ (circ_iff.1 circ)).congr fun w => Prod.ext ?_ ?_
    · funext i j x
      exact if_congr (Equiv.symm_apply_eq eu) rfl rfl
    · funext i z
      exact congrArg (P w (em i)) (hidx z).symm
  -- Permuting the key bits and the outputs keeps the generator pseudorandom.
  · have s1 := (fools_iff (X := fun w s i => P w i fun a => s (place w i a))).1 (sec j hj)
    have l1 : (law fun q : V p × V (2 ^ (u + u / d)) =>
        ((q.1, fun i => q.2 (em i)) : V p × (V (u + u / d) → F2))) = unif _ :=
      law_bijective ((Equiv.refl _).prodCongr (Equiv.arrowCongr em.symm (.refl F2))).bijective
    have l2 : (law fun q : V p × (V u → F2) => ((q.1, fun i => q.2 (eu.symm i)) : V p × V (2 ^ u))) = unif _ :=
      law_bijective ((Equiv.refl _).prodCongr (Equiv.arrowCongr eu (.refl F2))).bijective
    exact ((s1.map_proj (by fun_prop) l1).comp_key l2).mono le_rfl le_rfl

/-- The same for a real number e, which the hypothesis rounds up. -/
theorem hasLocalGenerator_of_hypothesis_real {k d c : ℕ} {e : ℝ} (he : 0 < e) {L : ℕ → ℕ → Prop}
    (h : Local.LocalGenerator k d c ⌈e⌉₊ L) :
    ∃ N, ∀ u ≥ N, ∀ j, L u j → ∃ p, HasLocalGenerator k u (u + u / d) p (2 ^ j) (2 ^ (c * u)) (1 / e) :=
  let ⟨N, H⟩ := hasLocalGenerator_of_hypothesis h
  ⟨N, fun u hu j hj =>
    (H u hu j hj).imp fun _ G => G.mono le_rfl le_rfl le_rfl (one_div_le_one_div_of_le he (Nat.le_ceil e))⟩

end Pke.LookupMatrices
