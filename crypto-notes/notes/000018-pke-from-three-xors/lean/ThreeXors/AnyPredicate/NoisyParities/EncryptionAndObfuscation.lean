import ThreeXors.AnyPredicate.NoisyParities.CompositionStep
import ThreeXors.AnyPredicate.NoisyParities.HardnessOfHintProblem
import ThreeXors.AnyPredicate.NoisyParities.HardnessOfListingKeys
import ThreeXors.AnyPredicate.NoisyParities.LabelsFromNoisySamples
import ThreeXors.AnyPredicate.NoisyParities.LengthDoublingGenerator
import ThreeXors.AnyPredicate.NoisyParities.LookupsAsProducts
import ThreeXors.AnyPredicate.NoisyParities.LoweringTheAdvantage
import ThreeXors.AnyPredicate.NoisyParities.PadsFromRounds
import ThreeXors.AnyPredicate.NoisyParities.PolynomialAndSubexponentialSecurity
import ThreeXors.AnyPredicate.NoisyParities.RepeatedComposition
import ThreeXors.AnyPredicate.NoisyParities.RoundOfDecomposition
import ThreeXors.AnyPredicate.NoisyParities.SecurityOfOneLevel
import ThreeXors.AnyPredicate.NoisyParities.SortingNoisySamples
import ThreeXors.AnyPredicate.NoisyParities.SplittingSparseErrors
import ThreeXors.AnyPredicate.NoisyParities.TranslatingGeneratorAssumption
import ThreeXors.AnyPredicate.NoisyParities.WeakPseudorandomFunction
import ThreeXors.AnyPredicate.NoisyParities.WordFromNoisyBits
import ThreeXors.GeneralTheorem.Parameters.EncryptionAndObfuscation
import ThreeXors.PublicKeys.CircuitFamilies.EncodingsFromPads
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscationFromEncodings

/-! # Noisy parities give encryption and obfuscation

This file puts the steps together (`machines` and `families`). It also supplies the one that remains, the uniform table
at which the rounds start (`baseSt`).

This belongs to step 8 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke

/-- The steps give the two theorems. Apply `core` to the general theorem for circuit families, for obfuscators and for
encryption, and pass from one length to all. -/
theorem schemes_and_families_of_steps (I : ParityAssumptionTranslates) (Wi : GeneratorAssumptionTranslates)
    (Sh : FewerParitiesLowerAdvantage) (H : ParitiesMakeHintHard) (Ch : CompositionGivesLookups)
    (ba : NoisyTwoPartBaseAndMono) (ro : RoundLengthensAddress) (Pa : NoisyTwoPartGivesPads) (De : DecSt) :
    GivesSchemes ∧ GivesCircuitFamilies := by
  -- Supply the two-part decomposition and the reduction of the number of factors, as in the main proof.
  have co {κ : Type} {Concl : κ → ℕ → ℕ → Prop} (En : Pke.Schemes.ThreeObjectsGive Concl) : Core Concl :=
    core
      (Halving.mergeSt (Halving.refSt (Halving.rectSt (Halving.maskSt Halving.stepSt)) (Halving.longSt Halving.tileSt)))
      (gameSt Halving.startSt Halving.halveSt Halving.roundsSt)
      (Halving.playersSt Halving.startSt Halving.halveSt Halving.roundsSt) Ch ba ro Pa De En
  -- The circuit families come from compressing encodings.
  have io : Pke.Schemes.ThreeObjectsGive CircuitObfuscation.Enc := by
    obtain ⟨E, hE, h⟩ := Pke.WeakPrfs.Lin.three_objects_give_encodings
    refine ⟨E, hE, fun x => (h x).imp fun j₀ h j hj g g2 gg => ?_⟩
    obtain ⟨C, Y, c, f, m₀, C0, Y0, h⟩ := h j hj g g2 gg
    exact ⟨C, Y, c, f, m₀, C0, Y0, fun m hm β _ hy => h m hm β hy⟩
  refine ⟨rows I Wi Sh H ?_,
    rows I Wi Sh H (fromSrc (co io) (fun _ => CircuitObfuscation.shortObfuscation_of_polynomial_encodings)
      fun _ _ _ => CircuitObfuscation.obfuscation_of_subexponential_encodings)⟩
  -- The schemes in polynomial time: the obfuscators and the encryption scheme, restated in the working definitions.
  exact ((fromSrc (A := True) (co (Pke.Schemes.engineObf (Pke.Schemes.paired Pke.Schemes.scaleU)))
    (fun _ _ => trivial) Schemes.pubEnd).and
    (fromSrc (co (Pke.Schemes.engineCca (Pke.Schemes.paired Pke.Schemes.scaleU)))
       (fun c => (Schemes.ccaEnd c).1) fun c => (Schemes.ccaEnd c).2)).imp
    (fun h => Schemes.enc_of (fun _ _ h => ⟨Nat.pow_pos h, Nat.le_refl _⟩) h.2)
    fun ⟨⟨⟨U, _, N, p, q, h⟩, O, _, N', p', q', h'⟩, e⟩ =>
      ⟨⟨U, N, p, q, fun t ht =>
          Adversaries.prob_not (h t ht).2 fun _ g => Schemes.hides_mono g (Nat.two_pow_pos t) (Schemes.four t)⟩,
        ⟨O, N', p', q', fun t ht =>
          ⟨(h' t ht).2.1, Schemes.hides_mono (h' t ht).2.2 (Nat.two_pow_pos t) (Schemes.four t)⟩⟩,
        Schemes.enc_of (fun _ t _ => ⟨Nat.two_pow_pos t, Schemes.four t⟩) e⟩

/-! ## The table at which the rounds start -/

section
open Finset Pke.Keys Pke.WeakPrfs.Lin Classical

theorem pr_le_of_never_holds {Ω : Type} [Finite Ω] [Nonempty Ω] {E : Ω → Prop} (h : ∀ ω, ¬E ω) {p : ℝ} (hp : 0 ≤ p) :
    (unif Ω).pr E ≤ p := by
  rw [Law.pr_eq]
  exact Law.ex_le_const _ fun ω => by rw [ite_eq_right (h ω)]; exact hp

/-- A uniform table is in two parts without errors. The referee has one product for each address, its indicator times
the entry, and the players have none. -/
theorem noisyTwoPart_uniform_table (N f z s M : ℕ) : NoisyTwoPart N f 1 0 N z s M 0 := by
  refine ⟨Unit, inferInstance, inferInstance, Unit, inferInstance, inferInstance,
    V N → (Unit → V f) → F2, inferInstance, inferInstance, Empty, inferInstance, V N, inferInstance,
    fun _ σ => σ, fun _ _ j => j.elim, fun _ j x _ => if x = j then 1 else 0, fun _ σ j y => σ j y,
    by simp, by simp, by simp, fun O _ _ => .of_law_eq ?_, fun _ _ j => j.elim,
    fun w x y => pr_le_of_never_holds (fun σ e => e ?_) (by positivity)⟩
  -- The secret is the table itself, so the rows are uniform.
  · exact law_bijective
      (⟨fun ω p => ω.2 p.2.2 p.1 p.2.1, fun g => ((), fun o x y => g (x, y, o)), fun _ => rfl, fun _ => rfl⟩ :
      Unit × (O → V N → (Unit → V f) → F2) ≃ (V N × (Unit → V f) × O → F2)).bijective
  -- Only the product for the address x is not zero.
  · rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun j _ ne => by
      beta_reduce; rw [ite_eq_right (Ne.symm ne), zero_mul]]
    beta_reduce
    rw [ite_eq_left rfl, one_mul]

/-- Start from a uniform table. The same table serves for any weaker bounds. -/
theorem baseSt : NoisyTwoPartBaseAndMono := by
  refine ⟨noisyTwoPart_uniform_table, fun N f P P' La₁ La₁' La₂ La₂' z z' s s' M M' ε ε' hP h1 h2 hz hs hM he H => ?_⟩
  obtain ⟨Pl, i1, i2, W, i3, i4, Sec, i5, i6, J₁, i7, J₂, i8, F, h, E, Wt, a1, a2, a3, a4, a5, a6⟩ := H
  exact ⟨Pl, i1, i2, W, i3, i4, Sec, i5, i6, J₁, i7, J₂, i8, F, h, E, Wt, a1.trans hP,
    a2.trans (Nat.pow_le_pow_right two_pos h1),
    a3.trans (Nat.pow_le_pow_right two_pos h2),
    fun O _ hO => (a4 O (hO.trans (Nat.pow_le_pow_right two_pos hM))).mono hs he, a5,
    fun w x y => (a6 w x y).trans (one_div_pow_le_one_div_pow_of_le one_le_two hz)⟩

end

/-! ## The theorems -/

/-- The two theorems, with every step proved. -/
theorem both : GivesSchemes ∧ GivesCircuitFamilies :=
  schemes_and_families_of_steps inSt wireSt (sharpSt cutSt) (hintFinSt walkSt levelSt cutSt testSt sortSt lockSt genSt)
    (chainSt walkSt levelSt stepSt) baseSt roundSt (padSt errSt) decSt

/-- **Noisy parities give encryption and obfuscation** in polynomial time, as does any noisy local generator together
with a hard hint problem. -/
theorem machines : GivesSchemes := both.1

/-- The same assumptions give obfuscators that are families of circuits. -/
theorem families : GivesCircuitFamilies := both.2
end NoisyParity
