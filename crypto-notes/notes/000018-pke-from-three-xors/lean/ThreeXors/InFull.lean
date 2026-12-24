import ThreeXors.GeneralTheorem
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscationFromLocalFunctions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.AnyStretch

/-! # Proofs of Theorems 11.1 to 11.3

As in Section 29.6, all three come from Theorem 11.3(a) on local generators, since Goldreich's function supplies such a
generator and a hard hint problem. The proofs below this file use their own names for the definitions of
`Statements/InFull`. -/
open scoped Classical

namespace ThreeXors.InFull
open AnyPredicate

/-- One and the same generator gives the polynomial-time schemes, and the perfectly correct obfuscators of Theorems
11.1(b) and 11.2(b), which are families of circuits. -/
theorem all_conclusions : Schemes.FromLocalGenerator PolynomialConclusions SubexponentialConclusions :=
  (GeneralTheorem.from_local_generator.and
      (A' := CircuitObfuscation.ShortObfuscation) (X' := CircuitObfuscation.Obfuscation)
      CircuitObfuscation.circuit_obfuscators_from_local_generator).imp id
    fun ⟨⟨setup, plain, encryption⟩, perfect⟩ => ⟨encryption, perfect, setup, plain⟩

/-- Local generators with a public index, as Theorem 11.3 states them, are the ones that the proofs use. The two
differ in how the index map numbers the entries of a truth table. -/
theorem LocalGeneratorsExist.localGenerator {k d c e : Nat} {L : Nat → Nat → Prop}
    (h : LocalGeneratorsExist k d c e L) : Local.LocalGenerator k d c e L := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, fun u large => ?_⟩
  obtain ⟨p, F, ⟨s, small, C, out, computes⟩, pseudorandom⟩ := h u large
  refine ⟨p, F.position, F.predicate, ⟨s, small, C, fun q => out (q.1, q.2.map id fun z => (bits k)[z]), ?_⟩,
    pseudorandom⟩
  rintro w ⟨i, ⟨a, x⟩ | z⟩
  · exact computes w (i, .inl (a, x))
  · exact computes w (i, .inr (bits k)[z])

/-- **Theorem 11.3(a).** A local generator and a hard hint problem give all the conclusions. -/
theorem from_local_generators : FromLocalGenerators := by
  intro k d hd
  obtain ⟨e, he, general⟩ := all_conclusions k d hd
  refine ⟨e, he, fun c => ⟨fun generators hints => ?_, fun r r' hr hr' generators hints => ?_⟩⟩
  · exact (general c).1 (fun j => (generators j).localGenerator)
      fun j => (hints j).imp fun _ h u hu => h u hu _ (Nat.le_refl _)
  · exact (general c).2 r r' hr hr' generators.localGenerator (hints.imp fun _ h u hu => h u hu _ (Nat.le_refl _))

/-- **Theorem 11.3(b).** If Goldreich's function is pseudorandom, then it is itself a local generator, and its random
positions make the hint problem hard. -/
theorem from_pseudorandomness : FromPseudorandomness :=
  (fromBalanced_of_fromLocalGenerator ThreeObjects.generator_and_hint_problem pseudorandom_gives_hint
    goldreich_is_local_generator all_conclusions).2

/-- **Theorems 11.1 and 11.2.** If it is one-way, then it is pseudorandom for a sum of copies of the predicate. -/
theorem from_one_wayness : FromOneWayness := one_wayness_suffices from_pseudorandomness

end ThreeXors.InFull
