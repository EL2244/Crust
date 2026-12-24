import ThreeXors.PostQuantum.ExtraGates.Lifted
import ThreeXors.PostQuantum.ExtraGates.CircuitFamilies
import ThreeXors.Quantum.ExtraGates.ComparisonWithOrdinaryCircuits

/-! # Reading the lifted theorems

The module `Lifted` calls the command `lift_to_extra_gates`. It holds copies of the theorems of
`ThreeXors/PuncturedKeys` and of their proofs, in which the attackers have the extra gates G. The copy of X is called
`LP.m1…1.X`, with a digit for each occurrence of a circuit in X. This file matches the copies with the definitions of
`AgainstGates`. Most of them agree by unfolding. -/

open scoped Classical

namespace ThreeXors.AgainstGates
open CircuitObfuscation InFull
variable {G : ExtraGates.Gates}

/-! ## The conclusions -/

/-- In the copies, the obfuscator itself is computed with an empty set of extra gates, and so by ordinary circuits. -/
theorem computedByCircuits_of_lifted {l t T : Nat} {O : Obfuscator l t}
    (h : LP.m.CircuitObfuscation.Obfuscator.Fits G O T) :
    ComputedByCircuits O T :=
  ⟨⟨h.1.1, h.1.2.1, ExtraGates.circuit_iff.1 h.1.2.2⟩, h.2.1, h.2.2.1,
    ExtraGates.circuit_iff.1 h.2.2.2⟩

/-- The copy of the conclusion on one obfuscator. -/
theorem hasObfuscator_of_lifted {l t T S : Nat} (h : LP.m1.GateRows.At G l t T S) : HasObfuscator G l t T S :=
  let ⟨O, small, keeps, hides⟩ := h
  ⟨O, computedByCircuits_of_lifted small, keeps, hides⟩

/-- The conclusion on encryption, with the gates G put in for its notion of indistinguishability. -/
theorem puncturedEncryption_of_lifted {S : Nat → Nat → Nat} (h : PuncturedEncryptionFor (@Fools G) S) :
    PuncturedEncryption G S :=
  let ⟨E, ⟨key, enc, dec⟩, secure⟩ := h
  ⟨E, key, enc, dec, fun j => (secure j).imp fun _ h t large => ⟨(h t large).1, (h t large).2.punctured⟩⟩

/-- The copy of the conclusions in the polynomial case. -/
theorem polynomial_of_lifted (h : LP.m11.PuncturedKeys.PolynomialCase G) : AgainstGates.Polynomial G := by
  obtain ⟨encryption, a, short⟩ := h
  exact ⟨puncturedEncryption_of_lifted encryption,
    shortInputObfuscators_of_each_polynomial (a := a) fun A j =>
      (short A j).imp fun _ h t large => hasObfuscator_of_lifted (h t large)⟩

/-- The copy of the conclusions in the subexponential case. -/
theorem subexponential_of_lifted (h : LP.m1111.PuncturedKeys.SubexponentialCase G) : AgainstGates.Subexponential G := by
  obtain ⟨encryption, ⟨a, N, perfect⟩, setup, plain⟩ := h
  refine ⟨puncturedEncryption_of_lifted encryption,
    perfectObfuscators_of_large_lengths (a := a) (N := N) fun t large => hasObfuscator_of_lifted (perfect t large),
    ?_, ?_⟩
  · obtain ⟨U, a, N, obf, eval, good⟩ := setup
    exact ⟨U, a, N, obf, eval,
      fun t large => ⟨fun w => computedByCircuits_of_lifted ((good t large).1 w), (good t large).2⟩⟩
  · obtain ⟨O, a, N, obf, eval, good⟩ := plain
    exact ⟨O, a, N, obf, eval, fun t large => ⟨computedByCircuits_of_lifted (good t large).1, (good t large).2⟩⟩

/-! ## The assumptions -/

/-- Our assumption on generators implies the copied one, which numbers the entries of a truth table and would even allow
extra gates in the index map. -/
theorem Generators.lifted {k d c e : Nat} {L : Nat → Nat → Prop} (h : Generators G k d c e L) :
    LP.m11.Local.LocalGenerator G k d c e L := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, fun u large => ?_⟩
  obtain ⟨p, F, ⟨s, small, C, out, computes⟩, pseudorandom⟩ := h u large
  refine ⟨p, F.position, F.predicate, ExtraGates.oracle_of_plain G (ExtraGates.hasOracleCircuit_empty_iff.2
    ⟨s, small, C, fun q => out (q.1, q.2.map id fun z => (ThreeXors.bits k)[z]), ?_⟩), pseudorandom⟩
  rintro w ⟨i, ⟨a, x⟩ | z⟩
  · exact computes w (i, .inl (a, x))
  · exact computes w (i, .inr (ThreeXors.bits k)[z])

/-! ## The theorems -/

/-- Translates the conclusions of both cases, for any assumption T. -/
theorem bothCases_of_lifted {T : (Nat → Nat → Prop) → Prop}
    (h : InBothCases (LP.m11.PuncturedKeys.PolynomialCase G) (LP.m1111.PuncturedKeys.SubexponentialCase G) T) :
    InBothCases (AgainstGates.Polynomial G) (AgainstGates.Subexponential G) T :=
  ⟨fun hard => polynomial_of_lifted (h.1 hard), fun s pos hard => subexponential_of_lifted (h.2 s pos hard)⟩

/-- The copies of the three theorems give the theorems against G. -/
theorem theorems (G : ExtraGates.Gates) : Theorems G where
  oneWayness k P m balanced stretch :=
    bothCases_of_lifted (LP.m1111111.PuncturedKeys.from_one_wayness G k P m balanced stretch)
  pseudorandomness k d hd :=
    let ⟨e, he, h⟩ := LP.m1111111.PuncturedKeys.from_pseudorandomness G k d hd
    ⟨e, he, fun P => bothCases_of_lifted (h P)⟩
  localGenerators k d hd := by
    obtain ⟨e, he, h⟩ := LP.m1111111111.PuncturedKeys.from_local_generator G k d hd
    refine ⟨e, he, fun c => ⟨fun generators hints => ?_, fun r r' hr hr' generators hints => ?_⟩⟩
    · exact polynomial_of_lifted ((h c).1 (fun j => (generators j).lifted)
        fun j => (hints j).imp fun _ hard u large => hard u large _ (Nat.le_refl _))
    · exact subexponential_of_lifted ((h c).2 r r' hr hr' generators.lifted
        (hints.imp fun _ hard u large => hard u large _ (Nat.le_refl _)))

end ThreeXors.AgainstGates
