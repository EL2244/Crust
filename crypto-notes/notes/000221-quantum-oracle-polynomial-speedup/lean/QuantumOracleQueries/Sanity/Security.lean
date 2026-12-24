import QuantumOracleQueries.Remarks.Grover
import QuantumOracleQueries.Sanity.Circuits
import QuantumOracleQueries.Security
import Shared.Cryptography.Asymptotics

/-!
# The corollary about security, in use

A random oracle that doubles the length of its seed is a pseudorandom generator. The usual classical proof meets the hypothesis of
the corollary, in unlimited and in polynomial time, and the corollary then gives security against quantum queries.

The notions of security are ordered as one expects, and two simpler games show the extremes. The generator with advice is in
`Sanity/Advice`.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Cryptography Shared.Quantum

/-! ## A pseudorandom generator -/

/-- The game of a generator from `κ` bits to `2 κ`. -/
abbrev generatorFamily : GameFamily := ⟨fun κ => κ, fun κ => 2 * κ, fun κ => 2 * κ, fun κ => generatorGame κ (2 * κ)⟩

theorem generator_resists_classical_queries : generatorFamily.SecureInUnlimitedTime .classical := by
  rintro B ⟨c, few⟩
  refine (Negligible.inv_two_pow.poly_mul (m := poly c) ⟨c, fun _ => le_rfl⟩).of_le (.of_forall fun κ => ?_)
  exact (classical_advantage_le (B κ) (few κ)).trans_eq (div_eq_mul_one_div _ _)

theorem generator_resists_quantum_queries : generatorFamily.SecureInUnlimitedTime .quantum :=
  security_in_unlimited_time generatorFamily (.mul (.const 2) .id) generator_resists_classical_queries

theorem generator_resists_classical_queries_in_polyTime : generatorFamily.SecureInPolyTime .classical := by
  refine fun B efficient => generator_resists_classical_queries _ ?_
  obtain ⟨bound, polynomial, few⟩ := PBound.exists_forall_le (e := enc) (β := fun κ => BitString (2 * κ))
    efficient.sizes.ptime.snd.snd.pbound (by ptime)
  obtain ⟨c, le⟩ := polyBounded_of_pbound polynomial
  exact ⟨c, fun κ a => (few ⟨κ, a⟩).trans (le κ)⟩

theorem generator_resists_quantum_circuits : generatorFamily.SecureInPolyTime .quantum :=
  security_in_polynomial_time generatorFamily generator_resists_classical_queries_in_polyTime

/-! ## How the notions compare -/

variable {Γ : GameFamily}

/-- The converse of the corollary, in unlimited time. -/
theorem GameFamily.SecureInUnlimitedTime.classical (secure : Γ.SecureInUnlimitedTime .quantum) :
    Γ.SecureInUnlimitedTime .classical := by
  rintro B ⟨c, few⟩
  choose A queries run using fun κ a => (B κ a).exists_quantum
  simpa only [run] using secure A ⟨c, fun κ a => (queries κ a).trans (few κ a)⟩

/-- A circuit of polynomial size makes polynomially many queries. -/
theorem GameFamily.SecureInUnlimitedTime.againstCircuits (secure : Γ.SecureInUnlimitedTime .quantum) :
    Γ.SecureAgainstCircuits .quantum := by
  rintro G A ⟨c, small⟩
  choose B queries run using fun κ a => (A κ).exists_queryAlgorithm a
  simpa only [run] using
    secure B ⟨c, fun κ a => (queries κ a).trans_le ((List.countP_le_length.trans (Nat.le_add_right ..)).trans (small κ))⟩

/-- The advice may be empty. -/
theorem GameFamily.SecureWithAdvice.againstCircuits (secure : Γ.SecureWithAdvice .quantum) :
    Γ.SecureAgainstCircuits .quantum := fun G A small => by
  have rename {n m S S' : ℕ} (h : S' = S) (A : QuantumCircuit G n m S 1) :
      ∃ A' : QuantumCircuit G n m S' 1, A'.size = A.size ∧ ∀ a : BitString S, A'.run (a ∘ Fin.cast h) = A.run a := by
    subst h
    exact ⟨A, rfl, fun _ => rfl⟩
  choose A' size run using fun κ => rename (Nat.zero_add _) (A κ)
  simpa only [Fin.elim0_append, run] using
    secure G (fun _ => 0) A' (fun _ _ => Fin.elim0) (small.mono fun κ => (size κ).le) (.const 0)

/-- A circuit that is written in polynomial time has polynomial size. -/
theorem GameFamily.SecureAgainstCircuits.inPolyTime (secure : Γ.SecureAgainstCircuits .quantum) :
    Γ.SecureInPolyTime .quantum := fun G A uniform => by
  have size : PTime enc fun κ => (A κ).describe.gates.length + (A κ).describe.ancillas := by
    have := uniform.ptime
    polytime
  exact secure G A ((polyBounded_of_pbound size.pbound).mono fun κ => by
    simp [QuantumCircuit.describe, OracleCircuitAlgorithm.size])

/-! ## Two extreme cases -/

/-- The input is a position of `κ` bits, and the secret is the bit at that position. -/
abbrev lookupFamily : GameFamily := ⟨fun κ => κ, fun _ => 1, fun κ => κ, lookupGame⟩

/-- A game in which one query finds the secret is not secure, even in the weakest sense. -/
theorem lookupGame_is_insecure : ¬lookupFamily.SecureInPolyTime .quantum := by
  intro secure
  let G : AlgebraicGates := ⟨[], by simp, by simp⟩
  have described (κ : ℕ) : (lookupCircuit G κ).describe = ⟨κ, 1, κ, 1, [(none, List.range (κ + 1))], [κ]⟩ := by
    have wires : (List.ofFn fun i : Fin (κ + 1) => (finSumFinEquiv (finSumFinEquiv.symm i)).val) = List.range (κ + 1) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp only [List.getElem_ofFn, Equiv.apply_symm_apply, List.getElem_range]
    exact congrArg (fun l => (⟨κ, 1, κ, 1, [(none, l)], [κ]⟩ : Description)) wires
  have negligible := secure G (lookupCircuit G) (by simp only [described]; exact PTime.polyTime (by polytime))
  have vanishes := negligible 0
  norm_num [lookupCircuit_wins] at vanishes

/-- A secret that is independent of the input and the oracle is safe even from advice. -/
theorem independent_secret_resists_advice :
    GameFamily.SecureWithAdvice ⟨id, id, id, fun _ H => (unif Bool).map fun c => (H fun _ => false, c)⟩ .quantum := by
  have half (κ : ℕ) (A : Eavesdropper κ κ κ) :
      Game.success (fun H => (unif Bool).map fun c => (H fun _ => false, c)) A = 1 / 2 := by
    refine (Law.ex_congr _ fun H => (ex_unif Bool (A (H fun _ => false) H).mass).trans ?_).trans (Law.ex_const _ _)
    rw [Law.sum_mass, Fintype.card_bool, Nat.cast_ofNat]
  refine security_with_advice _ (PTime.polyTime (by dsimp only [id]; ptime)) fun B L advice _ _ _ => ?_
  exact (Asymptotics.superpolynomialDecay_zero _ _).congr fun κ => (sub_eq_zero.2 (half κ _)).symm

end QuantumOracleQueries
