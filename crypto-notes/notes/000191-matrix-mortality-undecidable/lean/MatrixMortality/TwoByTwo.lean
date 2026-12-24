import MatrixMortality.Statements
import MatrixMortality.TwoByTwo.Reduction
import MatrixMortality.TwoByTwo.Denominators
import MatrixMortality.TwoByTwo.Register
import Shared.Complexity.Computability.Minsky

/-!
# The theorems on 2 × 2 matrices (Section 5)

One rational number records a walk in the plane that runs a counter machine.

1. `Graph`, `Walk`: the machine halts if and only if some complete path erases all its marks (Lemma 5.2).
2. `Matrices`: a path acts as an affine map whose constant term is a weighted sum of its marks (5.2).
3. `Ties`: four primes show that this sum vanishes only if no mark is left (Lemma 5.4).
4. `Order`: a product that does not follow a path cannot succeed (Lemmas 5.6 and 5.7).
5. `Reduction`: so each question about the matrices asks whether the machine halts (Proposition 5.1).

`Denominators` passes from rational to integer matrices, and `Register` builds the automaton of Corollary 5.5. Here the
reduction is applied to the machine of Minsky's theorem, which the shared library proves.
-/

namespace MatrixMortality

open Complexity Matrix TwoByTwo

/-- **Theorem 4.2**, with Mathlib's computability. The machine halts with empty counters, as Section 7 needs. -/
theorem minsky : ∃ M : CounterMachine 2, ¬ComputablePred M.Halts ∧ ∀ n c, M.HaltsWith n c → c = 0 := by
  simpa only [computablePred_iff_isDecidable] using exists_undecidable_counterMachine

/-- **Proposition 5.1**, for every machine with two counters, with the bound `4r + 8` of Section 3. -/
theorem reduction (M : CounterMachine 2) :
    ∃ (S : Set (Mat 2 ℚ)) (u v : ℕ → Fin 2 → ℚ) (T : ℕ → Mat 2 ℚ),
      S.encard ≤ (4 * (rules M).length + 8 : ℕ) ∧ (∀ A ∈ S, 0 < A.det) ∧ Computable u ∧ Computable v ∧ Computable T ∧
      ∀ n, u n ≠ 0 ∧ v n ≠ 0 ∧ (T n).det ≠ 0 ∧ List.TFAE
        [M.Halts n, T n ∈ Subsemigroup.closure S, ∃ W ∈ Subsemigroup.closure S, W *ᵥ v n = T n *ᵥ v n,
          ∃ W ∈ Subsemigroup.closure S, u n ⬝ᵥ W *ᵥ v n = 0, Mortal (S ∪ {vecMulVec (v n) (u n)})] := by
  obtain ⟨C⟩ : Nonempty (Choices M) := inferInstance
  have mem (W : Mat 2 ℚ) : W ∈ Subsemigroup.closure (Units.val '' C.S) ↔ ∃ A ∈ Subsemigroup.closure C.S, A.val = W :=
    mem_closure_hom_image (Units.coeHom _)
  have products (p : Mat 2 ℚ → Prop) : (∃ A ∈ Subsemigroup.closure C.S, p A.val) ↔
      ∃ W ∈ Subsemigroup.closure (Units.val '' C.S), p W := by simp [mem]
  refine ⟨Units.val '' C.S, fun n => C.u (2 ^ n), fun n => C.v (2 ^ n), fun n => (C.T (2 ^ n)).val,
    (Set.encard_image_le ..).trans C.encard_S_le, Set.forall_mem_image.2 C.det_pos_of_mem_S,
    TuringComputable.computable (by computable [C.computable_u]),
    TuringComputable.computable (by computable [C.computable_v]),
    TuringComputable.computable (by computable [C.computable_T]),
    fun n => ⟨C.u_ne_zero, C.v_ne_zero, (C.T _).det_ne_zero, ?_⟩⟩
  tfae_have 1 ↔ 2 := by simpa [mem, Units.val_inj] using C.halts_iff_mem n
  tfae_have 1 ↔ 3 := (C.halts_iff_vector n).trans (products fun W => W *ᵥ C.v _ = (C.T _).val *ᵥ C.v _)
  tfae_have 1 ↔ 4 := (C.halts_iff_form n).trans (products fun W => C.u _ ⬝ᵥ W *ᵥ C.v _ = 0)
  tfae_have 1 ↔ 5 := C.halts_iff_mortal n
  tfae_finish

/-- **Theorem 1.1 with the count of Section 3.** A machine with `r` rules and an undecidable halting problem gives a set
`S` of at most `4r + 8` integer matrices. -/
theorem fixedSetMortality_of_machine {M : CounterMachine 2} (undecidable : ¬ComputablePred M.Halts) :
    ∃ S : Set (Mat 2 ℤ), S.encard ≤ (4 * (rules M).length + 8 : ℕ) ∧ (∀ A ∈ S, 0 < A.det) ∧
      ¬ComputablePredOn {R : Mat 2 ℤ | R.rank = 1} fun R => Mortal (S ∪ {R}) := by
  obtain ⟨C⟩ : Nonempty (Choices M) := inferInstance
  refine ⟨Matrix.num '' (Units.val '' C.S),
    (Set.encard_image_le ..).trans ((Set.encard_image_le ..).trans C.encard_S_le), ?_, ?_⟩
  · rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact det_num_pos (C.det_pos_of_mem_S A hA)
  refine not_computablePredOn (computablePred_iff_isDecidable.not.1 undecidable)
    (fun n => (vecMulVec (C.v (2 ^ n)) (C.u (2 ^ n))).num)
    (by unfold vecMulVec; computable [computable_num, C.computable_u, C.computable_v])
    (fun _ => rank_num C.u_ne_zero C.v_ne_zero) fun n => ?_
  have := (C.halts_iff_mortal n).trans mortal_num_iff.symm
  rwa [Set.image_union, Set.image_singleton] at this

/-- **Theorem 1.1.** -/
theorem fixedSetMortality : FixedSetMortality := by
  obtain ⟨M, undecidable, -⟩ := minsky
  obtain ⟨S, small, rest⟩ := fixedSetMortality_of_machine undecidable
  exact ⟨S, Set.finite_of_encard_le_coe small, rest⟩

/-- **Mortality of 2 × 2 integer matrices is undecidable.** -/
theorem mortalityUndecidable : MortalityUndecidable := fun decidable => by
  obtain ⟨S, finite, -, undecidable⟩ := fixedSetMortality
  have reduction : (fun R => Mortal (S ∪ {R})) ≤₀ fun L : List (Mat 2 ℤ) => Mortal {A | A ∈ L} :=
    ⟨(· :: finite.toFinset.toList), Computable.list_cons.comp .id (.const _), by simp [Set.insert_def]⟩
  exact undecidable ((ComputablePred.computable_of_manyOneReducible reduction decidable).computablePredOn _)

/-- **Theorem 1.2.** -/
theorem rationalSemigroup : RationalSemigroup := by
  obtain ⟨M, undecidable, -⟩ := exists_undecidable_counterMachine
  obtain ⟨C⟩ : Nonempty (Choices M) := inferInstance
  refine ⟨C.S, C.finite_S, ?_, ?_, ?_⟩
  · exact not_computablePredOn undecidable (fun n => (C.T (2 ^ n)).val) (by computable [C.computable_T])
      (fun _ => (C.T _).det_ne_zero) fun n => by simpa [Units.val_inj] using C.halts_iff_mem n
  · exact not_computablePred undecidable (fun n => (C.v (2 ^ n), C.T (2 ^ n) • C.v (2 ^ n)))
      (by computable [C.computable_T, C.computable_v]) C.halts_iff_vector
  · exact not_computablePred undecidable (fun n => (C.Q (2 ^ n) • origin, (C.P (2 ^ n))⁻¹ • origin))
      (by computable [C.computable_P, C.computable_Q]) C.halts_iff_point

/-- **Section 3.** Problem (c) stays undecidable over the integers. -/
theorem integerProjectiveReachability : IntegerProjectiveReachability := by
  obtain ⟨S, finite, -, -, undecidable⟩ := rationalSemigroup
  choose f integer same using exists_integer_matrix
  exact ⟨f '' S, finite.image f, Set.forall_mem_image.2 fun A _ => integer A,
    fun h => undecidable (h.of_eq fun (x, y) => exists_smul_eq_congr same x y)⟩

/-- **Corollary 5.5.** -/
theorem registerReachability : RegisterReachability := by
  obtain ⟨M, undecidable, -⟩ := exists_undecidable_counterMachine
  obtain ⟨C⟩ : Nonempty (Choices M) := inferInstance
  exact not_computablePred undecidable (fun n => (C.automaton (2 ^ n), 0, 1))
    (by computable [C.computable_automaton]) C.halts_iff_run

end MatrixMortality
