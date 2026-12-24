import ShannonKEM.MainTheorems.Hashes
import ShannonKEM.Sanity.Decoding
import ShannonKEM.Sanity.QuantumPrograms
import ShannonKEM.Sanity.Search
import ShannonKEM.Sanity.ShortSyndromes
import ShannonKEM.Sanity.WholeTable
/-!
# Tests of the definitions

Every function has a circuit, so exhaustive search is a program. It wins the game and it decodes.
The other tests are in the files that this one imports.
-/
namespace ShannonKEM.KEM.Sanity
open Classical Sum Bridge Correctness

theorem every_function_has_a_circuit : EveryFunctionHasACircuit := by
  rintro In Out _ ⟨i⟩ _ f
  obtain ⟨M, circuit, computes⟩ := Gates.anyFn i f
  exact (circuit_of_program ⟨M, circuit, le_rfl, computes⟩).imp fun _ => And.right

theorem hardness_depends_on_cost : HardnessDependsOnCost := fun p pos lt => by
  refine ⟨isHard_zero pos lt, isQuantumHard_zero (isHard_zero pos lt), fun long => ?_⟩
  obtain ⟨f, succeeds⟩ := search_decodes lt.le long
  have rows : 0 < p.r := Nat.pos_of_ne_zero fun h => by
    have := Nat.choose_pos lt.le
    rw [h] at long
    omega
  have : Nonempty p.Instance := ⟨inr ⟨0, rows⟩⟩
  obtain ⟨C, rfl⟩ := every_function_has_a_circuit _ _ f
  exact ⟨C.cost, fun hard => not_le.2 (hard C.toClassicalProgram le_rfl) succeeds⟩

theorem game_can_be_won : GameCanBeWon := by
  intro P specified X h d
  obtain ⟨δ, δ', fits, rates, longer⟩ : ∃ δ δ', Fits P ∧ KeyRates P δ δ' ∧ P.m + 8 ≤
      P.keyLength := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at specified
    rcases specified with rfl | rfl | rfl
    · exact ⟨_, _, fits1, rates1, by decide⟩
    · exact ⟨_, _, fits3, rates3, by decide⟩
    · exact ⟨_, _, fits5, rates5, by decide⟩
  let Found (H : P.Hash) (y : Bits (P.Challenge 1)) : Prop :=
    let ct : P.Ciphertext := fun i => y (inr (inr (0, inl i)))
    ∃ μ, X.encaps H (y ∘ inl) (Params.saltOf ct ⧺ μ) = (ct, fun i => y (inr (inr (0, inr i))))
  obtain ⟨C, computes⟩ := every_function_has_a_circuit (P.Challenge 1 ⊕ Bits P.HashInput × Fin 1088)
    Unit fun z _ => bit (Found (fun q a => z (inr (q, a))) (z ∘ inl))
  obtain ⟨E, run⟩ := @program_of_table (P.attackerQueries h d) (P.Challenge 1) Unit .hash
    (inferInstanceAs (Finite P.HashInput)) C
  refine ⟨E, search_wins fits rates longer X _ fun O _ _ _ => if_congr ?_ rfl rfl⟩
  exact (congrFun ((run O _).trans (congrFun computes _)) ()).congr_left.trans bit_one

theorem symbols_form_fields : SymbolsFormFields := by
  have fields := And.intro Slots.irreducible_modulus8
    (And.intro Slots.irreducible_modulus16 Slots.irreducible_modulus8)
  simp only [SymbolsFormFields, List.forall_mem_cons]
  exact ⟨fields, fields, fields, nofun⟩

theorem same_transcripts : SameTranscripts := fun _ _ => rfl

theorem same_dimensions : SameDimensions := ⟨rfl, rfl⟩

end ShannonKEM.KEM.Sanity
