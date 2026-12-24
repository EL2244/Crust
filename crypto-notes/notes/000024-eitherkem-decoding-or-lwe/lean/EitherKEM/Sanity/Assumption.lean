import EitherKEM.Background.RandomStrings
import EitherKEM.Programs.HybridArgument
import EitherKEM.Sanity.CompanionPrograms
import EitherKEM.Sanity.Secret
import EitherKEM.Specified.Gates
import EitherKEM.Statements.Sanity
/-!
# Tests of the LWE assumption
-/
noncomputable section
namespace EitherKEM.Sanity
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (HasCirc IsProj num)
open OneInstance (HasProgram Zq)
open LWE (unpack_pack)
variable {L : Level} {I : Interface} {In Out : Type}

/-- A program need not make the queries that it may make. -/
theorem exists_with_queries (M : ClassicalProgram noQueries In Out) :
    ∃ E : ClassicalProgram I In Out, E.cost = M.cost ∧ ∀ O, E.run O = M.eval := by
  have one : ∀ step : Step noQueries (In ⊕ M.Wire),
      ∃ same : Step I _, same.cost = step.cost ∧ ∀ O s, same.run O s = step.run (fun _ => id) s
    | .gate op a b result => ⟨.gate op a b result, rfl, fun _ _ => rfl⟩
    | .load name address word => ⟨.load name address word, rfl, fun _ _ => rfl⟩
    | .store name address word => ⟨.store name address word, rfl, fun _ _ => rfl⟩
  choose same cost run using one
  exact ⟨⟨M.Wire, M.steps.map same, M.output⟩,
    by simp only [ClassicalProgram.cost, List.map_map, Function.comp_def, cost],
    fun O => funext fun x => by simp only [ClassicalProgram.eval, ClassicalProgram.run, List.foldl_map, run]⟩

theorem quantum_hardness_implies_classical : QuantumHardnessImpliesClassical := by
  intro L W hard M cheap
  obtain ⟨E, cost, run⟩ := exists_with_queries (I := randomFunction.toInterface) M
  obtain ⟨M', cost', noGates, -, same⟩ := exists_quantum_of_classical E
  refine lt_of_eq_of_lt (congrArg _ (funext₂ fun x s => ?_)) (hard M' (by omega))
  simp only [same, run, Law.ex_const]

theorem isProj_instanceBits : IsProj L.instanceBits := by
  refine isProj_pack (IsProj.sumElim (fun ⟨(i, j), b⟩ => ?_) IsProj.id.snd)
  exact Complexity.bit_mem_inputs (α := OneInstance.System Zq (Fin L.lwe.r₀) (Fin L.lwe.n₀)) (inl ⟨i, j, b⟩)

theorem lweSuccess_eval (f : Bits L.LWEInstance → Bits L.LWESecret) :
    L.lweSuccess (fun x s => if f x = s then 1 else 0) =
      L.lwe.lwe.planted.pr fun p => f (L.instanceBits p.1) = pack p.2 := (Law.pr_eq _ _).symm

theorem companion_assumption_suffices : CompanionAssumptionSuffices := by
  intro L W hard M cheap
  have program : HasProgram (fun x => unpack (M.eval (L.instanceBits x))) _ :=
    (hasProgram_eval M isProj_instanceBits).call OneInstance.State.start_ready IsProj.id fun _ ready _ answer =>
      (HasProgram.of_hasCirc hasCirc_unpack).call (d := 0) ready answer fun _ _ _ done => .stop done
  refine lt_of_le_of_lt ?_ ((L.lwe.hard_programs_iff _).1 hard _ (program.mono (by simp; omega)))
  exact (lweSuccess_eval _).trans_le (Law.pr_mono _ fun p right => by rw [right, unpack_pack])

/-- A program of cost 1000 reads too few bits of the instance. -/
theorem hard_at_small_cost (size : L.lwe.η = 2 ∨ L.lwe.η = 3) (large : 2016 ≤ L.lwe.n₀) : L.LWEIsHard 1000 := by
  intro M cheap
  let entry : Fin L.lwe.n₀ := ⟨0, by omega⟩
  obtain ⟨read, few, depends⟩ :=
    (hasProgram_eval M isProj_instanceBits).dependsOnBits (isProj_comp IsProj.id (Prod.mk entry))
  refine lt_of_le_of_lt ?_ <| few_bits_reveal_little L.lwe size
    (guess := fun x => unpack (M.eval (L.instanceBits x)) entry)
    (fun x x' same => congrArg (fun y => (num y : Zq)) (depends x x' same)) (by simp at few; omega) entry
  exact (lweSuccess_eval _).trans_le (Law.pr_mono _ fun p right => by rw [right, unpack_pack])

/-- Exhaustive search has a circuit, like every function. -/
theorem easy_at_some_cost (size : L.lwe.η ≤ 3) (rows : L.lwe.n₀ < L.lwe.r₀) : ∃ W, ¬ L.LWEIsHard W := by
  obtain ⟨search, finds⟩ := search_finds_secret L.lwe size rows
  obtain ⟨⟨M, _⟩, -, computes⟩ := Specified.exists_circuit <| HasCirc.table fun x : Bits L.LWEInstance =>
    pack (search (.of fun i j => unpack x (inl (i, j)), unpack x ∘ inr))
  refine ⟨M.cost, fun hard => (hard M le_rfl).not_ge (finds.trans ?_)⟩
  rw [lweSuccess_eval, computes]
  exact Law.pr_mono _ fun p right => by simp only [Level.instanceBits, unpack_pack]; exact congrArg pack right

theorem hardness_depends_on_cost : HardnessDependsOnCost := by
  intro L listed
  obtain ⟨size, large, rows⟩ : (L.lwe.η = 2 ∨ L.lwe.η = 3) ∧ 2016 ≤ L.lwe.n₀ ∧ L.lwe.n₀ < L.lwe.r₀ := by
    revert L
    decide
  have hard := hard_at_small_cost size large
  exact ⟨fun M free => hard.no_gates M (by omega) (by omega), hard, easy_at_some_cost (by omega) rows⟩

end EitherKEM.Sanity
