import ConstantDepthEncryption.Background.Circuits
import Shared.Complexity.Classes.Witness
import Shared.Complexity.Definitions.CircuitClasses

/-!
# If NP were in AC⁰[m], shallow circuits could search for witnesses

We write a CNF as the table of its literals, so that a circuit can set one up by copying bits.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Filter Function

/-- Some assignment satisfies all the clauses. Here `occurs c v b` says that clause `c` has the literal "`v` has the value
`b`". -/
def Satisfiable {Clause Var : Type} (occurs : Clause → Var → Bool → Bool) : Prop :=
  ∃ a : Var → Bool, ∀ c, ∃ v, occurs c v (a v) = true

/-- The string `x`, read as the table of `k` clauses in `k` variables. -/
def readTable (k : ℕ) (x : List Bool) (c v : Fin k) (b : Bool) : Bool := x.getD (b.toNat + 2 * (v + k * c)) false

/-- The satisfiable tables, as strings of `2 k²` bits. -/
def tableSAT : Lang := {x | Satisfiable (readTable (x.length / 2).sqrt x)}

theorem tableSAT_mem_NP : tableSAT ∈ NP :=
  mem_iff_pIn.2 (PIn.exists_bounded (β := fun x : List Bool => Fin (x.length / 2).sqrt → Bool)
    (q := fun x a => ∀ c, ∃ v, readTable _ x c v (a v) = true) (pIn_P.2 (by unfold readTable; ptime)))

variable {Clause Var : Type} [Finite Clause] [Nonempty Clause] [Finite Var] {k : ℕ}

/-- A smaller table is padded by repeating clauses and by adding variables that occur nowhere. -/
theorem exists_padding (clauses : Nat.card Clause ≤ k) (vars : Nat.card Var ≤ k) :
    ∃ pad : (Clause → Var → Bool → Bool) → Fin k → Fin k → Bool → Bool,
      IsProj pad ∧ ∀ occurs, Satisfiable (pad occurs) ↔ Satisfiable occurs := by
  let row : Clause ↪ Fin k := (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb clauses)
  let column : Var ↪ Fin k := (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb vars)
  refine ⟨fun occurs c => extend column (occurs (invFun row c)) fun _ _ => false,
    .pi fun c => .extend _ (.apply _) (.const _), fun occurs => ⟨fun ⟨a, holds⟩ => ⟨a ∘ column, fun c => ?_⟩, fun ⟨a, holds⟩ =>
      ⟨extend column a fun _ => false, fun c => ?_⟩⟩⟩
  · obtain ⟨v, literal⟩ := holds (row c)
    by_cases real : ∃ v', column v' = v
    · obtain ⟨v, rfl⟩ := real
      exact ⟨v, by simpa only [column.injective.extend_apply, leftInverse_invFun row.injective c, comp_apply] using literal⟩
    · simp [extend_apply' _ _ _ real] at literal
  · obtain ⟨v, literal⟩ := holds (invFun row c)
    exact ⟨column v, by simpa only [column.injective.extend_apply] using literal⟩

theorem exists_writing (k : ℕ) : ∃ write : (Fin k → Fin k → Bool → Bool) → Fin (k * k * 2) → Bool,
    IsProj write ∧ ∀ occurs, List.ofFn (write occurs) ∈ tableSAT ↔ Satisfiable occurs := by
  let place : (Fin k × Fin k) × Bool ≃ Fin (k * k * 2) := (finProdFinEquiv.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  have number (c v : Fin k) (b : Bool) : b.toNat + 2 * (v + k * c) = (place ((c, v), b)).val := by cases b <;> rfl
  refine ⟨fun occurs t => occurs (place.symm t).1.1 (place.symm t).1.2 (place.symm t).2, by fun_prop, fun occurs => ?_⟩
  rw [tableSAT, Set.mem_ofPred, List.length_ofFn, Nat.mul_div_cancel _ two_pos, Nat.sqrt_eq]
  simp [Satisfiable, readTable, number]

open Classical in
theorem satisfiable_hasCircuit {B : GateSet} {s d : ℕ} (easy : InSizeDepth B (atLength tableSAT (k * k * 2)) s d)
    (clauses : Nat.card Clause ≤ k) (vars : Nat.card Var ≤ k) :
    HasCircuit B (fun occurs : Clause → Var → Bool → Bool => decide (Satisfiable occurs)) s d := by
  obtain ⟨pad, padWiring, padded⟩ := exists_padding clauses vars
  obtain ⟨write, writeWiring, written⟩ := exists_writing k
  have : HasCircuit B (atLength tableSAT (k * k * 2)) s d :=
    hasCircuit_bool_iff.2 ⟨_, easy.rename fun t => (⟨t, ()⟩ : Idx (Fin (k * k * 2) → Bool)),
      fun x => congrArg (atLength tableSAT _) (funext fun t => toBits_bool (x t) ())⟩
  exact (this.comp_wiring _ (writeWiring.comp padWiring)).congr fun occurs =>
    decide_eq_decide.2 ((written _).trans (padded occurs)).symm

/-- **Tseitin's clauses** say that an assignment to the wires of an AC⁰ circuit is a run of it. There is a clause for each gate,
for each wire into a gate, and for each constant. -/
theorem exists_clauses {ι κ : Type} (C : Circuit ι κ) (kinds : C.Over .andOr) :
    ∃ (Clause : Type) (_ : Finite Clause) (occurs : Clause → Source ι C.size → Bool → Prop),
      Nat.card Clause = C.size + C.wires + 2 ∧ ∀ a, (∀ c, ∃ v, occurs c v (a v)) ↔ ∃ x, C.wire x = a := by
  choose string sign gate using fun j => GateSet.andOr_iff.1 (kinds j)
  refine ⟨(Fin C.size ⊕ Σ j, Fin (C.gate j).arity) ⊕ Bool, inferInstance, fun
    | .inl (.inl j), v, b => v = .gate j ∧ b = !sign j ∨ ∃ i, v = C.arg j i ∧ b ≠ string j i
    | .inl (.inr ⟨j, i⟩), v, b => v = .gate j ∧ b = sign j ∨ v = C.arg j i ∧ b = string j i
    | .inr c, v, b => v = .const c ∧ b = c, by simp [C.wires_eq_sum], fun a => ?_⟩
  trans (∀ j, a (.gate j) = (C.gate j).fn fun i => a (C.arg j i)) ∧ ∀ c, a (.const c) = c
  · rw [Sum.forall, Sum.forall, Sigma.forall, ← forall_and]
    refine and_congr (forall_congr' fun j => ?_) (by simp)
    simp only [exists_or, exists_eq_left, exists_comm (α := Source _ _), gate, ← not_forall, forall_or_left]
    by_cases all : ∀ i, a (C.arg j i) = string j i <;> simp [all]
  · refine ⟨fun ⟨gates, constants⟩ => ⟨fun i => a (.input i), ?_⟩, by rintro ⟨x, rfl⟩; exact ⟨C.value_eq x, fun _ => rfl⟩⟩
    have read (v : Source ι C.size) : v.value (fun i => a (.input i)) (fun j => a (.gate j)) = a v := by
      cases v <;> simp [constants]
    funext v
    rw [Circuit.wire, C.value_unique _ (v := fun j => a (.gate j)) (by simpa only [read] using gates), read]

end ConstantDepthEncryption
