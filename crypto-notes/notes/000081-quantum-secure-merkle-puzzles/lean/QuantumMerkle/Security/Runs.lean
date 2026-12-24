import QuantumMerkle.Security.Executions
import QuantumMerkle.Security.Frames

/-!
# The tables, tags and keys are independent

This is the first half of Lemma 5.8. The parties read the oracle at distinct points, each determined by what they have read
before. So we may draw all the tables, the table of keys included, then the tags and Bob's key, and write them into an otherwise
unrelated function. In these terms the whole execution can be written down (`execution_eq`).
-/

noncomputable section
namespace QuantumMerkle.Setup
open Cryptography
variable {ℓ : ℕ} (S : Setup ℓ)

/-- All the randomness of an execution, except for Bob's key. -/
structure Run where
  /-- The tuples that the makers choose. -/
  tuples : S.Index → S.Tuple (depth ℓ)
  tables : S.Tables
  /-- The values of the oracle that play no role. -/
  rest : S.Point → Entry ℓ
  tags : S.Index → Entry ℓ

/-- The four parts of a run are uniform and independent. -/
def runs : Law S.Run := (unif _).bind fun z => (unif _).bind fun ω => (unif _).bind fun G => (unif _).map fun τ => ⟨z, ω, G, τ⟩

theorem restrict_inj {h : ℕ} (F : S.Table h) {z z' : S.Tuple h} : S.restrict F z = S.restrict F z' ↔ z = z' :=
  ⟨fun eq => funext fun j => congrArg Prod.fst (congrFun eq j), congrArg _⟩

namespace Run
variable {S} (r : S.Run) (K : Entry ℓ) (i : S.Index)

/-- The maker's solution of puzzle `i`, with its entries. -/
def solution : S.Candidate (depth ℓ) := S.restrict (r.tables i) (r.tuples i)

def puzzle : S.Puzzle := (S.targetsOf (r.solution i), r.tags i)

/-- The key of an inner puzzle is an entry of the outer table, and the outer key is `K`. -/
def key : Entry ℓ := i.elim K (r.tables none)

open Classical in
def oracle : S.Point → Entry ℓ
  | .table i p => r.tables (some i) p
  | .tag i C => if C = r.solution i then r.tags i else r.rest (.tag i C)
  | .key i C => if C = r.solution i then r.key K i else r.rest (.key i C)

/-- `Solve` aborts on puzzle `i`: a list is too long, or a second solution has the same tag. -/
def Fails : Prop :=
  S.Overflows (r.tables i) (r.puzzle i).1 ∨
    ∃ z ∈ S.list (r.tables i) (r.puzzle i).1, z ≠ r.tuples i ∧ r.rest (.tag i (S.restrict (r.tables i) z)) = r.tags i

/-- One of the `k` inner puzzles that Bob has to solve fails. -/
def BobAborts : Prop := ∃ j, r.Fails (some (j, r.tuples none j))

/-! ## What the parties compute -/

theorem make_eq : S.make (r.oracle K) i (r.tables i) (r.tuples i) = (r.puzzle i, r.key K i) := by
  simp [make, oracle, puzzle, solution]

open Classical in
/-- `Solve` either aborts or returns the right key. -/
theorem solve_eq : S.solve (r.oracle K) i (r.tables i) (r.puzzle i) = if r.Fails i then none else some (r.key K i) := by
  by_cases overflow : S.Overflows (r.tables i) (r.puzzle i).1
  · rw [solve, ite_eq_left overflow, ite_eq_left (.inl overflow)]
  rw [solve, ite_eq_right overflow]
  generalize def_tagged : @Finset.filter (S.Tuple (depth ℓ)) _ (_) _ = tagged
  have mem (z) : z ∈ tagged ↔ z = r.tuples i ∨
      z ∈ S.list (r.tables i) (r.puzzle i).1 ∧ r.rest (.tag i (S.restrict (r.tables i) z)) = r.tags i := by
    by_cases eq : z = r.tuples i <;> simp [← def_tagged, eq, mem_list, oracle, puzzle, solution, restrict_inj]
  have unique : tagged = {r.tuples i} ↔ ¬r.Fails i := by
    simp only [Finset.eq_singleton_iff_unique_mem, mem, Fails, overflow]
    grind
  split
  next z only =>
    obtain rfl := Finset.toList_eq_singleton_iff.1 only
    obtain rfl := Finset.mem_singleton.1 ((mem _).2 (.inl rfl))
    simp [unique.1 rfl, oracle, solution]
  next several => exact (ite_eq_left (by_contra fun ok => several _ (Finset.toList_eq_singleton_iff.2 (unique.2 ok)))).symm

theorem innerTable_eq (i : S.Position (depth ℓ)) : S.innerTable (r.oracle K) i = r.tables (some i) := rfl

theorem alice_eq : S.alice (r.oracle K) (fun i => r.tuples (some i)) = (fun i => r.puzzle (some i), r.tables none) := by
  simp only [alice, innerTable_eq, make_eq]
  rfl

open Classical in
theorem bob_eq (fresh : Entry ℓ) : S.bob (r.oracle K) (fun i => r.puzzle (some i)) (r.tuples none) fresh =
    if r.BobAborts then (none, fresh) else (some (r.puzzle none), K) := by
  simp only [bob, innerTable_eq, solve_eq]
  by_cases abort : r.BobAborts
  · rw [ite_eq_left abort, ite_eq_left (abort.imp fun _ fails => ite_eq_left fails)]
  have solved := not_exists.1 abort
  have read : S.restrict (fun i => (if r.Fails (some i) then none else some (r.key K (some i))).getD 0) (r.tuples none) =
      r.solution none := funext fun j => by simp [restrict, solution, solved j, key]
  simp only [make, read]
  simp [abort, solved, oracle, puzzle, key]

end Run

/-! ## The oracle is uniform -/

/-- Writing uniform values into a uniform function leaves it uniform. Exchanging the values with those that they overwrite is
injective, because the parties' computation recovers them from the result; so it is a permutation. -/
theorem law_oracle (z : S.Index → S.Tuple (depth ℓ)) :
    (law fun v : S.Tables × (S.Point → Entry ℓ) × (S.Index → Entry ℓ) × Entry ℓ =>
      Run.oracle ⟨z, v.1, v.2.1, v.2.2.1⟩ v.2.2.2) = unif (S.Point → Entry ℓ) := by
  let exchange (v : S.Tables × (S.Point → Entry ℓ) × (S.Index → Entry ℓ) × Entry ℓ) :
      S.Tables × (S.Point → Entry ℓ) × (S.Index → Entry ℓ) × Entry ℓ :=
    let r : S.Run := ⟨z, v.1, v.2.1, v.2.2.1⟩
    (fun i p => r.rest (i.elim (.key (some p) (r.solution (some p))) (.table · p)), r.oracle v.2.2.2,
      fun i => r.rest (.tag i (r.solution i)), r.rest (.key none (r.solution none)))
  have injective : Function.Injective exchange := by
    rintro ⟨ω, G, τ, K⟩ ⟨ω', G', τ', K'⟩ eq
    simp only [exchange, Prod.mk.injEq] at eq
    obtain ⟨oldTables, oracle, oldTags, oldKey⟩ := eq
    obtain rfl : ω = ω' := funext fun
      | some i => congrArg (S.innerTable · i) oracle
      | none => congrArg Prod.snd ((Run.alice_eq ⟨z, ω, G, τ⟩ K).symm.trans (oracle ▸ Run.alice_eq ⟨z, ω', G', τ'⟩ K'))
    have made (i) := (Run.make_eq ⟨z, ω, G, τ⟩ K i).symm.trans (oracle ▸ Run.make_eq ⟨z, ω, G', τ'⟩ K' i)
    obtain rfl : τ = τ' := funext fun i => congrArg (·.1.2) (made i)
    obtain rfl : K = K' := congrArg Prod.snd (made none)
    suffices G = G' by rw [this]
    funext x
    have same := congrFun oracle x
    cases x with
    | table i p => exact congrFun (congrFun oldTables (some i)) p
    | tag i C =>
      by_cases used : C = S.restrict (ω i) (z i)
      · exact used ▸ congrFun oldTags i
      · simpa [Run.oracle, Run.solution, used] using same
    | key i C =>
      by_cases used : C = S.restrict (ω i) (z i)
      · subst used
        cases i with
        | none => exact oldKey
        | some p => exact congrFun (congrFun oldTables none) p
      · simpa [Run.oracle, Run.solution, used] using same
  refine (law_comp (law_bijective (Finite.injective_iff_bijective.1 injective)) (·.2.1)).trans ?_
  rw [law_snd Prod.fst, law_fst fun H => H, law_id]

open Classical in
/-- The execution of Construction 3.2, in terms of a uniform run. -/
theorem execution_eq : S.protocol.execution =
    S.runs.bind fun r => (unif (Entry ℓ)).bind fun K => (unif (Entry ℓ)).map fun fresh =>
      (r.oracle K, (fun i => r.puzzle (some i), r.tables none),
        if r.BobAborts then (none, fresh) else (some (r.puzzle none), K)) := by
  refine Law.ext' fun φ => ?_
  let outcome (H : S.Point → Entry ℓ) (zA : S.Position (depth ℓ) → S.Tuple (depth ℓ)) (zB : S.Tuple (depth ℓ)) :=
    (unif (Entry ℓ)).ex fun fresh => φ (H, S.alice H zA, S.bob H (S.alice H zA).1 zB fresh)
  calc _ = (unif _).ex fun H => (unif _).ex fun zA => (unif _).ex fun zB => outcome H zA zB := by
        simp only [Protocol.execution, protocol, law, Law.ex_bind, Law.ex_map, ex_unif_pair, outcome]
    _ = (unif (S.Index → S.Tuple (depth ℓ))).ex fun z => (unif _).ex fun H => outcome H (fun i => z (some i)) (z none) := by
        rw [Law.ex_comm (unif (S.Index → _))]
        refine Law.ex_congr _ fun H => ?_
        rw [Law.ex_comm, ← ex_unif_pair fun z => outcome H z.2 z.1]
        exact (ex_unif_equiv (Equiv.piOptionEquivProd (β := fun _ => S.Tuple (depth ℓ))) _).symm
    _ = _ := Law.ex_congr _ fun z => by
        conv_lhs => rw [← S.law_oracle z]
        simp only [law, Law.ex_bind, Law.ex_map, ex_unif_pair, outcome, Run.alice_eq ⟨z, _, _, _⟩, Run.bob_eq ⟨z, _, _, _⟩]

end QuantumMerkle.Setup
