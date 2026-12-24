import DepthHierarchy.Definitions.SequentCalculus
/-!
# 3-CNFs with named variables and clauses

The proofs work with meaningful names. Only at the end are the variables replaced by numbers.
-/
namespace DepthHierarchy
open ProofSystems
variable {V W : Type}

@[simp] theorem negate_mk (v : V) (b : Bool) : negate (v, b) = (v, !b) := rfl
@[simp] theorem negate_fst (l : Literal V) : (negate l).1 = l.1 := rfl
@[simp] theorem negate_snd (l : Literal V) : (negate l).2 = !l.2 := rfl
@[simp] theorem negate_negate (l : Literal V) : negate (negate l) = l := by simp [negate]

/-- Every clause has exactly three literals. A shorter one is written by repeating its last literal. -/
structure ThreeCNF where
  Var : Type
  Clause : Type
  [finiteVar : Finite Var]
  [finiteClause : Finite Clause]
  lit : Clause → Fin 3 → Literal Var

attribute [instance] ThreeCNF.finiteVar ThreeCNF.finiteClause

namespace ThreeCNF
variable (τ : ThreeCNF)

def clause (c : τ.Clause) : ProofSystems.Clause τ.Var := [τ.lit c 0, τ.lit c 1, τ.lit c 2]

/-- The list of the clauses, in some order. -/
noncomputable def toCNF : CNF τ.Var := (Fintype.ofFinite τ.Clause).elems.toList.map τ.clause

variable {τ}

theorem mem_toCNF {C} : C ∈ τ.toCNF ↔ ∃ c, τ.clause c = C := by
  simp [toCNF, (Fintype.ofFinite τ.Clause).complete]

theorem clause_mem (c : τ.Clause) : τ.clause c ∈ τ.toCNF := mem_toCNF.2 ⟨c, rfl⟩

theorem mem_clause {c : τ.Clause} {l} : l ∈ τ.clause c ↔ ∃ j, τ.lit c j = l := by
  simp [clause, Fin.exists_fin_succ, eq_comm]

/-- `Φ` consists of the clauses of `τ`, with each variable `v` renamed to `name v`. -/
structure Renamed (τ : ThreeCNF) (name : τ.Var → W) (Φ : CNF W) : Prop where
  injective : Function.Injective name
  mem_iff : ∀ C, C ∈ Φ ↔ ∃ c, (τ.clause c).map (fun l => (name l.1, l.2)) = C

end ThreeCNF

/-- The `m + 2` short clauses into which a clause of `m` literals is split. -/
inductive Piece (m : ℕ)
  | first | step (j : Fin m) | last

instance {m : ℕ} : Finite (Piece m) := .of_equiv _ (proxy_equiv% _)

/-- The clause `ℓ 0 ∨ … ∨ ℓ (m-1)`, split with the help of variables `e j` that mean "one of the first `j` literals is true". -/
def split {m : ℕ} (e : Fin (m + 1) → V) (ℓ : Fin m → Literal V) : Piece m → Fin 3 → Literal V
  | .first => fun _ => (e 0, false)
  | .step j => ![(e j.castSucc, true), ℓ j, (e j.succ, false)]
  | .last => fun _ => (e (Fin.last m), true)

end DepthHierarchy
