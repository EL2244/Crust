import CircuitBounds.Definitions
import CircuitBounds.Basics.Projections
/-!
# Seeded circuits and the formula τ_f(U)

In a seeded circuit some nodes, the seed bits, are constants that are left open. The formula τ_f(U) has a variable for each
seed bit and for each gate on each input, and says that `U` computes `f` (Definition 9.2).
-/
noncomputable section
namespace CircuitBounds
variable {n s : ℕ}

/-! ## Circuits -/

def Op.apply : Op → Bool → Bool → Bool
  | .not, a, _ => !a
  | .and, a, b => a && b
  | .or, a, b => a || b

/-- The value of a node on the input `α`, if the gates have the values `val`. -/
def Node.value (α : Input n) (val : Fin s → Bool) : Node n s → Bool
  | .const b => b
  | .input j => α j
  | .gate g => val g

attribute [simp] Op.apply.eq_1 Op.apply.eq_2 Op.apply.eq_3 Node.value.eq_1 Node.value.eq_2 Node.value.eq_3

/-- A circuit with `n` inputs and `s` gates. -/
structure Circuit (n s : ℕ) where
  type : Fin s → Op
  arg : Fin s → Fin 2 → Node n s
  acyclic : ∀ g i a, arg g i = .gate a → a < g

/-- The value claimed for the gate `g` follows from the values claimed for its arguments. -/
def Circuit.CorrectAt (K : Circuit n s) (α : Input n) (val : Fin s → Bool) (g : Fin s) : Prop :=
  val g = (K.type g).apply ((K.arg g 0).value α val) ((K.arg g 1).value α val)

/-! ## Seeded circuits -/

/-- The seed bits are numbered together with the gates. Their type and arguments mean nothing. -/
structure SeededCircuit (n : ℕ) where
  size : ℕ
  circuit : Circuit n size
  IsSeed : Fin size → Prop
  output : Fin size
  output_last : output.val + 1 = size
  output_not_seed : ¬IsSeed output

namespace SeededCircuit
variable (U : SeededCircuit n) (f : Input n → Bool)

theorem size_pos : 0 < U.size := U.output.pos

/-- The variables of τ_f(U). -/
abbrev Var := Input n × Fin U.size

open Classical in
/-- The variable of the node `a` on the input `α`. A seed bit has the same variable on all inputs. -/
def var (α : Input n) (a : Fin U.size) : U.Var := (if U.IsSeed a then fun _ => false else α, a)

/-- The value that the assignment `y` claims for the node `a` on the input `α`. For the output it is `f α`. -/
def value (y : U.Var → Bool) (α : Input n) (a : Fin U.size) : Bool := if a = U.output then f α else y (U.var α a)

/-- The constraint Γ_{α,g}: the gate `g` is evaluated correctly on the input `α`. -/
def constraint (α : Input n) (g : Fin U.size) (y : U.Var → Bool) : Prop :=
  ¬U.IsSeed g → U.circuit.CorrectAt α (U.value f y α) g

/-- **The formula τ_f(U).** -/
def tau : Constraints U.Var := {Γ | ∃ α g, Γ = U.constraint f α g}

theorem oneImplies_constraint (α : Input n) (g : Fin U.size) : (U.tau f).OneImplies (U.constraint f α g) :=
  .inr ⟨_, ⟨α, g, rfl⟩, fun _ h => h⟩

theorem value_seed {a : Fin U.size} (seed : U.IsSeed a) (y : U.Var → Bool) (α β : Input n) :
    U.value f y α a = U.value f y β a := by
  have : a ≠ U.output := fun e => U.output_not_seed (e ▸ seed)
  simp [value, var, seed, this]

theorem value_isAtomic (α : Input n) (a : Fin U.size) : IsAtomic fun y => U.value f y α a := by
  by_cases e : a = U.output <;> simp only [value, e, ite_true, ite_false]
  exacts [.const _, .var _]

theorem nodeValue_isAtomic (α : Input n) (a : Node n U.size) : IsAtomic fun y => a.value α (U.value f y α) := by
  cases a
  exacts [.const _, .const _, U.value_isAtomic f α _]

end SeededCircuit

end CircuitBounds
