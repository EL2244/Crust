import Mathlib
import Shared.ProofSystems.CNF
/-!
# Projections and reductions

A projection replaces each variable by a constant or a literal. It reduces one system of constraints to another if the image
of each constraint follows from a single constraint (Definition 9.3).
-/
namespace CircuitBounds
open ProofSystems
variable {V V' V'' : Type}

/-! ## Atoms and terms -/

/-- A constant, or the literal which says that `v` has the value `b`. -/
inductive Atom (V : Type)
  | const (b : Bool)
  | lit (v : V) (b : Bool)

namespace Atom

def eval (y : V → Bool) : Atom V → Bool
  | const b => b
  | lit v b => y v == b

@[simp] theorem eval_const (y : V → Bool) (b : Bool) : (const b).eval y = b := rfl

@[simp] theorem eval_lit (y : V → Bool) (v : V) (b : Bool) : (lit v b).eval y = (y v == b) := rfl

/-- The atom which says that `a` has the value `c`. -/
def is (a : Atom V) (c : Bool) : Atom V := match a with
  | const b => const (b == c)
  | lit v b => lit v (b == c)

@[simp] theorem eval_is (a : Atom V) (c : Bool) (y : V → Bool) : (a.is c).eval y = (a.eval y == c) := by
  cases a with
  | const b => rfl
  | lit v b => cases b <;> cases c <;> simp [is]

end Atom

/-- A conjunction of atoms. Its width is its length. -/
abbrev Term (V : Type) := List (Atom V)

def Term.Holds (θ : Term V) (y : V → Bool) : Prop := ∀ a ∈ θ, a.eval y = true

@[simp] theorem Term.holds_nil (y : V → Bool) : Term.Holds [] y := by simp [Term.Holds]

@[simp] theorem Term.holds_cons {a : Atom V} {θ : Term V} {y : V → Bool} :
    Term.Holds (a :: θ) y ↔ a.eval y = true ∧ θ.Holds y := List.forall_mem_cons

@[simp] theorem Term.holds_append {β θ : Term V} {y : V → Bool} : Term.Holds (β ++ θ) y ↔ β.Holds y ∧ θ.Holds y :=
  List.forall_mem_append

/-- A disjunction of terms. -/
abbrev DNF (V : Type) := Set (Term V)

/-- The function is a constant or a literal. -/
def IsAtomic (φ : (V → Bool) → Bool) : Prop := ∃ a : Atom V, ∀ y, a.eval y = φ y

theorem IsAtomic.const (b : Bool) : IsAtomic fun _ : V → Bool => b := ⟨.const b, fun _ => rfl⟩

theorem IsAtomic.var (v : V) : IsAtomic fun y : V → Bool => y v := ⟨.lit v true, by simp⟩

theorem IsAtomic.congr {φ ψ : (V → Bool) → Bool} (h : IsAtomic φ) (e : ∀ y, φ y = ψ y) : IsAtomic ψ :=
  (funext e : φ = ψ) ▸ h

/-- Any function of one atom is an atom. -/
theorem IsAtomic.comp {φ : (V → Bool) → Bool} (h : IsAtomic φ) (g : Bool → Bool) : IsAtomic fun y => g (φ y) := by
  obtain ⟨a, ha⟩ := h
  by_cases constant : g false = g true
  · exact (IsAtomic.const (g true)).congr fun y => by cases φ y <;> simp [constant]
  · refine ⟨a.is (g true), fun y => ?_⟩
    simp only [Atom.eval_is, ha]
    cases φ y <;> revert constant <;> cases g false <;> cases g true <;> simp

/-! ## Projections -/

/-- A projection from the variables `V'` to the variables `V`. -/
abbrev Projection (V' V : Type) := V' → Atom V

/-- The values that the old variables take when the new ones have the values `y`. -/
def Projection.values (ρ : Projection V' V) (y : V → Bool) : V' → Bool := fun z => (ρ z).eval y

theorem exists_projection {σ : (V → Bool) → V' → Bool} (h : ∀ z, IsAtomic (σ · z)) :
    ∃ ρ : Projection V' V, ρ.values = σ := by
  choose ρ hρ using h
  exact ⟨ρ, funext fun y => funext fun z => hρ z y⟩

def Atom.project (ρ : Projection V' V) : Atom V' → Atom V
  | .const b => .const b
  | .lit z b => (ρ z).is b

@[simp] theorem Atom.eval_project (ρ : Projection V' V) (a : Atom V') (y : V → Bool) :
    (a.project ρ).eval y = a.eval (ρ.values y) := by
  cases a with
  | const b => rfl
  | lit z b => exact Atom.eval_is _ _ _

@[simp] theorem Atom.project_is (ρ : Projection V' V) (a : Atom V') (c : Bool) :
    (a.is c).project ρ = (a.project ρ).is c := by
  cases a with
  | const b => rfl
  | lit z b =>
    change (ρ z).is (b == c) = ((ρ z).is b).is c
    cases ρ z <;> cases b <;> cases c <;> simp [Atom.is]

def Term.project (ρ : Projection V' V) (θ : Term V') : Term V := θ.map (Atom.project ρ)

@[simp] theorem Term.holds_project (ρ : Projection V' V) (θ : Term V') (y : V → Bool) :
    (θ.project ρ).Holds y ↔ θ.Holds (ρ.values y) := by
  simp only [Term.project, Term.Holds, List.forall_mem_map, Atom.eval_project]

def DNF.project (ρ : Projection V' V) (F : DNF V') : DNF V := Term.project ρ '' F

/-- First `ρ'`, then `ρ`. -/
def Projection.trans (ρ' : Projection V'' V') (ρ : Projection V' V) : Projection V'' V := fun z => (ρ' z).project ρ

@[simp] theorem Projection.values_trans (ρ' : Projection V'' V') (ρ : Projection V' V) (y : V → Bool) :
    (ρ'.trans ρ).values y = ρ'.values (ρ.values y) :=
  funext fun _ => Atom.eval_project ..

/-! ## Reductions -/

/-- A formula, given as a set of conditions on assignments. -/
abbrev Constraints (V : Type) := Set ((V → Bool) → Prop)

/-- The constraints of a CNF are its clauses. -/
def Constraints.ofCNF (Φ : CNF V) : Constraints V := {Γ | ∃ C ∈ Φ, Γ = Clause.Holds C}

/-- `P` follows from at most one constraint. -/
def Constraints.OneImplies (Ψ : Constraints V) (P : (V → Bool) → Prop) : Prop :=
  (∀ y, P y) ∨ ∃ Γ ∈ Ψ, ∀ y, Γ y → P y

variable {Ψ : Constraints V} {Ψ' : Constraints V'} {Ψ'' : Constraints V''}

theorem Constraints.OneImplies.mono {P Q : (V → Bool) → Prop} (h : Ψ.OneImplies P) (imp : ∀ y, P y → Q y) :
    Ψ.OneImplies Q :=
  Or.imp (fun h y => imp y (h y)) (fun ⟨Γ, mem, h⟩ => ⟨Γ, mem, fun y hy => imp y (h y hy)⟩) h

/-- **Definition 9.3.** The image of each constraint of `Ψ'` follows from a single constraint of `Ψ`. -/
def Projection.Reduces (ρ : Projection V' V) (Ψ' : Constraints V') (Ψ : Constraints V) : Prop :=
  ∀ Γ ∈ Ψ', Ψ.OneImplies fun y => Γ (ρ.values y)

def Constraints.ReducesTo (Ψ' : Constraints V') (Ψ : Constraints V) : Prop := ∃ ρ : Projection V' V, ρ.Reduces Ψ' Ψ

theorem Constraints.OneImplies.project {ρ : Projection V' V} {P : (V' → Bool) → Prop} (h : Ψ'.OneImplies P)
    (reduces : ρ.Reduces Ψ' Ψ) : Ψ.OneImplies fun y => P (ρ.values y) := by
  obtain h | ⟨Γ, mem, h⟩ := h
  · exact .inl fun _ => h _
  · exact (reduces Γ mem).mono fun _ => h _

theorem Projection.Reduces.trans {ρ' : Projection V'' V'} {ρ : Projection V' V} (first : ρ'.Reduces Ψ'' Ψ')
    (second : ρ.Reduces Ψ' Ψ) : (ρ'.trans ρ).Reduces Ψ'' Ψ :=
  fun Γ mem => ((first Γ mem).project second).mono fun _ h => by rwa [Projection.values_trans]

end CircuitBounds
