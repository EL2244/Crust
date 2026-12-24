import QuantumEvenMansour.Basic.Points

/-! # Values that can be found with one or two lookups

After the cipher has been cut in two, each of the attacker's oracles is a composition of known permutations with at most two
of the new rounds. -/

namespace QuantumEvenMansour.Reduction
open Equiv Shared.Quantum
variable {ρ X : Type}

/-- `f` depends on the value of the permutations at one point. -/
def OneLookup (f : (ρ → Perm X) → X) : Prop := ∃ (x : Point ρ X) (g : X → X), ∀ P, f P = g (answer P x)

/-- `f` can be found with two lookups, of which the second may depend on the first. -/
def TwoLookups (f : (ρ → Perm X) → X) : Prop :=
  ∃ (first : (ρ → Perm X) → X) (second : X → (ρ → Perm X) → X),
    OneLookup first ∧ (∀ y, OneLookup (second y)) ∧ ∀ P, f P = second (first P) P

theorem OneLookup.map {f : (ρ → Perm X) → X} (h : OneLookup f) (g' : X → X) : OneLookup fun P => g' (f P) :=
  let ⟨x, g, eq⟩ := h
  ⟨x, g' ∘ g, fun P => congrArg g' (eq P)⟩

/-- Each value of `π` and of its inverse takes one lookup. -/
def Shallow (π : (ρ → Perm X) → Perm X) : Prop := ∀ x, OneLookup fun P => bothWays (π P) x

/-- Each value of `π` and of its inverse takes two lookups. -/
def Simulable (π : (ρ → Perm X) → Perm X) : Prop := ∀ x, TwoLookups fun P => bothWays (π P) x

variable {π π' : (ρ → Perm X) → Perm X}

theorem shallow_round (c : ρ) : Shallow fun P : ρ → Perm X => P c := fun x => ⟨(c, x), id, fun _ => rfl⟩

theorem shallow_const [Nonempty ρ] (σ : Perm X) : Shallow fun _ : ρ → Perm X => σ :=
  fun x => ⟨(Classical.choice inferInstance, x), fun _ => bothWays σ x, fun _ => rfl⟩

theorem Shallow.inv (h : Shallow π) : Shallow fun P => (π P)⁻¹
  | (false, x) => h (true, x)
  | (true, x) => h (false, x)

theorem Shallow.mul_const (h : Shallow π) (σ : Perm X) : Shallow fun P => π P * σ
  | (false, x) => h (false, σ x)
  | (true, x) => (h (true, x)).map σ.symm

theorem Shallow.mul (h : Shallow π) (h' : Shallow π') : Simulable fun P => π P * π' P
  | (false, x) => ⟨_, fun y P => bothWays (π P) (false, y), h' (false, x), fun y => h (false, y), fun _ => rfl⟩
  | (true, x) => ⟨_, fun y P => bothWays (π' P) (true, y), h (true, x), fun y => h' (true, y), fun _ => rfl⟩

theorem Shallow.simulable (h : Shallow π) : Simulable π :=
  fun x => ⟨_, fun _ P => bothWays (π P) x, h x, fun _ => h x, fun _ => rfl⟩

end QuantumEvenMansour.Reduction
