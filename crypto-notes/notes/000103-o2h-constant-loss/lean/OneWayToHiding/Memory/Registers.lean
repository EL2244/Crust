import OneWayToHiding.Memory.LookUps

/-! # The registers of the circuit

Besides the clock, the two qubits of the walk and the result of a test, there is a bench with room for one gate, one query
and one move of the clock.

The answer register on the bench rests in the uniform superposition, which no query changes. So a query can be made at every
step, and has an effect only if her answer register has been fetched. This replaces the paper's controlled query. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m : ℕ} {Q : Type}

inductive Control (m : ℕ)
  | clock (k : Fin m)
  | inactive
  | flag
  | crucial
  deriving DecidableEq, Fintype

/-- The paper's ancillas p₀, …, p₃: the target of a gate, the two controls of a Toffoli gate, and the control of a reflection. -/
inductive Role
  | target
  | first
  | second
  | turn
  deriving DecidableEq

instance : Fintype Role := .ofList [.target, .first, .second, .turn] fun role => by cases role <;> simp

inductive Place (a b m : ℕ)
  | gate (role : Role)
  | input (i : Fin a)
  | answer (i : Fin b)
  | carry (k : Fin m)
  deriving DecidableEq, Fintype

abbrev Work (a b m : ℕ) : Type := Ancilla (Control m) (Place a b m)

theorem Role.card : Fintype.card Role = 4 := rfl

theorem card_work : Fintype.card (Work a b m) = 2 * (a + b) + 3 * m + 11 := by
  simp only [← Fintype.card_congr (Ancilla.proxyTypeEquiv (Control m) (Place a b m)),
    ← Fintype.card_congr (Control.proxyTypeEquiv m), ← Fintype.card_congr (Place.proxyTypeEquiv a b m),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Role.card]
  omega

/-! ## What they hold -/

/-- The contents of the registers that are not at rest. -/
structure Registers (a m : ℕ) where
  clock : Bits m
  (inactive flag crucial : Bool)
  input : Bits a

namespace Registers
variable (r : Registers a m)

@[simp] def control : Control m → Bool
  | .clock k => r.clock k
  | .inactive => r.inactive
  | .flag => r.flag
  | .crucial => r.crucial

@[simp] def set (t : Control m) (v : Bool) : Registers a m :=
  match t with
  | .clock k => { r with clock := update r.clock k v }
  | .inactive => { r with inactive := v }
  | .flag => { r with flag := v }
  | .crucial => { r with crucial := v }

/-- The basis state of all the ancillas, if the answer register holds `y`. -/
def ancillas (y : Bits b) : Work a b m → Bool
  | .control t => r.control t
  | .bench (.input i) => r.input i
  | .bench (.answer i) => y i
  | .bench (.gate _) | .bench (.carry _) => false
  | .one _ => true

theorem update_ancillas (y : Bits b) (t : Control m) (v : Bool) :
    update (r.ancillas y) (.control t) v = (r.set t v).ancillas y := by
  ext ((_ | _ | _ | _) | (_ | _ | _ | _) | _) <;> cases t <;> simp [ancillas, update_apply]

end Registers

/-- The amplitudes of |+⟩. -/
def plus : ℂ := ((√2)⁻¹ : ℝ)

/-- Her qubits hold `ψ`, the answer register is in the uniform superposition, and the other registers hold `r`. -/
def held (b : ℕ) (r : Registers a m) (ψ : Ket (Q → Bool)) : Ket (Q ⊕ Work a b m → Bool) :=
  plus ^ b • ∑ y, withAncilla ψ (r.ancillas y)

variable (r : Registers a m) (ψ φ : Ket (Q → Bool))

@[simp] theorem held_zero : held b r (0 : Ket (Q → Bool)) = 0 := by simp [held]

theorem held_add : held b r (ψ + φ) = held b r ψ + held b r φ := by
  simp only [held, withAncilla_add, Finset.sum_add_distrib, smul_add]

theorem held_smul (c : ℂ) : held b r (c • ψ) = c • held b r ψ := by
  simp only [held, withAncilla_smul, ← Finset.smul_sum, smul_smul, mul_comm]

theorem held_neg : held b r (-ψ) = -held b r ψ := by simpa using held_smul (b := b) r ψ (-1)

theorem held_sum {ι : Type} (s : Finset ι) (ψ : ι → Ket (Q → Bool)) : held b r (∑ i ∈ s, ψ i) = ∑ i ∈ s, held b r (ψ i) :=
  map_sum (AddMonoidHom.mk' (held b r) (held_add r)) ψ s

variable [Fintype Q] [DecidableEq Q] {r ψ φ}

theorem mulVec_held {M : Op (Q ⊕ Work a b m → Bool)} {r' : Registers a m}
    (h : ∀ y, M *ᵥ withAncilla ψ (r.ancillas y) = withAncilla φ (r'.ancillas y)) : M *ᵥ held b r ψ = held b r' φ := by
  simp only [held, mulVec_smul, mulVec_sum, h]

end OneWayToHiding.Memory
