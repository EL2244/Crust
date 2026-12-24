import QuantumIdealCipher.Background.Parts
import QuantumIdealCipher.Background.Renaming

/-! # Comparing two calls

A call is an operator on a query register `Q` and a memory `M`. `Mirrors` says that a unitary `Ψ` on the memory nearly
turns a call of the real world into a call of the ideal world. It can be checked for each interface separately, and
without the distinguisher's own registers. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
open scoped Kronecker
variable {Q Q' A M M' : Type} [Fintype M]

/-! ## Operators on the memory -/

/-- Applies an operator to the memory alone. -/
def onMemory (U : Matrix M' M ℂ) (ψ : Ket (Q × M)) : Ket (Q × M') := fun p => (U *ᵥ fun m => ψ (p.1, m)) p.2

@[simp] theorem onMemory_one [DecidableEq M] (ψ : Ket (Q × M)) : onMemory 1 ψ = ψ :=
  funext fun p => by simp [onMemory]

@[simp] theorem onMemory_zero (U : Matrix M' M ℂ) : onMemory U (0 : Ket (Q × M)) = 0 :=
  funext fun p => congrFun (mulVec_zero U) p.2

theorem onMemory_mul (U V : Op M) (ψ : Ket (Q × M)) : onMemory (U * V) ψ = onMemory U (onMemory V ψ) :=
  funext fun _ => congrFun (mulVec_mulVec _ U V).symm _

/-- An operator on the memory commutes with a measurement of the other registers. -/
theorem onMemory_keep (U : Matrix M' M ℂ) (E : Q → Prop) (ψ : Ket (Q × M)) :
    onMemory U (keep (fun z => E z.1) ψ) = keep (fun z => E z.1) (onMemory U ψ) := by
  funext p
  by_cases h : E p.1 <;> simp [onMemory, keep_apply, h, mulVec, dotProduct]

variable [Fintype Q] [Fintype Q'] [Fintype A]

theorem onMemory_eq [DecidableEq Q] (U : Matrix M' M ℂ) (ψ : Ket (Q × M)) : (1 : Op Q) ⊗ₖ U *ᵥ ψ = onMemory U ψ :=
  funext (one_kronecker_mulVec U ψ)

variable [Fintype M']

/-- It also commutes with any operator on the other registers. -/
theorem onMemory_comm [DecidableEq Q] [DecidableEq M] [DecidableEq M'] (U : Matrix M' M ℂ) (V : Op Q)
    (ψ : Ket (Q × M)) : onMemory U (V ⊗ₖ (1 : Op M) *ᵥ ψ) = V ⊗ₖ (1 : Op M') *ᵥ onMemory U ψ := by
  simp only [← onMemory_eq, one_kronecker_mulVec_comm]

/-- An isometry on the memory cannot be seen from outside. -/
theorem outcomeProb_onMemory [DecidableEq Q] [DecidableEq M] [DecidableEq M'] {U : Matrix M' M ℂ} (h : IsIsometry U)
    (ψ : Ket (Q × M)) (E : Q → Prop) : outcomeProb (onMemory U ψ) (fun z => E z.1) = outcomeProb ψ fun z => E z.1 := by
  rw [← onMemory_eq, h.outcomeProb_fst]

/-! ## The distinguisher's registers, and her choice of interface -/

theorem onOuter_slice [DecidableEq A] (U : Op (Q × M)) (ψ : Ket ((Q × A) × M)) (z : (Q × A) × M) :
    (onOuter U *ᵥ ψ) z = (U *ᵥ fun p => ψ ((p.1, z.1.2), p.2)) (z.1.1, z.2) :=
  ActsOn.onOuter U z.1.2 ψ (z.1.1, z.2)

theorem eitherCall_inl (U : Op (Q × M)) (U' : Op (Q' × M)) (ψ : Ket ((Q ⊕ Q') × M)) (q : Q) (m : M) :
    (eitherCall U U' *ᵥ ψ) (.inl q, m) = (U *ᵥ fun p => ψ (.inl p.1, p.2)) (q, m) :=
  ActsOn.first U U' ψ (q, m)

theorem eitherCall_inr (U : Op (Q × M)) (U' : Op (Q' × M)) (ψ : Ket ((Q ⊕ Q') × M)) (q : Q') (m : M) :
    (eitherCall U U' *ᵥ ψ) (.inr q, m) = (U' *ᵥ fun p => ψ (.inr p.1, p.2)) (q, m) :=
  ActsOn.second U U' ψ (q, m)

theorem normSq_interfaces (ψ : Ket ((Q ⊕ Q') × M)) :
    normSq ψ = normSq (fun p : Q × M => ψ (.inl p.1, p.2)) + normSq fun p : Q' × M => ψ (.inr p.1, p.2) := by
  simp only [normSq, Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- On the image of the memory under `J`, the call `U'` does what `U` does. -/
def ExtendsCall (J : Matrix M' M ℂ) (U : Op (Q × M)) (U' : Op (Q × M')) : Prop :=
  ∀ ψ, U' *ᵥ onMemory J ψ = onMemory J (U *ᵥ ψ)

theorem ExtendsCall.either {J : Matrix M' M ℂ} {U : Op (Q × M)} {V : Op (Q' × M)} {U' : Op (Q × M')}
    {V' : Op (Q' × M')} (hU : ExtendsCall J U U') (hV : ExtendsCall J V V') :
    ExtendsCall J (eitherCall U V) (eitherCall U' V') := by
  intro ψ
  funext ⟨q, m⟩
  rcases q with q | q <;> simp only [onMemory, eitherCall_inl, eitherCall_inr]
  · exact congrFun (hU fun p => ψ (.inl p.1, p.2)) (q, m)
  · exact congrFun (hV fun p => ψ (.inr p.1, p.2)) (q, m)

/-! ## Calls that nearly agree -/

/-- On the states whose memory lies in `L q` when the query is `q`, the calls `U` and `U'` agree up to `ε`, if each is
run between two operators on the memory. -/
def CallsAgree (L : Q → Set (Ket M)) (ε : ℝ) (before after before' after' : Op M) (U U' : Op (Q × M)) : Prop :=
  ∀ ψ : Ket (Q × M), (∀ q, (fun m => ψ (q, m)) ∈ L q) →
    normSq (onMemory after (U *ᵥ onMemory before ψ) - onMemory after' (U' *ᵥ onMemory before' ψ)) ≤ ε ^ 2 * normSq ψ

namespace CallsAgree
variable {ε : ℝ} {X Y X' Y' : Op M} {U U' : Op (Q × M)} {V V' : Op (Q' × M)}

/-- The distinguisher's own registers make no difference. -/
theorem outer [DecidableEq A] {L : Q → Set (Ket M)} (h : CallsAgree L ε X Y X' Y' U U') :
    CallsAgree (fun a : Q × A => L a.1) ε X Y X' Y' (onOuter U) (onOuter U') := by
  intro ψ hψ
  rw [normSq_eq_sum_workSlice, normSq_eq_sum_workSlice ψ, mul_sum]
  refine sum_le_sum fun a _ => le_of_eq_of_le (congrArg normSq (funext fun p => ?_)) (h _ fun q => hψ (q, a))
  simp only [workSlice, Pi.sub_apply, onMemory, onOuter_slice]
  rfl

theorem either {L : Q ⊕ Q' → Set (Ket M)} (hU : CallsAgree (fun q => L (.inl q)) ε X Y X' Y' U U')
    (hV : CallsAgree (fun q => L (.inr q)) ε X Y X' Y' V V') :
    CallsAgree L ε X Y X' Y' (eitherCall U V) (eitherCall U' V') := by
  intro ψ hψ
  simp only [normSq_interfaces, mul_add, Pi.sub_apply, onMemory, eitherCall_inl, eitherCall_inr]
  exact add_le_add (hU (fun p => ψ (.inl p.1, p.2)) fun _ => hψ _) (hV (fun p => ψ (.inr p.1, p.2)) fun _ => hψ _)

/-- At an interface that is not being queried, any two calls agree. -/
theorem zero : CallsAgree (fun _ => {0}) ε X Y X' Y' U U' := by
  intro ψ hψ
  obtain rfl : ψ = 0 := funext fun p => congrFun (hψ p.1) p.2
  simp

end CallsAgree

/-- On the part of the state that the projector `good` selects, the ideal call follows the real one. -/
structure Mirrors [DecidableEq M] (L : Q → Set (Ket M)) (Ψ good good' : Op M) (ε η : ℝ) (real ideal : Op (Q × M)) :
    Prop where
  /-- `ideal Ψ good` is within `ε` of `Ψ real good`. -/
  square : CallsAgree L ε (Ψ * good) 1 good Ψ ideal real
  /-- `real good` is within `η` of `good' real good`. -/
  leak : CallsAgree L η good 1 good good' real real

open Classical in
/-- What a measurement leaves of a memory in `L`: all of it if its outcome agrees with the query, and otherwise
nothing. -/
def onlyIf (agrees : Prop) (L : Set (Ket M)) : Set (Ket M) := if agrees then L else {0}

namespace Mirrors
variable [DecidableEq M] {Ψ good good' : Op M} {ε η : ℝ} {real ideal : Op (Q × M)} {real' ideal' : Op (Q' × M)}

theorem either {L : Q ⊕ Q' → Set (Ket M)} (h : Mirrors (fun q => L (.inl q)) Ψ good good' ε η real ideal)
    (h' : Mirrors (fun q => L (.inr q)) Ψ good good' ε η real' ideal') :
    Mirrors L Ψ good good' ε η (eitherCall real real') (eitherCall ideal ideal') :=
  ⟨h.square.either h'.square, h.leak.either h'.leak⟩

theorem onlyIf {agrees : Prop} {L : Set (Ket M)} (h : agrees → Mirrors (fun _ => L) Ψ good good' ε η real ideal) :
    Mirrors (fun _ => onlyIf agrees L) Ψ good good' ε η real ideal := by
  unfold QuantumIdealCipher.onlyIf
  split_ifs with yes
  · exact h yes
  · exact ⟨.zero, .zero⟩

end Mirrors
end QuantumIdealCipher
