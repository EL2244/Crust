import EKEX.Definitions.Attackers
import Shared.Quantum.Circuits.Implementable

/-! # Circuits whose queries can be damped

A weak measurement of a query, when it detects nothing, multiplies the amplitude of each input `p` by a number `d p` between
0 and 1. So we regard a circuit as an operator that depends on the hash function and on such a damping `d`. The circuit
itself is the case `d = 1`. -/

noncomputable section
namespace EKEX.Watching
open Function Matrix Shared.Quantum

section Query
variable {A B R R' : Type} (w : A ⊕ B ↪ R) (H : (A → Bool) → B → Bool)

/-- The input of a query on the qubits `w`. -/
def queryInput (z : R → Bool) : A → Bool := fun i => z (w (.inl i))

/-- The basis state `z`, with `y` added to the qubits that receive the answer. -/
def addAnswer (y : B → Bool) (z : R → Bool) : R → Bool :=
  fun r => xor (z r) (overwrite w (Sum.elim (fun _ => false) y) (fun _ => false) r)

@[simp] theorem queryInput_addAnswer (y : B → Bool) (z : R → Bool) : queryInput w (addAnswer w y z) = queryInput w z :=
  funext fun i => by simp [queryInput, addAnswer]

@[simp] theorem addAnswer_addAnswer (y : B → Bool) (z : R → Bool) : addAnswer w y (addAnswer w y z) = z :=
  funext fun r => by simp [addAnswer]

theorem involutive_query : Involutive fun z => addAnswer w (H (queryInput w z)) z := fun z => by simp

variable [Fintype A] [Fintype B] [Fintype R]

theorem onWires_xorOracle_eq : onWires w (xorOracle H) = basisMap fun z => addAnswer w (H (queryInput w z)) z := by
  rw [xorOracle, onWires_basisMap]
  refine congrArg basisMap (funext fun z => funext fun r => ?_)
  by_cases h : r ∈ Set.range w
  · obtain ⟨a | b, rfl⟩ := h
    · simp [addAnswer]
    · simp only [addAnswer, overwrite_apply]; rfl
  · simp [addAnswer, overwrite_of_notMem _ _ _ h]

variable [DecidableEq R]

/-- A query, damped by `d`. -/
def dampedQuery (H : (A → Bool) → B → Bool) (d : (A → Bool) → ℝ) : Op (R → Bool) :=
  diagonal (fun z => (d (queryInput w z) : ℂ)) * onWires w (xorOracle H)

theorem dampedQuery_mulVec (d : (A → Bool) → ℝ) (ψ : Ket (R → Bool)) (z : R → Bool) :
    (dampedQuery w H d *ᵥ ψ) z = d (queryInput w z) * ψ (addAnswer w (H (queryInput w z)) z) := by
  rw [dampedQuery, ← mulVec_mulVec, mulVec_diagonal, onWires_xorOracle_eq, basisMap_mulVec_of_involutive (involutive_query w H)]
  rfl

theorem dampedQuery_one : dampedQuery w H 1 = onWires w (xorOracle H) := by simp [dampedQuery]

theorem isUnitary_dampedQuery_one : IsUnitary (dampedQuery w H 1) := by
  rw [dampedQuery_one, onWires_xorOracle_eq]
  exact isIsometry_basisMap (involutive_query w H).injective

theorem conjTranspose_dampedQuery (d : (A → Bool) → ℝ) : (dampedQuery w H d)ᴴ = dampedQuery w H d := by
  ext y z
  simp only [dampedQuery, conjTranspose_apply, diagonal_mul, onWires_xorOracle_eq, basisMap_apply]
  by_cases h : y = addAnswer w (H (queryInput w z)) z
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun e => h (by simp [e])]
    simp

theorem onWires_dampedQuery [Fintype R'] [DecidableEq R'] (e : R ↪ R') (d : (A → Bool) → ℝ) :
    onWires e (dampedQuery w H d) = dampedQuery (w.trans e) H d := by
  rw [dampedQuery, onWires_mul, onWires_onWires, onWires_diagonal]
  rfl

end Query

/-- `Program G a U q g`: the operator `U H d` is a product of `q` damped queries and of `g` other gates, which may borrow `a`
ancillas. -/
inductive Program (G : GateSet) (a : ℕ) {R : Type} [Fintype R] [DecidableEq R] :
    (Hash → (Block → ℝ) → Op (R → Bool)) → ℕ → ℕ → Prop
  | gates {V : Op (R → Bool)} {g depth : ℕ} : Implementable G.gates V g a depth → Program G a (fun _ _ => V) 0 g
  | query (w : Fin 1088 ⊕ Fin 1088 ↪ R) : Program G a (dampedQuery w) 1 0
  | andThen {U V q g q' g'} : Program G a U q g → Program G a V q' g' →
      Program G a (fun H d => V H d * U H d) (q + q') (g + g')

theorem invertible (G : GateSet) : InvertibleGates G.gates := ⟨fun _ h => (G.small h).2, G.inverse⟩

theorem universal (G : GateSet) : toffoliHadamard ⊆ G.gates := by
  rintro _ (rfl | rfl | rfl | rfl)
  · exact G.permutation 1 (by norm_num) (Involutive.toPerm (fun x => ![!x 0]) fun x => funext fun i => by fin_cases i; simp)
  · exact G.permutation 2 (by norm_num)
      (Involutive.toPerm (fun x => ![x 0, xor (x 1) (x 0)]) fun x => funext fun i => by fin_cases i <;> simp)
  · exact G.permutation 3 le_rfl
      (Involutive.toPerm (fun x => ![x 0, x 1, xor (x 2) (x 0 && x 1)]) fun x => funext fun i => by fin_cases i <;> simp)
  · exact G.hadamard

namespace Program
variable {G : GateSet} {a q g : ℕ} {R R' : Type} [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R']
  {U : Hash → (Block → ℝ) → Op (R → Bool)}

theorem isUnitary (h : Program G a U q g) (H : Hash) : IsUnitary (U H 1) := by
  induction h with
  | gates h => exact h.isUnitary (invertible G).unitary
  | query w => exact isUnitary_dampedQuery_one w H
  | andThen _ _ hU hV => exact hV.mul hU

theorem backwards (h : Program G a U q g) : Program G a (fun H d => (U H d)ᴴ) q g := by
  induction h with
  | gates h => exact .gates (h.conjTranspose (invertible G))
  | query w => simp only [conjTranspose_dampedQuery]; exact .query w
  | @andThen _ _ q g q' g' _ _ hU hV =>
    rw [Nat.add_comm q, Nat.add_comm g]
    simp only [conjTranspose_mul]
    exact hV.andThen hU

theorem embed (h : Program G a U q g) (e : R ↪ R') : Program G a (fun H d => onWires e (U H d)) q g := by
  induction h with
  | gates h => exact .gates (h.onWires e)
  | query w => simp only [onWires_dampedQuery]; exact .query _
  | andThen _ _ hU hV => simp only [onWires_mul]; exact hU.andThen hV

end Program

open Classical in
/-- The damping by `r` of the inputs in `S`. -/
def damping {X : Type} (S : X → Prop) (r : ℝ) (p : X) : ℝ := if S p then r else 1

@[simp] theorem damping_one {X : Type} (S : X → Prop) : damping S 1 = 1 := funext fun _ => by simp [damping]

/-- The probability that some weak measurement detects a query: what the damped circuit `V` takes from the squared length. -/
def detection {X : Type} [Fintype X] (V : Op X) (ψ : Ket X) : ℝ := normSq ψ - normSq (V *ᵥ ψ)

theorem detection_mul {X : Type} [Fintype X] (V U : Op X) (ψ : Ket X) :
    detection (V * U) ψ = detection U ψ + detection V (U *ᵥ ψ) := by
  simp only [detection, ← mulVec_mulVec]
  ring

theorem detection_unitary {X : Type} [Fintype X] [DecidableEq X] {V : Op X} (h : IsUnitary V) (ψ : Ket X) :
    detection V ψ = 0 := sub_eq_zero.2 (h.normSq_mulVec ψ).symm

end EKEX.Watching
