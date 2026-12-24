import OneWayToHiding.Definitions.Walk
import OneWayToHiding.Definitions.Extractors
import OneWayToHiding.Circuits.Operations

/-! # From her circuit to the walk

An attacker that is cut into blocks gives a `BlockSetting`, and hence a walk. `Blocks.Programs` says what it means to carry out
`t` steps of that walk by programs. There are two ways to do so, with quantum random-access memory and without it. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q : Type}

/-! ## Between two blocks -/

/-- What comes between two blocks: nothing, or a query with its wires. The bit is `true` for a side query. -/
abbrev Junction (a b : ℕ) (Q : Type) : Type := Option (Bool × (Fin a ⊕ Fin b ↪ Q))

namespace Junction

/-- The basis state after the junction. -/
def apply (O side : Oracle a b) : Junction a b Q → (Q → Bool) → Q → Bool
  | none => id
  | some (false, w) => answer w O
  | some (true, w) => answer w side

/-- The junction is a query whose input lies in `S`. -/
def Crucial (S : Set (Bits a)) : Junction a b Q → (Q → Bool) → Prop
  | some (false, w) => (input w · ∈ S)
  | _ => fun _ => False

theorem apply_involutive (O side : Oracle a b) : ∀ j : Junction a b Q, Involutive (apply O side j)
  | none => fun _ => rfl
  | some (false, w) => answer_involutive w O
  | some (true, w) => answer_involutive w side

theorem crucial_apply (S : Set (Bits a)) (O side : Oracle a b) (j : Junction a b Q) (z : Q → Bool) :
    Crucial S j (apply O side j z) ↔ Crucial S j z := by
  rcases j with _ | ⟨_ | _, w⟩ <;> simp [Crucial, apply]

theorem apply_congr {S : Set (Bits a)} {O O' : Oracle a b} (agree : ∀ x, x ∉ S → O' x = O x) (side : Oracle a b)
    {j : Junction a b Q} {z : Q → Bool} (h : ¬Crucial S j z) : apply O' side j z = apply O side j z := by
  rcases j with _ | ⟨_ | _, w⟩
  exacts [rfl, answer_congr w O' z (agree _ h), rfl]

variable [Fintype Q] [DecidableEq Q]

theorem isQuery (S : Set (Bits a)) (O side : Oracle a b) (j : Junction a b Q) : IsUnitary (basisMap (apply O side j)) ∧
    basisMap (apply O side j) * proj (Crucial S j) = proj (Crucial S j) * basisMap (apply O side j) := by
  classical
  refine ⟨isIsometry_basisMap (apply_involutive O side j).injective, ext_ket fun x => funext fun z => ?_⟩
  simp only [← mulVec_mulVec, basisMap_mulVec_of_involutive (apply_involutive O side j), Function.comp_apply, proj_mulVec,
    crucial_apply]

theorem agree {S : Set (Bits a)} {O O' : Oracle a b} (h : ∀ x, x ∉ S → O' x = O x) (side : Oracle a b) (j : Junction a b Q) :
    basisMap (apply O' side j) * (1 - proj (Crucial S j)) = basisMap (apply O side j) * (1 - proj (Crucial S j)) := by
  classical
  refine ext_ket fun x => funext fun z => ?_
  simp only [← mulVec_mulVec, basisMap_mulVec_of_involutive (apply_involutive _ side j), Function.comp_apply, sub_mulVec,
    one_mulVec, Pi.sub_apply, proj_mulVec, crucial_apply]
  by_cases hz : Crucial S j z
  · simp only [ite_eq_left hz, sub_self]
  · simp only [apply_congr h side hz]

end Junction

/-! ## Blocks -/

/-- The attacker, cut into `n` blocks of at most `h` of her gates and accesses.
`query i` comes between the blocks `i` and `i + 1`. -/
structure Blocks (A : Attacker a b) (h n : ℕ) where
  block : ℕ → Circuit a b A.Qubit
  query : ℕ → Junction a b A.Qubit
  pos : 0 < n
  length_le : ∀ i, (block i).length ≤ h
  mem_block : ∀ i, ∀ o ∈ block i, o ∈ A.circuit ∧ ((∃ g, o = .gate g) ∨ ∃ m, o = .access m)
  op_eq : ∀ O side, A.circuit.op O side =
    (block (n - 1)).op O side * evolve (fun i => basisMap (Junction.apply O side (query i)) * (block i).op O side) (n - 1)

namespace Blocks
variable {A : Attacker a b} {h n : ℕ} (B : Blocks A h n)

def setting (s : Setting A) : BlockSetting (A.Qubit → Bool) where
  start := s.start
  block i := (B.block i).op s.O s.side
  accepting z := z A.output = true
  crucial i := Junction.Crucial s.S (B.query i)
  O₀ i := basisMap (Junction.apply s.O₀ s.side (B.query i))
  O₁ i := basisMap (Junction.apply s.O₁ s.side (B.query i))
  O i := basisMap (Junction.apply s.O s.side (B.query i))
  start_isState := s.start_isState
  block_isUnitary _ := Circuit.isUnitary_op ..
  isQuery i U hU := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl <;> exact Junction.isQuery ..
  agree i U hU := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    exacts [Junction.agree (fun x hx => (s.agree x hx).1) .., Junction.agree (fun x hx => (s.agree x hx).2) ..]

/-- Programs that make `t` steps of the two walks and then measure. -/
structure Programs (t : ℕ) : Type 1 where
  Ancilla : Type
  [fintype : Fintype Ancilla]
  [decidableEq : DecidableEq Ancilla]
  detect : Program a b (A.Qubit ⊕ Ancilla)
  /-- The finding walk, for each value of its parameter u. -/
  find : ℝ → Program a b (A.Qubit ⊕ Ancilla)
  detect_eq : ∀ s : Setting A, detect.outputs s.O s.side s.S Set.univ (sideBySide s.start zeros) = (B.setting s).flagProb n t
  le_find : ∀ u (s : Setting A), (B.setting s).findProb n u t ≤ (find u).outputs s.O s.side s.S s.S (sideBySide s.start zeros)

attribute [instance] Programs.fintype Programs.decidableEq

/-- Each of the programs has at most this cost and this memory. -/
def Programs.Uses {B : Blocks A h n} {t : ℕ} (K : B.Programs t) (p : Prices) (cost : ℝ) (memory : ℕ) : Prop :=
  (K.detect.cost p ≤ cost ∧ K.detect.memory ≤ memory) ∧ ∀ u, (K.find u).cost p ≤ cost ∧ (K.find u).memory ≤ memory

end Blocks
end OneWayToHiding
