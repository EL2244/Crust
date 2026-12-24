import ThreeXors.KinderWorld.Moves
import Shared.Complexity.Circuit.Gates

/-! # Circuits in which XOR is free

The wires of such a circuit are some known bits, the hidden inputs, and the outputs of AND gates. A gate multiplies two sums of
earlier wires, and an output is a sum of wires. Every Boolean circuit can be written in this way with the same number of gates. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography

variable {K I O : Type} {t : ℕ}

/-- The known bits K, the inputs I, and t gates. -/
abbrev Wire (K I : Type) (t : ℕ) : Type := K ⊕ I ⊕ Fin t

abbrev Wire.known (i : K) : Wire K I t := .inl i
abbrev Wire.input (v : I) : Wire K I t := .inr (.inl v)
abbrev Wire.gate (g : Fin t) : Wire K I t := .inr (.inr g)

/-- A sum of wires is given by its vector of coefficients. -/
structure AndCircuit (K I O : Type) (t : ℕ) : Type where
  (left right : Fin t → Wire K I t → F2)
  output : O → Wire K I t → F2
  acyclic : ∀ g g', g ≤ g' → left g (.gate g') = 0 ∧ right g (.gate g') = 0

variable [Fintype K] [Fintype I]

/-- On the known bits x and the input c, the wires have the values w and the outputs the values y. -/
structure AndCircuit.Runs (C : AndCircuit K I O t) (x : K → F2) (c : I → F2) (w : Wire K I t → F2) (y : O → F2) : Prop where
  known : ∀ i, w (.known i) = x i
  input : ∀ v, w (.input v) = c v
  gate : ∀ g, w (.gate g) = (C.left g ⬝ᵥ w) * (C.right g ⬝ᵥ w)
  output : ∀ o, C.output o ⬝ᵥ w = y o

/-- The constant 1 and the bits x. -/
def withOne (x : K → F2) : Option K → F2 := fun i => i.elim 1 x

/-- Up to a constant, every function of two bits is a product of two affine functions. -/
theorem gate_is_product (op : F2 → F2 → F2) : ∃ (δ : F2) (l r : F2 × F2 × F2),
    ∀ a b, op a b + δ = (l.1 + l.2.1 * a + l.2.2 * b) * (r.1 + r.2.1 * a + r.2.2 * b) := by
  have by_table : ∀ T : F2 × F2 × F2 × F2, ∃ p : F2 × (F2 × F2 × F2) × F2 × F2 × F2, ∀ a b : F2,
      (if a = 0 then if b = 0 then T.1 else T.2.1 else if b = 0 then T.2.2.1 else T.2.2.2) + p.1 =
        (p.2.1.1 + p.2.1.2.1 * a + p.2.1.2.2 * b) * (p.2.2.1 + p.2.2.2.1 * a + p.2.2.2.2 * b) := by
    decide +kernel
  obtain ⟨⟨δ, l, r⟩, h⟩ := by_table (op 0 0, op 0 1, op 1 0, op 1 1)
  refine ⟨δ, l, r, fun a b => Eq.trans ?_ (h a b)⟩
  obtain rfl | rfl := zero_or_one a <;> obtain rfl | rfl := zero_or_one b <;> simp

theorem exists_andCircuit_of_gates (N : Gates (K ⊕ I) O t) :
    ∃ C : AndCircuit (Option K) I O t, ∀ x c, ∃ w, C.Runs (withOne x) c w (N.run (Sum.elim x c)) := by
  classical
  -- The AND gate g will carry the value of the gate g of N, plus the constant δ g.
  choose δ l r is_product using fun g => gate_is_product (N.op g)
  let one : Wire (Option K) I t → F2 := Pi.single (.known none) 1
  -- The sum of wires that equals the wire v of N, when only the gates below n have been computed.
  let sum (n : ℕ) (v : (K ⊕ I) ⊕ F2 ⊕ Fin t) : Wire (Option K) I t → F2 :=
    v.elim (Sum.elim (fun i => Pi.single (.known (some i)) 1) fun v => Pi.single (.input v) 1)
      (Sum.elim (· • one) fun g => if g.val < n then Pi.single (.gate g) 1 + δ g • one else 0)
  let factor (f : F2 × F2 × F2) (g : Fin t) := f.1 • one + f.2.1 • sum g (N.left g) + f.2.2 • sum g (N.right g)
  have not_later {g g' : Fin t} (le : g ≤ g') (v) : sum g v (.gate g') = 0 := by
    rcases v with (i | v) | b | g''
    · simp [sum]
    · simp [sum]
    · simp [sum, one]
    · by_cases lt : g'' < g
      · simp [sum, one, lt, (lt.trans_le le).ne']
      · simp [sum, lt]
  refine ⟨⟨fun g => factor (l g) g, fun g => factor (r g) g, fun o => sum t (N.out o),
    fun g g' le => by simp [factor, one, not_later le]⟩, fun x c => ?_⟩
  let w : Wire (Option K) I t → F2 := Sum.elim (withOne x) (Sum.elim c fun g => N.value (Sum.elim x c) g + δ g)
  have one_value : one ⬝ᵥ w = 1 := by simp [one, w, withOne]
  have sum_value (n : ℕ) (v) : sum n v ⬝ᵥ w =
      v.elim (Sum.elim x c) (Sum.elim id fun g => if g.val < n then N.value (Sum.elim x c) g else 0) := by
    rcases v with (i | v) | b | g
    · simp [sum, w, withOne]
    · simp [sum, w]
    · simp [sum, one_value]
    · by_cases lt : g.val < n
      · simp only [sum, Sum.elim_inr, ite_eq_left lt, add_dotProduct, smul_dotProduct, one_value]
        simp [w, add_assoc, add_same]
      · simp [sum, lt]
  refine ⟨w, fun _ => rfl, fun _ => rfl, fun g => ?_, fun o => ?_⟩
  · simp only [factor, add_dotProduct, smul_dotProduct, one_value, sum_value, smul_eq_mul, mul_one]
    exact (congrArg (· + δ g) (N.value_eq _ g)).trans (is_product g _ _)
  · simp only [sum_value, Fin.is_lt, ite_true, Gates.run_apply]

/-- A Boolean circuit that reads known data x and the input c can be written with one AND gate for each of its gates. -/
theorem exists_andCircuit {X : Type} [Bits X] [Finite O] {f : X × (I → F2) → O → F2} (h : HasCirc f t) :
    ∃ C : AndCircuit (Option (Idx X)) I O t, ∀ x c, ∃ w, C.Runs (withOne (bits x)) c w (f (x, c)) := by
  obtain ⟨N, computes⟩ := hasCirc_iff_gates.1 h
  let position : Idx (X × (I → F2)) → Idx X ⊕ I := Sum.map id Sigma.fst
  refine (exists_andCircuit_of_gates (N.rename position fun o => ⟨o, ()⟩)).imp fun C runs x c => ?_
  have same_input : (fun i => Sum.elim (bits x) c (position i)) = bits (x, c) := funext fun | .inl _ => rfl | .inr _ => rfl
  have := runs (bits x) c
  rwa [Gates.run_rename, same_input, computes] at this

end ThreeXors.KinderWorld
