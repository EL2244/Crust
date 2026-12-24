import RangeAvoidance.Encoding.Identities
import Shared.Complexity.Circuit.Gates

/-!
# A circuit as quadratic constraints (Definition 10.1 and Section 10.4)

One circuit is run at all positions at once. It reads the position and the entries around it, and has to accept
everywhere. There is a table for each bit of the position, each bit of the entry and each gate, as in the paper's
straight-line programs. The bits of the position are tied down by the one equation that they spell the point, where the
paper has a linearized polynomial for each.
-/

noncomputable section

namespace RangeAvoidance.Program

open Complexity

variable {h n s : ℕ} {F R : Type} [Field F] [Algebra F2 F] {b : ℕ → F}

/-- The inputs of the circuit: the bits of the position, and those of the entries around it. -/
abbrev Input (h n : ℕ) : Type := Fin h ⊕ Option (Fin h) × Fin n

/-- The tables: the bits of the position, the bits of the entry, and the gates. -/
abbrev Wire (h n s : ℕ) : Type := Fin h ⊕ Fin n ⊕ Fin s

/-- The values of the inputs at the position `a`. -/
def inputsAt (a : Fin h → R) (v : Around h (Fin n → R)) : Input h n → R := Sum.elim a fun x => v x.1 x.2

/-- The value that the gate number `g` sees on a wire. -/
def seen (v : Around h (Wire h n s → F)) (g : ℕ) (w : Input h n ⊕ F2 ⊕ Fin s) : F :=
  w.elim (inputsAt (fun t => v none (.inl t)) fun j i => v j (.inr (.inl i)))
    (Sum.elim (algebraMap F2 F) fun g' => if g'.val < g then v none (.inr (.inr g')) else 0)

/-- An operation on two bits as a polynomial. -/
def operation (op : F2 → F2 → F2) (x y : F) : F :=
  algebraMap F2 F (op 0 0) + algebraMap F2 F (op 0 0 + op 1 0) * x + algebraMap F2 F (op 0 0 + op 0 1) * y +
    algebraMap F2 F (op 0 0 + op 1 0 + op 0 1 + op 1 1) * (x * y)

/-- The constraints: every value is a bit, every gate is right, the circuit accepts, and the position is the true one. In
characteristic two a sum is also a difference. -/
def constraint (b : ℕ → F) (C : Gates (Input h n) Unit s) (i : Wire h n s ⊕ Fin s ⊕ Bool) : Constraint h (Wire h n s) F :=
  fun x v => i.elim (fun k => v none k * v none k + v none k) <| Sum.elim
    (fun g => v none (.inr (.inr g)) + operation (C.op g) (seen v g.val (C.left g)) (seen v g.val (C.right g)))
    fun last => bif last then seen v s (C.out ()) + 1 else ∑ t : Fin h, b t.val * v none (.inl t) + x

theorem constraint_isQuadratic (C : Gates (Input h n) Unit s) (i : Wire h n s ⊕ Fin s ⊕ Bool) :
    (constraint b C i).IsQuadratic := by
  intro d v low
  have wire (g : ℕ) (w : Input h n ⊕ F2 ⊕ Fin s) : LowDegree d fun x => seen (v x) g w := by
    rcases w with (t | x) | c | g'
    · exact low _ _
    · exact low _ _
    · exact .const (algebraMap F2 F c)
    · by_cases lt : g'.val < g
      · simpa [seen, lt] using low _ _
      · simpa [seen, lt] using .const 0
  have le : d ≤ d + d + 1 := by omega
  rcases i with k | g | _ | _
  · exact (((low _ _).mul (low _ _)).mono (Nat.le_succ _)).add ((low _ _).mono le)
  · exact ((low _ _).mono le).add (((((LowDegree.const _).add ((wire _ _).const_mul _)).add ((wire _ _).const_mul _)).mono
      le).add ((((wire _ _).mul (wire _ _)).const_mul _).mono (Nat.le_succ _)))
  · exact ((LowDegree.sum fun t : Fin h => (low none (.inl t)).const_mul (b t.val)).mono le).add .self
  · exact ((wire _ _).add (.const 1)).mono le

theorem seen_bits (v : Around h (Wire h n s → F2)) (g : ℕ) (w : Input h n ⊕ F2 ⊕ Fin s) :
    seen (fun j k => algebraMap F2 F (v j k)) g w =
      algebraMap F2 F (w.elim (inputsAt (fun t => v none (.inl t)) fun j i => v j (.inr (.inl i)))
        (Sum.elim id fun g' => if g'.val < g then v none (.inr (.inr g')) else 0)) := by
  rcases w with (t | x) | c | g'
  · rfl
  · rfl
  · rfl
  · by_cases lt : g'.val < g <;> simp [seen, lt]

theorem operation_bits (op : F2 → F2 → F2) (x y : F2) :
    operation op (algebraMap F2 F x) (algebraMap F2 F y) = algebraMap F2 F (op x y) := by
  simp only [operation, ← map_mul, ← map_add]
  refine congrArg _ ?_
  rcases F2.eq_zero_or_one x with rfl | rfl <;> rcases F2.eq_zero_or_one y with rfl | rfl <;>
    generalize op 0 0 = p, op 1 0 = q, op 0 1 = r, op 1 1 = t <;> revert p q r t <;> decide

/-- The first constraints say that the values are bits. -/
theorem exists_bit {x : F} (zero : x * x + x = 0) : ∃ c, x = algebraMap F2 F c := by
  rcases mul_eq_zero.1 (by linear_combination zero : x * (x + 1) = 0) with eq | eq
  · exact ⟨0, by simpa using eq⟩
  · exact ⟨1, by simpa using CharTwo.add_eq_zero.1 eq⟩

/-- On bits, the constraints say that the position is `a`, that the gates have their true values, and that the circuit
accepts. -/
theorem constraint_bits_iff (hb : Independent b (h + 3)) (C : Gates (Input h n) Unit s) (a : Str h)
    (v : Around h (Wire h n s → F2)) :
    (∀ i, constraint b C i (site b a 0) (fun j k => algebraMap F2 F (v j k)) = 0) ↔ (fun t => v none (.inl t)) = a ∧
      C.value (inputsAt a fun j i => v j (.inr (.inl i))) = (fun g => v none (.inr (.inr g))) ∧
      C.run (inputsAt a fun j i => v j (.inr (.inl i))) () = 1 := by
  have position : constraint b C (.inr (.inr false)) (site b a 0) (fun j k => algebraMap F2 F (v j k)) = 0 ↔
      (fun t => v none (.inl t)) = a := by
    have : ∑ t : Fin h, b t.val * algebraMap F2 F (v none (.inl t)) = site b (fun t => v none (.inl t)) 0 := by
      simp [site, point, Fin.sum_univ_add, Algebra.smul_def, mul_comm]
    refine CharTwo.add_eq_zero.trans ?_
    rw [this]
    exact ⟨hb.injOn_coset 0 (Finset.mem_univ _) (Finset.mem_univ _), fun eq => by rw [eq]⟩
  generalize hx : inputsAt (fun t => v none (.inl t)) (fun j i => v j (.inr (.inl i))) = x
  have gate (g : Fin s) : constraint b C (.inr (.inl g)) (site b a 0) (fun j k => algebraMap F2 F (v j k)) = 0 ↔
      v none (.inr (.inr g)) = C.op g (Gates.read x (fun g => v none (.inr (.inr g))) g (C.left g))
        (Gates.read x (fun g => v none (.inr (.inr g))) g (C.right g)) := by
    refine CharTwo.add_eq_zero.trans ?_
    rw [seen_bits, seen_bits, operation_bits, hx]
    exact (algebraMap F2 F).injective.eq_iff
  have accepts (values : C.value x = fun g => v none (.inr (.inr g))) :
      constraint b C (.inr (.inr true)) (site b a 0) (fun j k => algebraMap F2 F (v j k)) = 0 ↔ C.run x () = 1 := by
    refine CharTwo.add_eq_zero.trans ?_
    rw [seen_bits, hx, ← map_one (algebraMap F2 F), (algebraMap F2 F).injective.eq_iff, Gates.run, values]
    simp only [Fin.is_lt, ite_true]
  constructor
  · intro all
    obtain rfl := position.1 (all _)
    have values := C.value_unique x fun g => (gate g).1 (all _)
    exact hx ▸ ⟨rfl, values, (accepts values).1 (all _)⟩
  · rintro ⟨rfl, values, run⟩ (k | g | _ | _)
    · exact CharTwo.add_eq_zero.2 (by rw [← map_mul, F2.mul_self])
    · rw [hx] at values
      rw [gate, ← congrFun values g, ← values]
      exact C.value_eq x g
    · exact position.2 rfl
    · rw [hx] at values run
      exact (accepts values).2 run

end RangeAvoidance.Program
