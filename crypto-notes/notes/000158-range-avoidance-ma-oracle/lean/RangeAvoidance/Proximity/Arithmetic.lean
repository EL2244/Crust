import RangeAvoidance.Layers.Definitions
import RangeAvoidance.Proximity.Vanishing

/-!
# Computing in the field

What the encoding needs of its field, and that points and the values of vanishing polynomials take polynomial time.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α α' : Type} {F : α → Type} [∀ p, Coded (F p)] [∀ p, Field (F p)]

/-- The elements of the fields are strings of polynomial length, and the operations and the basis `b` take polynomial time. -/
structure Arithmetic (e : α → Tree) (b : ∀ p, ℕ → F p) : Prop where
  add : PAdd e F
  mul : PMul e F
  inv : PTime (ext e F) fun x => x.2⁻¹
  basis : PTime (ext e fun _ => ℕ) fun x => b x.1 x.2
  packed : Packed e F

variable {e : α → Tree} {e' : α' → Tree} {b : ∀ p, ℕ → F p}

theorem Arithmetic.pull (hF : Arithmetic e b) (φ : α' → α) (hφ : PTree e' fun p => e (φ p)) :
    Arithmetic e' fun p => b (φ p) :=
  let ⟨n, pack, unpack, hn, hpack, hunpack, right⟩ := hF.packed
  ⟨hF.add.pull φ hφ, hF.mul.pull φ hφ, hF.inv.pull _ (hφ.ext_map _), hF.basis.pull _ (hφ.ext_map _),
    fun p => n (φ p), fun p => pack (φ p), fun p => unpack (φ p), hn.pull φ hφ, hpack.pull _ (hφ.ext_map _),
    hunpack.pull _ (hφ.ext_map _), fun _ => right _⟩

@[ptime] theorem ptime_point [∀ p, Algebra F2 (F p)] {n : α → ℕ} {x : ∀ p, Str (n p)} (hF : Arithmetic e b) (hn : PTime e n)
    (hx : PTime e x) : PTime e fun p => point (b p) (x p) := by
  obtain ⟨add, -, -, basis, -⟩ := hF
  unfold point
  ptime

/-- The loop adds one basis vector at a time, and updates the values at `x` and at all basis vectors together. -/
@[ptime] theorem ptime_vanishing {t : α → ℕ} {x : ∀ p, F p} (hF : Arithmetic e b) (ht : PTime e t) (hx : PTime e x) :
    PTime e fun p => (vanishing (b p) (t p)).eval (x p) := by
  obtain ⟨add, mul, -, basis, -⟩ := hF
  have bounded := add.bounded
  refine (PTime.recurrence (β := fun p => F p × (Fin (t p) → F p))
    (σ := fun p k => ((vanishing (b p) k).eval (x p), fun i => (vanishing (b p) k).eval (b p i.val)))
    (f := fun p k z => (z.1 * (z.1 + orZero z.2 k), fun i => z.2 i * (z.2 i + orZero z.2 k))) (by ptime)
    (fun p k lt => ?_) ht ?_ (by ptime)).fst
  · simp only [eval_vanishing_succ, orZero, dite_eq_left lt]
  · simp only [eval_vanishing_zero]
    ptime

end RangeAvoidance
