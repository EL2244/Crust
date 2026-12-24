import DepthHierarchy.Arithmetic.Unprovable.Forcing
/-!
# What a proof can ask for

A proof by induction needs the largest number with some property. We list this request, and the few others that are needed to give
truth values to formulas. A request is made about some numbers and answered with a number, so the answers can be named like Skolem
terms.
-/
namespace DepthHierarchy.Arithmetic.Unprovable
open ProofSystems

/-- A request about `n` numbers. -/
inductive Request : ℕ → Type
  /-- Compute a term. -/
  | value {n} (t : Term n) : Request n
  /-- Decide a bit of the oracle. -/
  | bit : Request 1
  /-- Decide the gate of a formula. -/
  | gate {n} (φ : Formula n) : Request n
  /-- Find the largest `x`, up to the first of the numbers, for which `φ` is confirmed to have the value `b`. -/
  | witness {n} (φ : Formula (n + 1)) (b : Bool) : Request (n + 1)
  /-- In a short range, find an `x` for which `φ` is not confirmed to be true. -/
  | unconfirmed {n} (φ : Formula (n + 1)) : Request (n + 1)

/-- `Meets d ℓ L r v x`: the values of gates in `L` and the number `x` meet the request `r` about the numbers `v`. Gates have to
be decided only up to level `d`, and for numbers of at most `ℓ` digits. -/
def Meets (d ℓ : ℕ) (L : Set (Literal Gate)) : {n : ℕ} → Request n → (Fin n → ℕ) → ℕ → Prop
  | _, .value t, v, x => x = eval v t
  | _, .bit, v, _ => (.bit (v 0), false) ∈ L ↔ (.bit (v 0), true) ∉ L
  | _, .gate φ, v, _ => rank φ false < d → (∀ i, (v i).size ≤ ℓ) → ((.fails φ v, false) ∈ L ↔ ¬Forces ℓ L φ v false)
  | _, .witness φ b, v, x => x ≤ v 0 ∧
    ∀ z ≤ v 0, Forces ℓ L φ (Fin.snoc (Fin.tail v) z) b → z ≤ x ∧ Forces ℓ L φ (Fin.snoc (Fin.tail v) x) b
  | _, .unconfirmed φ, v, x => x ≤ v 0 ∧
    (v 0 ≤ ℓ → Forces ℓ L φ (Fin.snoc (Fin.tail v) x) true → ∀ z ≤ v 0, Forces ℓ L φ (Fin.snoc (Fin.tail v) z) true)

/-- A name for the input of a search problem, or for the answer to a request about numbers that already have names. -/
inductive Name
  | input
  | answer {n : ℕ} (r : Request n) (v : Fin n → Name)

/-- If each name `a` stands for the number `c a`, the request behind this name is met. -/
def Name.Met (d ℓ : ℕ) (L : Set (Literal Gate)) (c : Name → ℕ) : Name → Prop
  | .input => True
  | .answer r v => Meets d ℓ L r (c ∘ v) (c (.answer r v))

/-- Whoever meets the requests `F` has confirmed a solution of the search problem `Q`. -/
def Witnesses (d : ℕ) (F : Finset Name) (Q : Formula 2) : Prop :=
  ∀ (ℓ : ℕ) (L : Set (Literal Gate)) (c : Name → ℕ), (∀ a, (c a).size ≤ ℓ) → (∀ a ∈ F, a.Met d ℓ L c) →
    ∃ y, Forces ℓ L Q ![c .input, y] true

end DepthHierarchy.Arithmetic.Unprovable
