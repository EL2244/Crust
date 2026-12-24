import MerklePuzzles.Definitions.Algorithms
import MerklePuzzles.Cost.Model

/-!
# Algorithms on bits, in an arbitrary model

The statements speak of circuits and programs that read bits, toss fair coins and write bits. This file says the same of
a routine in any model (`Realized`). For circuits and for programs the two notions agree, up to `n ^ o(1)` in the cost
(`Measures`), and this is all that the rest of the proof knows about gates and instructions.
-/

noncomputable section
namespace MerklePuzzles
open Filter

/-- A string of bits, one to an entry. -/
def Words.ofBits {m : ℕ} (x : BitString m) : Words := fun i => if h : i < m then (x ⟨i, h⟩).toNat else 0

/-- The input at the even places, and the coins at the odd places. -/
def Words.withCoins {m r : ℕ} (x : BitString m) (coins : BitString r) : Words :=
  fun i => if i % 2 = 0 then ofBits x (i / 2) else ofBits coins (i / 2)

/-- A relation "this algorithm costs at most so much", such as `InTime`, or `InSize` at all large lengths. -/
abbrev NotionOfCost :=
  ∀ {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)], (∀ N, X N → Law (Y N)) → (ℕ → ℝ) → Prop

variable [Scale] [Model]

/-- The model can compute the length `m`, which is at most `n ^ (a + o(1))`. -/
structure KnownLength (m : ℕ → ℕ) (a : ℝ) : Prop where
  runs : Runs 0 fun N _ => Words.single (m N)
  grows : Grows m a

/-- At all large lengths, a routine of cost `n ^ (a + o(1))` with fair coins has exactly the distribution `A`. -/
def Realized (a : ℝ) {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] (A : ∀ N, X N → Law (Y N)) : Prop :=
  ∃ (r : ℕ → ℕ) (F : Routine), KnownLength r a ∧ Runs a F ∧ ∀ᶠ N in atTop, ∀ x,
    (law fun coins : BitString (r N) => F N (Words.withCoins (wires x) coins)) =
      (A N x).map fun y => Words.ofBits (wires y)

/-- The model measures the same thing as `HasCost`, up to `n ^ o(1)`. -/
structure Measures (HasCost : NotionOfCost) : Prop where
  /-- A routine is a real algorithm. This is used for the parties and for the solver. -/
  cost {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {A : ∀ N, X N → Law (Y N)} {a b : ℝ} :
    KnownLength (fun N => Written.length (X N)) a → KnownLength (fun N => Written.length (Y N)) a →
    Realized a A → a < b → HasCost A fun N => (scale N : ℝ) ^ b
  /-- A real algorithm is a routine. This is used for the attacker. -/
  realized {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {A : ∀ N, X N → Law (Y N)} {a : ℝ}
    {T : ℕ → ℝ} {t : ℕ → ℕ} :
    KnownLength (fun N => Written.length (X N)) a → KnownLength (fun N => Written.length (Y N)) a →
    HasCost A T → KnownLength t a → (∀ᶠ N in atTop, T N ≤ t N) → Realized a A

end MerklePuzzles
