import Shared.Probability.Basic
import Shared.Cryptography.Ideal.Simulation
import OneQuantumParty.Definitions.BlackBox

/-!
# Splicing a table into a function

The function of the black-box separation is built from tables of growing length. Each table takes over all strings that
are at least as long as its own, and leaves the shorter ones alone. So it is invisible to any protocol or reduction
whose queries are shorter.
-/

noncomputable section
namespace OneQuantumParty.Separation
open Cryptography
variable {ℓ m κ : ℕ} {f f' : LengthPreserving}

/-- An oracle on strings of `m` bits. The paper writes λ for `m`. -/
abbrev Table (m : ℕ) := Str m → Str m

/-- On strings of at least `m` bits, apply `H` to the first `m` bits and set the others to zero. Elsewhere apply `f`. -/
def splice (f : LengthPreserving) (H : Table m) : LengthPreserving :=
  fun ℓ x => if ℓ < m then f ℓ x else resize ℓ (H (resize m x))

theorem splice_of_lt (f : LengthPreserving) (H : Table m) (h : ℓ < m) : splice f H ℓ = f ℓ :=
  funext fun _ => ite_eq_left h

theorem splice_of_le (f : LengthPreserving) (H : Table m) (h : m ≤ ℓ) (x : Str ℓ) :
    splice f H ℓ x = resize ℓ (H (resize m x)) :=
  ite_eq_right (not_lt.2 h)

theorem resize_of_le (h : m ≤ ℓ) (x : Str ℓ) : resize m x = Fin.take m h x :=
  funext fun i => dite_eq_left (i.2.trans_le h)

theorem resize_resize (h : m ≤ ℓ) (y : Str m) : resize m (resize ℓ y) = y :=
  (resize_of_le h _).trans (funext fun i => dite_eq_left i.2)

/-- A prefix of a uniform string is uniform. -/
theorem law_resize (h : m ≤ ℓ) : law (resize m : Str ℓ → Str m) = unif (Str m) := by
  rw [funext (resize_of_le h), ← unif_map, unif_fun, unif_fun]
  exact Law.pi_map_comp _ (Fin.castLE_injective h)

/-- A value of the spliced function takes one query to the table. -/
theorem hasQueries_splice (f : LengthPreserving) (x : Str ℓ) : HasQueries (fun H : Table m => splice f H ℓ x) 1 :=
  (HasQueries.query (resize m x)).map fun y => if ℓ < m then f ℓ x else resize ℓ y

theorem upTo_congr {s : ℕ} (h : ∀ ℓ ≤ s, f ℓ = f' ℓ) : upTo f s = upTo f' s :=
  funext fun x => by rw [upTo, upTo, h x.1 (Nat.le_of_lt_succ x.1.2)]

/-- The protocol sees the function only on short strings. -/
theorem prob_congr (P : ProtocolFamily) (h : ∀ ℓ ≤ P.size κ, f ℓ = f' ℓ) : P.prob f κ = P.prob f' κ :=
  congrArg (P.protocol κ).prob (upTo_congr h)

/-- The reduction sees the function only on short strings, and the adversary only for small security parameters. -/
theorem inverts_congr {P : ProtocolFamily} (R : P.Reduction) {A A' : P.Adversary} (hf : ∀ k ≤ R.size ℓ, f k = f' k)
    (hℓ : f ℓ = f' ℓ) (hA : ∀ κ ≤ R.size ℓ, A κ = A' κ) : R.inverts f A ℓ = R.inverts f' A' ℓ := by
  have same : P.answer f A (R.size ℓ) = P.answer f' A' (R.size ℓ) := by
    funext q
    rcases q with x | ⟨κ, t⟩
    · exact congrFun (upTo_congr hf) x
    · simp only [ProtocolFamily.answer, hA κ (Nat.le_of_lt_succ κ.2)]
  simp only [ProtocolFamily.Reduction.inverts, same, hℓ]

end OneQuantumParty.Separation
