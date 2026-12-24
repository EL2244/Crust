import Mathlib

/-! The finite sets of all tuples of a given length, and of at most a given length. -/

namespace GraphIsomorphism

open Finset

variable (V : Type) [Fintype V]

/-- The tuples of length `l`. -/
def tuples : ℕ → Finset (List V)
  | 0 => {[]}
  | l + 1 => (tuples l ×ˢ univ).map ⟨fun p => p.2 :: p.1, fun _ _ h => Prod.ext (List.cons.inj h).2 (List.cons.inj h).1⟩

/-- The tuples of length at most `w`. -/
def tuplesUpTo [DecidableEq V] (w : ℕ) : Finset (List V) := (range (w + 1)).biUnion (tuples V)

variable {V} {l w : ℕ} {u : List V}

@[simp] theorem mem_tuples : u ∈ tuples V l ↔ u.length = l := by
  induction l generalizing u with
  | zero => simp [tuples]
  | succ l ih =>
    simp only [tuples, mem_map, mem_product, ih, mem_univ, and_true]
    refine ⟨fun ⟨_, len, h⟩ => h ▸ congrArg (· + 1) len, fun len => ?_⟩
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_length_eq_add_one len
    exact ⟨(u, a), Nat.succ.inj len, rfl⟩

@[simp] theorem mem_tuplesUpTo [DecidableEq V] : u ∈ tuplesUpTo V w ↔ u.length ≤ w := by
  simp [tuplesUpTo, Nat.lt_succ_iff]

theorem card_tuples : #(tuples V l) = Fintype.card V ^ l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [tuples, card_map, card_product, ih, card_univ, pow_succ]

theorem sum_tuples_succ {M : Type} [AddCommMonoid M] (f : List V → M) :
    ∑ z ∈ tuples V (l + 1), f z = ∑ z ∈ tuples V l, ∑ a, f (a :: z) := by
  rw [tuples, sum_map, sum_product]
  rfl

end GraphIsomorphism
