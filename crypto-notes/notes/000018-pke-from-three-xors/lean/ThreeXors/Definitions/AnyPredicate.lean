import ThreeXors.Definitions.Parities

/-! # Working definitions for other predicates and for noise

A randomized predicate P reads k key bits z and a fresh hidden coin with b values. -/

/-! ## Positions that may repeat -/
namespace NoisyPredicate
open ThreeXors

section
variable {k b : Nat} (P : Bits (Fin k) → Fin b → Fin 2)
/-- The probability over the coin that P outputs 1 on z. -/
noncomputable def rate (z : Bits (Fin k)) : Rat := prob (List.finRange b) fun c => P z c = 1
/-- The output distribution of P depends on z. -/
def Varies : Prop := ∃ z z', rate P z ≠ rate P z'
/-- x' is the key x, or its complement if complementing all inputs leaves the output distribution of P unchanged. -/
def Same {n : Nat} (x' x : Bits (Fin n)) : Prop :=
  x' = x ∨ (∀ z, rate P (fun i => z i + 1) = rate P z) ∧ x' = fun i => x i + 1
/-- The sample space: m tuples of positions, a key of 2^u bits, and m coins. -/
def draws (k b u m : Nat) := pairs (tuples (tuples (bits u) k) m) (pairs (bits (2 ^ u)) (tuples (List.finRange b) m))
/-- What the adversary sees: the positions A and the outputs y. -/
def shown {u m : Nat} (A : Fin m → Fin k → Bits (Fin u)) (y : Bits (Fin m)) : Bits (Fin m × Fin k × Fin u ⊕ Fin m) :=
  Sum.elim (fun (i, l, t) => A i l t) y
def outputs {u m : Nat} (A : Fin m → Fin k → Bits (Fin u)) (x : Bits (Fin (2 ^ u))) (c : Fin m → Fin b) :
    Bits (Fin m) :=
  fun i => P (fun l => nth x (binaryValue (A i l))) (c i)
/-- Given 2^(u + ⌊u/d⌋) outputs, every circuit of a size that L allows fails to find the key with probability at least
1/(S u). -/
def KeyHidden (d : Nat) (S : Nat → Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → ∀ C, HasCircuit C (2 ^ j) →
    prob (draws k b u (2 ^ (u + u / d))) (fun (A, x, c) => Same P (C (shown A (outputs P A x c))) x)
      ≤ 1 - 1 / (S u : Rat)
/-- No circuit of a size that L allows tells the outputs from uniform bits with advantage above 3/4. -/
def LooksUniform (d : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → ∀ C : _ → Bits Unit, HasCircuit C (2 ^ j) →
    prob (draws k b u (2 ^ (u + u / d))) (fun (A, x, c) => C (shown A (outputs P A x c)) () = 1) -
      prob (pairs (tuples (tuples (bits u) k) (2 ^ (u + u / d))) (bits _)) (fun (A, y) => C (shown A y) () = 1) ≤ 3 / 4
end
/-- About 2^(n^ε), for n = 2^u and ε = 1/(20 d (k + 1)). -/
def rare (k d u : Nat) : Nat := 2 ^ 2 ^ (u / (20 * d * (k + 1)))
/-- The predicate Q plus independent noise of rate a/b. For Q = `sum k` this is sparse LPN. -/
def noisy {k : Nat} (Q : Bits (Fin k) → Fin 2) (a b : Nat) (z : Bits (Fin k)) (c : Fin b) : Fin 2 :=
  Q z + NoisyParity.flip a c

end NoisyPredicate

/-! ## Distinct positions, and any number of outputs -/
namespace DistinctPositions
open ThreeXors

/-- The tuples of k distinct positions among n. -/
def edges (n k : Nat) : List (Fin k → Fin n) :=
  (tuples (List.finRange n) k).filter fun S => decide (∀ i j, S i = S j → i = j)
/-- What the adversary sees: the positions in binary, followed by the outputs. -/
def shown {n m k : Nat} (G : Fin m → Fin k → Fin n) (y : Bits (Fin m)) :
    Bits (Fin m × Fin k × Fin (n.log2 + 1) ⊕ Fin m) :=
  Sum.elim (fun (i, l, t) => if (G i l).val.testBit t.val then 1 else 0) y
/-- Goldreich's function with the predicate Q on the hypergraph G. -/
def fn {n m k : Nat} (Q : Bits (Fin k) → Fin 2) (G : Fin m → Fin k → Fin n) (x : Bits (Fin n)) : Bits (Fin m) :=
  fun i => Q fun l => x (G i l)
/-- The sample space: hypergraph, key and coins. -/
def draws (n m k b : Nat) := pairs (tuples (edges n k) m) (pairs (bits n) (tuples (List.finRange b) m))
def outputs {n m k b : Nat} (P : Bits (Fin k) → Fin b → Fin 2) (G : Fin m → Fin k → Fin n) (x : Bits (Fin n))
    (c : Fin m → Fin b) : Bits (Fin m) :=
  fun i => P (fun l => x (G i l)) (c i)

/-! Three assumptions, for n key bits, m n outputs and circuits of size S. -/
section
variable {k b : Nat} (Q : Bits (Fin k) → Fin 2) (P : Bits (Fin k) → Fin b → Fin 2) (m : Nat → Nat)
/-- Every inverter fails with probability at least 1/n^c. -/
def OneWay (c n S : Nat) : Prop := ∀ C, HasCircuit C S →
  prob (pairs (tuples (edges n k) (m n)) (bits n)) (fun (G, x) => fn Q G (C (shown G (fn Q G x))) = fn Q G x)
    ≤ 1 - 1 / ((n ^ c : Nat) : Rat)
/-- Every circuit fails to find the key with probability at least 1/n^c. -/
def KeyHidden (c n S : Nat) : Prop := ∀ C, HasCircuit C S →
  prob (draws n (m n) k b) (fun (G, x, r) => NoisyPredicate.Same P (C (shown G (outputs P G x r))) x)
    ≤ 1 - 1 / ((n ^ c : Nat) : Rat)
/-- No circuit tells the outputs from uniform bits with advantage above 3/4. -/
def LooksUniform (n S : Nat) : Prop := ∀ C : _ → Bits Unit, HasCircuit C S →
  prob (draws n (m n) k b) (fun (G, x, r) => C (shown G (outputs P G x r)) () = 1) -
    prob (pairs (tuples (edges n k) (m n)) (bits _)) (fun (G, y) => C (shown G y) () = 1) ≤ 3 / 4
/-- The stretch is polynomial: m n ≥ n^(1 + 1/d), for some d and all large n. -/
def Long : Prop := ∃ d N, 0 < d ∧ ∀ n ≥ N, n ^ (d + 1) ≤ m n ^ d
end

/-- The assumption T holds against every polynomial size, for all large n. -/
def Always (T : Nat → Nat → Prop) : Prop := ∀ j, ∃ N, ∀ n ≥ N, T n (n ^ j)
/-- The assumption T holds against the sizes that L allows, for all large powers of two. -/
def Powers (T : Nat → Nat → Prop) (L : Nat → Nat → Prop) : Prop := ∃ N, ∀ u ≥ N, ∀ j, L u j → T (2 ^ u) (2 ^ j)
/-- T gives A in the polynomial case, in either of these two forms, and X in the subexponential case. -/
def From (A X : Prop) (T : Nat → Nat → Prop) : Prop := (Always T → A) ∧ InBothCases A X (Powers T)

end DistinctPositions
