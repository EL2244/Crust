import BlockCiphers.Definitions.Scheme

/-! # Pseudorandom functions of logarithmic depth, and ⊕SAT -/

namespace ThreeXors
open Classical

/-- A family of Boolean functions, each of an n-bit key followed by an n-bit input. -/
abbrev Family : Type := (n : Nat) → Bits (Fin (n + n)) → Fin 2

/-- The family has depth O(log n) in the key and the input together. It need not be uniform. -/
def InNC1 (F : Family) : Prop :=
  ∃ c, ∀ n, ∃ φ : Formula (Fin (n + n)), φ.depth ≤ c * n.log2 + c ∧ ∀ z, F n z = φ.val z

/-- The family is secure at the exponent s = a/b: for all large n, its truth table under a uniform key is
2^(n^s)-indistinguishable from a uniform string. A circuit reads the table at fixed positions, so its queries are
non-adaptive. -/
def Secure (F : Family) (a b : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ k, k ^ b ≤ n ^ a →
    Indistinguishable (bits n) (fun key (j : Fin (bits n).length) => F n (append key (bits n)[j]))
      (bits (bits n).length) id (2 ^ k)

/-- A De Morgan formula on v variables, as a complete binary tree of the given depth. A leaf is a literal or a constant.
The gate θ outputs 1 if at least θ of its two children do, so the four gates are 1, OR, AND and 0. -/
inductive Tree (v : Nat) : Nat → Type
  | leaf (i : Option (Fin v)) (c : Fin 2) : Tree v 0
  | gate {d : Nat} (θ : Fin 4) (l r : Tree v d) : Tree v (d + 1)

def Tree.val {v : Nat} (x : Bits (Fin v)) : {d : Nat} → Tree v d → Fin 2
  | _, leaf i c => i.elim 0 x + c
  | _, gate θ l r => if θ.val ≤ (l.val x).val + (r.val x).val then 1 else 0

/-- The binary representation of a De Morgan formula. -/
def Tree.code {v : Nat} : {d : Nat} → Tree v d → List (Fin 2)
  | _, leaf i c => c :: List.ofFn fun j : Fin v => if i = some j then 1 else 0
  | _, gate θ l r => (List.ofFn fun j : Fin 4 => if θ = j then 1 else 0) ++ (l.code ++ r.code)

/-- ⊕SAT is hard at the exponent σ = a/b. For some d and all large v, no circuit of size 2^(v^σ) maps the representation
of every De Morgan formula of depth d log v to the parity of the number of its satisfying assignments. -/
def ParitySatHard (a b : Nat) : Prop :=
  ∃ d N, ∀ v ≥ N, ∀ k, k ^ b ≤ v ^ a → ¬∃ (L : Nat) (A : Bits (Fin L) → Bits Unit), HasCircuit A (2 ^ k) ∧
    ∀ φ : Tree v (d * v.log2),
      (A (fun j => φ.code.getD j 0) ()).val = ((bits v).filter fun x => φ.val x = 1).length % 2

end ThreeXors
