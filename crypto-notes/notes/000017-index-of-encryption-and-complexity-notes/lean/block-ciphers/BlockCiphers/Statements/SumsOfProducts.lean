/-! # Every shallow function is a short sum of products

The main theorem, with all its definitions. This file imports nothing. A bit is an element of `Fin 2`, where + is XOR
and * is AND, and `n.log2` is the logarithm rounded down. -/

namespace BlockCiphers.Statements

/-- A formula in n variables whose gates are arbitrary functions of two bits. -/
inductive Formula (n : Nat) : Type
  | var (i : Fin n) | const (c : Fin 2) | gate (op : Fin 2 → Fin 2 → Fin 2) (l r : Formula n)

def Formula.val {n : Nat} (x : Fin n → Fin 2) : Formula n → Fin 2
  | var i => x i | const c => c | gate op l r => op (l.val x) (r.val x)

def Formula.depth {n : Nat} : Formula n → Nat
  | var _ => 0 | const _ => 0 | gate _ l r => max l.depth r.depth + 1

def sum (N : Nat) (g : Fin N → Fin 2) : Fin 2 := Fin.foldl N (fun s j => s + g j) 0
def prod (N : Nat) (g : Fin N → Fin 2) : Fin 2 := Fin.foldl N (fun s j => s * g j) 1

/-- For every choice of T disjoint blocks of variables, f is an XOR of 2^Λ products of T factors, in which factor v does
not depend on the variables of block v. -/
def IsSumOfProducts {n : Nat} (T Λ : Nat) (f : (Fin n → Fin 2) → Fin 2) : Prop :=
  ∀ block : Fin n → Option (Fin T), ∃ h : Fin (2 ^ Λ) → Fin T → (Fin n → Fin 2) → Fin 2,
    (∀ j v x x', (∀ i, block i ≠ some v → x i = x' i) → h j v x = h j v x') ∧
      ∀ x, f x = sum _ fun j => prod _ fun v => h j v x

/-- For every d and large n, a formula of depth d log n is a (T, Λ)-sum of products, where T is any number from
(log n)^c on and Λ ≤ n^(1 - ε), with ε = 1/(k + 1). -/
def ShallowFunctionsAreShortSums : Prop :=
  ∀ d : Nat, ∃ c k N : Nat, ∀ n ≥ N, ∃ Λ : Nat, Λ ^ (k + 1) ≤ n ^ k ∧
    ∀ T ≥ n.log2 ^ c, ∀ φ : Formula n, φ.depth ≤ d * n.log2 → IsSumOfProducts T Λ fun x => φ.val x

end BlockCiphers.Statements
