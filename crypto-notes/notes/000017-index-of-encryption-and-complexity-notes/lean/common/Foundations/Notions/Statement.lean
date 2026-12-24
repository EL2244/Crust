import Foundations.Notions.Circuits

/-! # Algorithms, efficiency and public-key encryption

`t` is the security parameter. -/

noncomputable section
namespace Notions
open Crypto Fin

/-- An algorithm gives, for every `t`, a map from strings of `a t` bits to strings of `b t` bits
(sums of lengths are taken pointwise in `t`). -/
abbrev Algorithm (a b : ℕ → ℕ) : Type := (t : ℕ) → Bits (Fin (a t)) → Bits (Fin (b t))

/-- A notion of efficiency: a predicate on algorithms. -/
abbrev Efficiency : Type := ∀ ⦃a b : ℕ → ℕ⦄, Algorithm a b → Prop

/-- Input length, output length and circuit size are all bounded by a polynomial. -/
def PolySize : Efficiency := fun a b f => ∃ c, ∀ t, a t ≤ poly c t ∧ b t ≤ poly c t ∧ HasCircuit (f t) (poly c t)

/-- Converts a bit string into a machine string. -/
def toVec {n : ℕ} (x : Bits (Fin n)) : BitVec n := .ofFnLE fun i => x i = 1

/-- The lengths are values of length expressions, and a single classical program computes `f t`,
always correctly and in polynomial time. -/
def PolyTime : Efficiency := fun a b f =>
  ∃ (la lb : LenExpr) (P : Prog (Adjoin Empty) Empty) (c : ℕ), a = la.eval ∧ b = lb.eval ∧ P.classical ∧
    P.Solves (fun t => .compute (toWords ∘ toVec) (toVec ∘ f t)) (fun t => { time := poly c t }) 1

/-- For each `C`, the property `P t S` holds with `S = t ^ C` once `t` is large enough. -/
def AtEveryPolynomial (P : (t S : ℕ) → Prop) : Prop := ∀ C, ∀ᶠ t in Filter.atTop, P t (t ^ C)

/-- A public-key scheme encrypting a single bit, whose secret key is the string of coins used in key generation. -/
structure PublicKeyEncryption : Type where
  (coins keyLen encCoins ctLen : ℕ → ℕ)
  key : Algorithm coins keyLen
  enc : Algorithm (keyLen + 1 + encCoins) ctLen
  dec : Algorithm (coins + ctLen) 1

/-- The preorder encoding of the formula. A leaf is written as its constant followed by the indicator vector of
its input; a gate as the indicator vector of `θ` followed by the encodings of its children. -/
def Threshold.code {n m : ℕ} : {d : ℕ} → Threshold (Fin n) m d → List (ZMod 2)
  | _, .leaf i c => c :: List.ofFn fun j : Fin n => if i = some j then 1 else 0
  | _, .gate θ g => (List.ofFn fun j : Fin (m + 2) => if θ = j then 1 else 0) ++ (List.ofFn fun j => (g j).code).flatten

end Notions
