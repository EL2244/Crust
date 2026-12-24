import Vrf.Ring.Statement.Function
/-! # The mode F(k, h) = P(h + in(k)) + out(k) on an ideal permutation (proofs.md, section 3) -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal

/-- Strings of `n` bits. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

section Mode
variable (W₀ : World) (A B : Type) [Fintype A] [Fintype B] [AddCommGroup B] {K : Type} [AddCommGroup K]
/-- The hash `H` of labels, the permutation, and any further independent oracles `W₀`. -/
@[reducible] def ideal : World := ((World.table A B).prod (World.perm B)).prod W₀
variable {W₀ A B}
def hashCall (a : A) : (ideal W₀ A B).Z := .inl (.inl a)
def permCall (x : B) : (ideal W₀ A B).Z := .inl (.inr (.inl x))
/-- Marks the calls of `H`, `P` and its inverse; the further oracles are free. -/
def counted : (ideal W₀ A B).Z → Bool := Sum.isLeft
/-- F(k, H(a)) = P(H(a) + in(k)) + out(k), by one call of each oracle. -/
def mode (i o : K →+ B) : Fn (ideal W₀ A B) K A B := fun k a =>
  { prog := .ask (hashCall a) fun h : B => .ask (permCall (h + i k)) fun y : B => .ret (y + o k)
    val := fun ω => (ω.1.2 : Equiv.Perm B) ((ω.1.1 : A → B) a + i k) + o k
    runs := fun _ => rfl }
/-- The entry (x, P(x)) was asked for, from either side. -/
def Asked (ω : (ideal W₀ A B).Ω) (log : List (ideal W₀ A B).Z) (x : B) : Prop :=
  permCall x ∈ log ∨ .inl (.inr (.inr ((ω.1.2 : Equiv.Perm B) x))) ∈ log
/-- Labels a pair with a key whose entry is in the table of calls. -/
def tableLabeller (i o : K →+ B) : Labeller (mode (W₀ := W₀) (A := A) i o) where
  label ω log a v :=
    if h : ∃ k, Asked ω log ((ω.1.1 : A → B) a + i k) ∧ (mode (W₀ := W₀) i o k a).val ω = v then some h.choose else none
  fits ω log a v k h := by
    split at h
    · rename_i e; cases h; exact e.choose_spec.2
    · cases h
end Mode

/-- Marks the counted oracle calls and every call of the second family. -/
def countedOr {W₀ : World} {A B C : Type} [Fintype A] [Fintype B] [AddCommGroup B] : (ideal W₀ A B).Z ⊕ C → Bool :=
  Sum.elim counted fun _ => true

/-- Committing, for any group of blocks: with `q` calls, presented pairs and listed keys in all, the error is at most
q² |ker out| / (|B| / 2). -/
def IdealCom : Prop :=
  ∀ (W₀ : World) (A B K : Type) [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] (i o : K →+ B),
    Injective i → ∀ (B' : ComAdv (ideal W₀ A B) K A B) (c n q : ℕ), B'.Calls countedOr c →
    Leaves (·.length ≤ n) B' → c + n ≤ q →
    com (tableLabeller i o) B' ≤ 2 * (q : ℝ) ^ 2 * Nat.card o.ker / Fintype.card B

/-- Committing at the page's sizes: ε_com ≤ q²/2^287. -/
def IdealComAscon : Prop :=
  ∀ (W₀ : World) (A B K : Type) [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] [Fintype K] (i o : K →+ B),
    Fintype.card B = 2 ^ 320 → Fintype.card K = 2 ^ 160 → Injective i → Nat.card o.ker = 2 ^ 32 →
    ∀ (B' : ComAdv (ideal W₀ A B) K A B) (c n q : ℕ), B'.Calls countedOr c →
    Leaves (·.length ≤ n) B' → c + n ≤ q → com (tableLabeller i o) B' ≤ (q : ℝ) ^ 2 / 2 ^ 287

/-- Committing with the labeller that reads no calls: a second key that fits a listed pair has its entry among the calls,
or its entry was never asked for. -/
def IdealComAny : Prop :=
  ∀ (W₀ : World) (A B K : Type) [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] [Fintype K] (i o : K →+ B),
    Injective i → ∀ (B' : ComAdv (ideal W₀ A B) K A B) (c n q : ℕ), B'.Calls countedOr c →
    Leaves (·.length ≤ n) B' → c + n ≤ q →
    com (anyLabeller (mode i o)) B'
      ≤ 2 * (q : ℝ) ^ 2 * Nat.card o.ker / Fintype.card B + 2 * n * Fintype.card K / Fintype.card B

/-- The same at the page's sizes: q²/2^287 + n/2^159. -/
def IdealComAnyAscon : Prop :=
  ∀ (W₀ : World) (A B K : Type) [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] [Fintype K] (i o : K →+ B),
    Fintype.card B = 2 ^ 320 → Fintype.card K = 2 ^ 160 → Injective i → Nat.card o.ker = 2 ^ 32 →
    ∀ (B' : ComAdv (ideal W₀ A B) K A B) (c n q : ℕ), B'.Calls countedOr c →
    Leaves (·.length ≤ n) B' → c + n ≤ q → com (anyLabeller (mode i o)) B' ≤ (q : ℝ) ^ 2 / 2 ^ 287 + n / 2 ^ 159

/-- Weak PRF, the five terms, for any group of blocks: `q` bounds the calls and the evaluations together. -/
def IdealPrf : Prop :=
  ∀ (W₀ : World) (A B K : Type) [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] [Fintype K] (i o : K →+ B),
    Injective i → ∀ (U : ℕ) (D : PrfAdv (ideal W₀ A B) U A B) (q : ℕ), D.Calls countedOr q →
    prf (mode i o) D ≤ (q : ℝ) ^ 2 / (2 * Fintype.card B) + q ^ 5 / 120 * (Fintype.card K / Fintype.card B) ^ 4
      + q ^ 3 / 6 * (Nat.card o.range / Fintype.card B) ^ 2 + 4 * U * q / Fintype.card K + 2 * q / Nat.card o.range
      + q ^ 2 / (2 * Fintype.card B)

/-- Weak PRF at the page's sizes, 2^320 blocks and 2^160 keys: 3q/2^128 for up to 2^29 keys and 4q/2^128 for up to 2^30. -/
def IdealPrfAscon : Prop :=
  ∀ (W₀ : World) (A B K : Type) [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup K] [Fintype K] (i o : K →+ B),
    Fintype.card B = 2 ^ 320 → Fintype.card K = 2 ^ 160 → Injective i → Nat.card o.ker = 2 ^ 32 →
    ∀ (U : ℕ) (D : PrfAdv (ideal W₀ A B) U A B) (q : ℕ), D.Calls countedOr q →
    (U ≤ 2 ^ 29 → prf (mode i o) D ≤ 3 * q / 2 ^ 128) ∧ (U ≤ 2 ^ 30 → prf (mode i o) D ≤ 4 * q / 2 ^ 128)

end Vrf.Ring
