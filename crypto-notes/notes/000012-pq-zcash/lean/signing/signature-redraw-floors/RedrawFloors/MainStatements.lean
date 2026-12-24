import RedrawFloors.LevelFloorStatements
import RedrawFloors.TreeSchemeStatement
/-! # Statements: the main theorem, parts (a) to (e), and trees that meet its hypotheses

Each o(1) is read as: for all ε > 0 and every exponent c with q ≤ lam ^ c there is a K that serves as
the threshold for lam, for log Q / log lam and, in (a), for q / v. -/
open Real
noncomputable section
namespace PlainSigFloors

namespace Scheme
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable (sc : Scheme X Y M R0 R SK PK S)

/-- Level lam for qs signatures, against forgers that may also restore their own draws. -/
def LevelR (lam : ℝ) (qs : ℕ) : Prop :=
  ∀ (A : PK → EarlyR X Y M S) (T : ℕ), 1 ≤ T → (∀ k, (A k).Calls qs T) →
    sc.advR sc.verPay A ≤ T * (2 : ℝ) ^ (-lam)

/-- Level lam for qs signatures in the game of the page, with restores to every value read or drawn. -/
def LevelT (lam : ℝ) (qs : ℕ) : Prop :=
  ∀ (A : PK → EarlyR X Y M S) (T : ℕ), 1 ≤ T → (∀ k, (A k).Calls qs T) →
    sc.advT A ≤ T * (2 : ℝ) ^ (-lam)

/-- The level of the page implies the two levels that the lower bounds assume. -/
def LevelsNest : Prop :=
  ∀ (lam : ℝ) (qs : ℕ), (sc.LevelT lam qs → sc.LevelR lam qs) ∧ (sc.LevelR lam qs → sc.Level lam qs)

/-- The hypotheses on the scheme. -/
structure Main (c : ℕ) (lam : ℝ) (Q0 qS v q : ℕ) : Prop where
  bounds : sc.Bounds Q0 qS v
  ver : 1 ≤ v
  gen : Q0 ≤ q
  run : qS + v ≤ q
  low : lam ≤ q
  poly : (q : ℝ) ≤ lam ^ c
  complete : sc.alpha = 1
  msgs : (2 : ℝ) ^ (2 * lam) ≤ Fintype.card M
end Scheme

/-- lam is large, and log lam ≪ log qs ≤ lam. -/
def Range (K lam : ℝ) (qs : ℕ) : Prop :=
  K ≤ lam ∧ K * logb 2 lam ≤ logb 2 qs ∧ (qs : ℝ) ≤ 2 ^ lam

def MainA : Prop :=
  ∀ (ε : ℝ) (c : ℕ), 0 < ε → ∃ K : ℝ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q qs : ℕ) (lam : ℝ),
    sc.Main c lam Q0 qS v q → Range K lam qs → sc.Level lam qs → K ≤ (q : ℝ) / v →
    (2 - ε) * lam * logb 2 qs ≤ v * logb 2 (q / v) ^ 2

def MainB : Prop :=
  ∀ (ε : ℝ) (c : ℕ), 0 < ε → ∃ K : ℝ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q qs : ℕ) (lam : ℝ),
    sc.Main c lam Q0 qS v q → Range K lam qs → sc.Level lam qs →
    (log 2 / 8 - ε) * lam * logb 2 qs ≤ q

/-- Signatures of at most l bits form a type with at most 2 ^ (l + 1) elements. -/
def MainC : Prop :=
  ∀ (ε : ℝ) (c : ℕ), 0 < ε → ∃ K : ℝ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype R0] [Fintype R] [Fintype S] (sc : Scheme X Y M R0 R SK PK S)
    (Q0 qS v q qs : ℕ) (lam l : ℝ),
    sc.Main c lam Q0 qS v q → Range K lam qs → sc.Level lam qs →
    1 ≤ l → (Fintype.card S : ℝ) ≤ 2 ^ (l + 1) →
    (1 - ε) * lam * logb 2 qs * (lam - logb 2 qs / 2)
      ≤ l * logb 2 (exp 1 + exp 1 * v * lam / l) * logb 2 (q * v)

def MainD : Prop :=
  ∀ (ε : ℝ) (c : ℕ), 0 < ε → ∃ K : ℝ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype R0] [Fintype R] [Fintype S] (sc : Scheme X Y M R0 R SK PK S)
    (Q0 qS v q qs : ℕ) (lam l : ℝ),
    sc.Main c lam Q0 qS v q → Range K lam qs → sc.LevelR lam qs → sc.DetQuery →
    1 ≤ l → (Fintype.card S : ℝ) ≤ 2 ^ (l + 1) →
    (1 - ε) * lam * logb 2 qs * (lam - logb 2 qs / 2) ≤ l * logb 2 (q * l / lam)

/-- With L = |pk| + l there are at most 2 ^ (L + 2) pairs of a key and a signature. -/
def MainE : Prop :=
  ∀ (ε : ℝ) (c : ℕ), 0 < ε → ∃ K : ℝ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype R0] [Fintype R] [Fintype PK] [Fintype S] (sc : Scheme X Y M R0 R SK PK S)
    (Q0 qS v q : ℕ) (lam L : ℝ),
    sc.Main c lam Q0 qS v q → K ≤ lam → sc.LevelR lam 1 → sc.DetQuery →
    (Fintype.card PK * Fintype.card S : ℝ) ≤ 2 ^ (L + 2) →
    (1 - ε) * lam ^ 2 ≤ L

/-- The subset tree with b = 2 ^ t and k = L = 2 e.  An oracle answer is a word of length 2 e over [b]. -/
abbrev wordTree (M : Type) (t e : ℕ) :=
  Tree.TREE (L := 2 * e) (B := Fin (2 ^ t)) (K := Fin (2 * e)) (Y := Fin (2 * e) → Fin (2 ^ t)) M id id

/-- These trees meet every hypothesis above at lam = t e, for all Q ≤ 2 ^ lam and each q ≥ 10 e ^ 2 4 ^ t
that is polynomial in lam, with a key and a signature of 9 t 4 ^ t e ^ 3 bits together.  At the least such q
they meet the order of (a), and for t = 5 also that of (b).  The last clause puts such trees beyond every
threshold K. -/
def TreeInstance : Prop :=
  (∀ (t e q c : ℕ) (M : Type) [Fintype M] [Nonempty M], 5 ≤ t → 10 ≤ e →
    10 * e ^ 2 * 4 ^ t ≤ q → q ≤ (t * e) ^ c → 2 ^ (2 * (t * e)) ≤ Fintype.card M →
    (∃ Q0 qS : ℕ, (wordTree M t e).Main c (t * e : ℕ) Q0 qS (2 * e * (2 * e + 1)) q) ∧
    (wordTree M t e).DetQuery ∧
    (∀ N ≤ 2 ^ (t * e), (wordTree M t e).LevelT (t * e : ℕ) N ∧ (wordTree M t e).LevelR (t * e : ℕ) N ∧
      (wordTree M t e).Level (t * e : ℕ) N) ∧
    ∃ _ : Fintype (Tree.Sig (2 * e) (Fin (2 ^ t)) (Fin (2 * e)) (Fin (2 * e) → Fin (2 ^ t))),
      Fintype.card (Tree.Pos (Fin (2 ^ t)) (Fin (2 * e)) → Fin (2 * e) → Fin (2 ^ t)) *
        Fintype.card (Tree.Sig (2 * e) (Fin (2 ^ t)) (Fin (2 * e)) (Fin (2 * e) → Fin (2 ^ t)))
        ≤ 2 ^ (9 * t * 4 ^ t * e ^ 3)) ∧
  (∀ t e : ℕ, 5 ≤ t → 10 ≤ e →
    (2 * e * (2 * e + 1) : ℕ) * logb 2 ((10 * e ^ 2 * 4 ^ t : ℕ) / (2 * e * (2 * e + 1) : ℕ)) ^ 2
      ≤ 30 * ((t * e : ℕ) : ℝ) ^ 2) ∧
  (∀ e : ℕ, 10 * e ^ 2 * 4 ^ 5 ≤ 410 * (5 * e) ^ 2) ∧
  ∀ (K : ℝ) (t : ℕ), 5 ≤ t → (∃ e0 : ℕ, ∀ e ≥ e0, Range K (t * e : ℕ) (2 ^ (t * e)) ∧
      10 * e ^ 2 * 4 ^ t ≤ (t * e) ^ 3) ∧
    (K ≤ t → ∀ e : ℕ, 1 ≤ e → K ≤ ((10 * e ^ 2 * 4 ^ t : ℕ) : ℝ) / (2 * e * (2 * e + 1) : ℕ))
end PlainSigFloors
