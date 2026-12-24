import NodeHiding.ViewDefinitions
import NodeHiding.ProofDraws
/-! The attempt as it runs: the prover stops only where the protocol tests, the coins are hashed, the tail searches two least nonces. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

/-- the least nonce below the cap, and the number of nonces tried -/
def least (g : ℕ → Prop) (cap : ℕ) : Option ℕ := if h : ∃ n, n < cap ∧ g n then some (Nat.find h) else none
def tries (g : ℕ → Prop) (cap : ℕ) : ℕ := (least g cap).elim cap (· + 1)

/-- x, κ, all digests -/
abbrev Pub (K Z : Type) (e : ℕ) := (Fin 8 → K) × (Fin (55 + e - 1) → K) × (Fin n0 → Z)

/-- Any functions of x, κ, the digests and the messages so far (f₁ among them). -/
structure Tail (K F Z By : Type) (e : ℕ) where
  cap₁ : ℕ                                                   -- 2^29 and 2^24, or rounded up
  cap₂ : ℕ
  H : Fin n0 → (Fin e → K) → (Fin 55 → K) → Z
  coin : Pub K Z e → List (Vw K F) → F × F
  ok₁ : Pub K Z e → List (Vw K F) → Prop                     -- tests before the first search
  g₁ : Pub K Z e → List (Vw K F) → ℕ → Prop                  -- 21 zero bits
  cols : Pub K Z e → List (Vw K F) → ℕ → (Fin 48 ↪ Fin n0)
  ok₂ : Pub K Z e → List (Vw K F) → Prop
  g₂ : Pub K Z e → List (Vw K F) → ℕ → Prop                  -- 16 zero bits
  bytes : Pub K Z e → List (Vw K F) → (Fin n0 → Option (Fin e → K)) → ℕ → Option By   -- later tests and the wire

namespace Tail
variable {Z By : Type} {e : ℕ} (R : Tail K F Z By e)
def strat (q : Pub K Z e) (ms : List (Vw K F)) : Coin F := ⟨(R.coin q ms).1, (R.coin q ms).2,
  if R.ok₁ q ms then (least (R.g₁ q ms) R.cap₁).map (R.cols q ms) else none⟩
/-- the same functions as a strategy -/
def hsh : Hsh (Fin 8 → K) (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e :=
  ⟨R.H, fun x κ dg ms => R.strat (x, κ, dg) ms.reduceOption⟩

/-- After n messages ms (43: all): n, the nonces tried in each search, the bytes released.  The first search
follows message 41 (f₁); so holds the opened salts. -/
def out (q : Pub K Z e) (n : ℕ) (ms : List (Vw K F)) (so : Fin n0 → Option (Fin e → K)) : ℕ × ℕ × ℕ × Option By :=
  (n, if 42 ≤ n ∧ R.ok₁ q (ms.drop (n - 42)) then tries (R.g₁ q (ms.drop (n - 42))) R.cap₁ else 0,
    if n = 43 ∧ R.ok₂ q ms then tries (R.g₂ q ms) R.cap₂ else 0,
    if n = 43 ∧ R.ok₂ q ms then (least (R.g₂ q ms) R.cap₂).bind (R.bytes q ms so) else none)

/-- the attempt on the draws d -/
def attempt (x : Fin 8 → K) (W : ℕ → ℕ → K) (d : Dr (Mask K F) (Fin n0) K 55 e) : ℕ × ℕ × ℕ × Option By :=
  let q : Pub K Z e := (x, d.2.1, fun t =>
    R.H t (d.2.2 t) (S.col (colU S (put d.1.1 W) (nat d.1.2) t) + hankel d.2.1 (d.2.2 t)))
  let w := trace (InLive S) (prover S P W d.1) (R.strat q) 43
  R.out q w.2.length w.1 fun t =>
    if ∃ j, ((feed w.2.tail 41).t.map fun c => c j) = some t then some (d.2.2 t) else none

/-- the same values from x and the record -/
def read (x : Fin 8 → K) (r : PRec (Option (Vw K F)) (Coin F) (Fin n0) K Z 55 e) : ℕ × ℕ × ℕ × Option By :=
  R.out (x, r.1, r.2.1) (stopAt S (chal (R.strat (x, r.1, r.2.1)) r.2.2.1.1.reduceOption)) r.2.2.1.1.reduceOption r.2.2.2
end Tail
end NodeHiding
