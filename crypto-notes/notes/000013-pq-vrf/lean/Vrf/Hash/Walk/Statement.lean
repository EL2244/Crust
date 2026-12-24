import Vrf.Hash.Bias.Statement.Schemes
import Vrf.Hash.Statement.Finder
import Vrf.Hash.Walk.Statement.Process
import Vrf.Hash.Walk.Statement.Scheme
/-! # The secret walk (Theorem 6) -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Quantum Vrf.Core
variable {X Msg : Type} (s : Shape)

/-- Honest proofs verify, with the owner's output, under every oracle that holds a table. -/
def Complete : Prop := ∀ (X Msg : Type) (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (m : Msg),
  (∀ g, (scheme s e).gapAt (.fixed g) m () = 0) ∧ (scheme s e).gapAt (rom X) m () = 0
/-- Accepted proofs have k secrets and k paths, and their bytes determine them. -/
def Sizes : Prop := (∀ (Msg : Type) (s : Shape) (g : Point s.k (Key s) Msg → Node) pk m π,
    verify (M := Id) s g pk m π ≠ none → (π.bytes s).length = s.k * (16 + 32 * depth s.h s.kind) ∧
      ∀ π', verify (M := Id) s g pk m π' ≠ none → π.bytes s = π'.bytes s → π = π') ∧
  short.k * (16 + 32 * depth short.h short.kind) = 9184 ∧ long.k * (16 + 32 * depth long.h long.kind) = 560 ∧
  short.keyBytes = 48 ∧ long.keyBytes = 18350096 ∧ ∀ (s : Shape) (pk : Key s), (pk.bytes s).length = s.keyBytes
/-- The points are different strings of bounded length, so the claims below cover the bytes that ref.py hashes. -/
def Encoded : Prop := ∀ s : Shape, ∃ N, Finite {b : Bytes // b.length ≤ N} ∧
  ∃ e : Point s.k (Key s) Input ↪ {b : Bytes // b.length ≤ N}, ∀ p, (e p).1 = p.bytes s

/-! ## Uniqueness and bias, for any key -/
/-- The pair that two proofs name: the two lists of roots if these differ, and else the last place where the checks of the
first table with different openings differ. -/
def clash (g : Point s.k (Key s) Msg → Node) (pk : Key s) (m : Msg) (π π' : Proof s) :
    Option (Point s.k (Key s) Msg × Point s.k (Key s) Msg) :=
  let ends (π : Proof s) := (fits (noted g) (reach (M := Id) s g pk m π) s.kind pk.2).2
  (lastDiff (ends π) (ends π')).or <| ((List.finRange s.k).find? fun j => π j ≠ π' j).bind fun j =>
    lastDiff (reach s (noted g) pk m π j).2 (reach s (noted g) pk m π' j).2
/-- Two different accepted proofs give a collision of any hash, between points that the two checks hashed. -/
def Unique : Prop := ∀ (Msg : Type) (s : Shape) (g : Point s.k (Key s) Msg → Node) pk m π π', π ≠ π' →
  verify (M := Id) s g pk m π ≠ none → verify (M := Id) s g pk m π' ≠ none → ∃ u ∈ clash s g pk m π π',
    Collides g u ∧ u.1 ∈ (verify s (noted g) pk m π).2 ∧ u.2 ∈ (verify s (noted g) pk m π').2
/-- The reduction computes the ends of both paths, and then compares the hashes that `clash` reads. -/
def finder (e : Point s.k (Key s) Msg ↪ X) : Code Unit (Nodes X) ((scheme s e).Claim × Proof s) Unit (Nodes X)
    (Point s.k (Key s) Msg × Point s.k (Key s) Msg) := finally' fun ((pk, m, π), π') => do
  let again (σ : Proof s) (r : Fin s.k → s.Idx × Node) : StateT _ (Prog X (Nodes X)) Bool := do
    ((List.finRange s.k).find? fun j => π j ≠ π' j).elim (pure ()) fun j => (fun _ => ()) <$> reach s (logged e) pk m σ j
    fits (logged e) r s.kind pk.2
  if ∀ j, (π j).2.length = depth s.h s.kind ∧ (π' j).2.length = depth s.h s.kind then
    compare (again π (← each s.k (reach s (oracle e) pk m π))) (again π' (← each s.k (reach s (oracle e) pk m π'))) (.parent 0 0)
  else pure (.parent 0 0, .parent 0 0)
/-- A fork gives a collision at n more calls, under any oracle that holds a table. Under a random oracle it is rare. -/
def Forks : Prop := ∀ (X Msg : Type) (s : Shape) (e : Point s.k (Key s) Msg ↪ X),
  let n := 2 * (s.k + 1) * (2 + depth s.h s.kind) + 2
  Adds (finder s e) All All n ∧ Rare ((scheme s e).forks (rom X)) All (n + 2) ∧
    ∀ E A, Tabled E All → (scheme s e).forks E A ≤ collision E (oracle e) ((finder s e).run A ())
/-- The bounds on bias of the chain tree. An answer may also equal one of the k roots in a point. -/
def Unbiased : Prop := ∀ (X Msg : Type) [Fintype Msg] (s : Shape) (e : Point s.k (Key s) Msg ↪ X),
  Bias.Bounds (scheme s e).toVerifier s.checks ((s.k + 3) / 2 ^ 256)

/-! ## Secrecy, for one key and classical queries

The oracle's domain is finite, so inputs have a bounded length. -/
variable (e : Point s.k (Key s) Msg ↪ X)
/-- One honest owner. A proof opens its own input alone. -/
abbrev owner := (scheme s e).system ((scheme s e).lasting 1)
def proves : X ⊕ (owner s e).Ask ⊕ (owner s e).Entry → Bool | .inr (.inl (.act (.prove ..))) => true | _ => false
/-- At most q hashes and Q proofs. Outputs and challenges have no limit. -/
def Limits (q Q : ℕ) (A : (owner s e).Tester) : Prop := ∀ pk, Law.Calls Sum.isLeft (A pk) q ∧ Law.Calls (proves s e) (A pk) Q
/-- The gap between real and random answers to the challenges. -/
def advantage (A : (owner s e).Tester) : ℝ := |(owner s e).pseudorandom (rom X) (fun _ => unif Node) A|
/-- A query holds an unexposed secret, or some input passes all tables before it is proved. -/
def Secrecy : Prop := ∀ (X Msg : Type) [Finite X] (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (q Q : ℕ) A, s.hides →
  Limits s e q Q A → advantage s e A ≤ q / 2 ^ 128 + survives (2 ^ s.h) Q s.k q
/-- **Theorem 6.** -/
def Theorem6 : Prop := ∀ s ∈ [short, long], ∀ (X Msg : Type) [Finite X] (e : Point s.k (Key s) Msg ↪ X) (q : ℕ) A,
  Limits s e q (2 ^ 10) A → advantage s e A ≤ 2 * q / 2 ^ 128

/-! ## What breaks -/
/-- Given a list of other inputs, prove one that shares the target's index in each table, hash the k secrets, and compare. -/
def aims (target : Msg) {n : ℕ} (other : Fin n → Msg) : (owner s e).Tester := fun pk => do
  let H p : Prog _ (owner s e).Tests Node := call (R := (owner s e).Tests) (.inl (e p))
  let x ← each s.k fun j => do
    let i ← index s H (pk 0) target j 0
    let l ← each n fun a => index s H (pk 0) (other a) j 0
    if ha : ∃ a, l a = i then
      (fun r => r.1.elim 0 fun π => (π j).1) <$> call (R := (owner s e).Tests) (.inr (.inl (.act (.prove 0 (other ha.choose) ()))))
    else pure 0
  let y ← H (.output (pk 0) target x)
  (· = some y) <$> call (R := (owner s e).Tests) (.inr (.inr (0, target)))
/-- **Public indices fail:** k proofs and k (n + 1) + 1 hashes uncover a target. -/
def PublicFails : Prop := ∀ (X Msg : Type) [Finite X] (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (target : Msg) (n : ℕ)
  (other : Fin n ↪ Msg), ¬ s.hides → target ∉ Set.range other → Limits s e (s.k * (n + 1) + 1) s.k (aims s e target other) ∧
    1 - s.k * (1 - 1 / 2 ^ s.h) ^ n - 1 / 2 ^ 256 ≤ advantage s e (aims s e target other)
section
variable {M : Type → Type _} [Monad M] {Q n : ℕ} (H : Point s.k (Key s) Msg → M Node)
/-- The hash, with the secrets taken from a list of indices and exposed secrets. An unexposed secret is guessed as 0. -/
def knowing (seen : Fin Q → Fin s.k → s.Idx × Half) : Point s.k (Key s) Msg → M Node
  | .secret _ c => pure (if h : ∃ u : Fin Q × Fin s.k, addr s u.2 (seen u.1 u.2).1 = c then
      Fin.append (seen h.choose.1 h.choose.2).2 (0 : Half) else 0)
  | p => H p
/-- Take proofs of Q inputs and find their indices. Evaluate n other inputs on the exposed secrets, and test each value. -/
def search (proof : Msg → M (Proof s)) (value : Msg → M (Option Node)) (pk : Key s) (x : Fin Q ⊕ Fin n → Msg) : M Prop := do
  let seen ← each Q fun a => do
    let π ← proof (x (.inl a))
    each s.k fun j => (·, (π j).1) <$> index s H pk (x (.inl a)) j (before (π · |>.1) j)
  let r ← each n fun i => do
    let y ← eval s (knowing s H seen) 0 pk (x (.inr i))
    (· = some y) <$> value (x (.inr i))
  pure (∃ i, r i)
end
/-- Plain search as a player: the values tested are challenges. -/
def searches {Q n : ℕ} (x : Fin Q ⊕ Fin n → Msg) : (owner s e).Tester := fun pk =>
  search s (fun p => call (R := (owner s e).Tests) (.inl (e p)))
    (fun m => (·.1.getD fun _ => (0, [])) <$> call (R := (owner s e).Tests) (.inr (.inl (.act (.prove 0 m ())))))
    (fun m => call (R := (owner s e).Tests) (.inr (.inr (0, m)))) (pk 0) x
/-- **Plain search** with Q proofs and n trials. One trial passes all tables with chance `survives t Q k 1`. -/
def PlainSearch : Prop := ∀ (X Msg : Type) [Finite X] (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (Q n : ℕ)
  (x : Fin Q ⊕ Fin n ↪ Msg), 0 < s.k → Limits s e (Q * s.k + n * (s.k + 1)) Q (searches s e x) ∧
    n * survives (2 ^ s.h) Q s.k 1 / (1 + n * (Q / 2 ^ s.h) ^ s.k) - n / 2 ^ 256 ≤ advantage s e (searches s e x)
/-- At 14 tables of 2^20 and 2^25 inputs the bound of PublicFails is near 1. For 35 tables of 2^14, the chance that 35 uniform
indices each meet one of 2^11 uniform indices lies between 2^-109 and 2^-108. -/
def Figures : Prop := (0.999 : ℝ) ≤ 1 - 14 * (1 - 1 / 2 ^ 20) ^ 2 ^ 25 - 1 / 2 ^ 256 ∧
  let p : ℝ := (1 - (1 - 1 / 2 ^ 14) ^ 2 ^ 11) ^ 35; 1 / 2 ^ 109 < p ∧ p < 1 / 2 ^ 108

def Claim : Prop := Complete ∧ Sizes ∧ Encoded ∧ Unique ∧ Forks ∧ Unbiased ∧ Secrecy ∧ Tails ∧ Trials ∧ Means ∧ Numbers ∧ Theorem6 ∧
  PublicFails ∧ PlainSearch ∧ Figures
end Vrf.Hash.Walk
