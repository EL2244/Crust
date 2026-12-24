import MerkleOptimal.Background.Protocols

/-!
# Merkle's protocol on a space where the parties rarely meet

This is the protocol of Section 10. The points are arranged in rows of length `QB`, and the oracle gives each point a
tag and a bit. Alice queries `QA` random points and sends their tags. Bob queries one random row. If he finds one of her
tags he says which, and the secret is the bit of that point. Otherwise both output `false`.
-/

noncomputable section
namespace MerkleOptimal
open Finset Cryptography

section
variable {Q R : Type} {n : ℕ} (O : Q → R)

/-- Ask all the given queries. -/
def askAll : {n : ℕ} → (Fin n → Q) → QueryAlg Q R (Fin n → R)
  | 0, _ => .ret Fin.elim0
  | _ + 1, x => .ask (x 0) fun r => (askAll (Fin.tail x)).map (Fin.cons r)

@[simp] theorem run_askAll (x : Fin n → Q) : (askAll x).run O = fun i => O (x i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih => exact funext (Fin.cases (by simp [askAll]) fun i => by simp [askAll, ih, Fin.tail])

theorem length_asked_askAll (x : Fin n → Q) : ((askAll x).asked O).length = n := by induction n <;> simp [askAll, *]

end

namespace RareMeetings
variable {Row Tag : Type} {QA QB : ℕ}

/-- Alice's tags, or Bob's reply. -/
inductive Message (Tag : Type) (QA : ℕ)
  | tags (tag : Fin QA → Tag)
  | found (index : Option (Fin QA))

open Classical in
/-- The first index of Alice and point of Bob, in a fixed order, that have the same tag. -/
def firstMatch (row : Fin QB → Tag × Bool) : List (Message Tag QA) → Option (Fin QA × Fin QB)
  | .tags tag :: _ => univ.toList.find? fun (i, c) => tag i = (row c).1
  | _ => none

variable (Row Tag QA QB) in
/-- The protocol. A party that needs its answers again repeats its queries, which is free. -/
def protocol [Finite Row] [Nonempty Row] [NeZero QB] :
    OracleProtocol (Row × Fin QB) (Tag × Bool) (Fin QA → Row × Fin QB) Row (Message Tag QA) Bool where
  secretA := unif _
  secretB := unif _
  messages := 2
  sayA x _ := (askAll x).map fun answers => .tags fun i => (answers i).1
  sayB B t := (askAll (B, ·)).map fun row => .found ((firstMatch row t).map Prod.fst)
  keyA x t := (askAll x).map fun answers => if let [_, .found (some i)] := t then (answers i).2 else false
  keyB B t := (askAll (B, ·)).map fun row => if let some (_, c) := firstMatch row t then (row c).2 else false

/-- Alice's message. -/
abbrev tags (H : Row × Fin QB → Tag × Bool) (x : Fin QA → Row × Fin QB) : Message Tag QA := .tags fun i => (H (x i)).1

variable [Finite Row] [Nonempty Row] [NeZero QB]

theorem budget (world : Law (Row × Fin QB → Tag × Bool)) : (protocol Row Tag QA QB).Budget world QA QB := by
  refine budget_of_lists fun H x B => ⟨_, _, (length_asked_askAll H x).le, (length_asked_askAll H (B, ·)).le, ?_⟩
  simp [OracleProtocol.askedA, OracleProtocol.askedB, protocol, List.range_succ]

/-- A point of Bob's row has the tag of one of Alice's points, but is a different point. -/
def FalseMatch (s : Session (protocol Row Tag QA QB)) : Prop :=
  ∃ p : Fin QA × Fin QB, s.coinsA p.1 ≠ (s.coinsB, p.2) ∧ (s.oracle (s.coinsA p.1)).1 = (s.oracle (s.coinsB, p.2)).1

/-- Without a false match, the parties do not meet and output `false`, or Bob names a point of Alice in his row and both
output its bit. -/
theorem outcomes (s : Session (protocol Row Tag QA QB)) (honest : ¬FalseMatch s) :
    (∀ i, (s.coinsA i).1 ≠ s.coinsB) ∧ s.keyA = false ∧ s.keyB = false ∨
    ∃ i, (s.coinsA i).1 = s.coinsB ∧ s.transcript = [tags s.oracle s.coinsA, .found (some i)] ∧
      s.keyA = (s.oracle (s.coinsA i)).2 ∧ s.keyB = (s.oracle (s.coinsA i)).2 := by
  have transcript : s.transcript = [tags s.oracle s.coinsA,
      .found ((firstMatch (s.oracle ⟨s.coinsB, ·⟩) [tags s.oracle s.coinsA]).map Prod.fst)] := by
    simp [Session.transcript, Protocol.transcript, Protocol.history, Protocol.next, OracleProtocol.withOracle, protocol]
  have first (row : Fin QB → Tag × Bool) reply :
    firstMatch row [tags s.oracle s.coinsA, reply] = firstMatch row [tags s.oracle s.coinsA] := rfl
  rw [Session.keyA, Session.keyB, transcript]
  obtain ⟨H, x, B⟩ := s
  cases found : firstMatch (H ⟨B, ·⟩) [tags H x] with
  | none =>
    refine .inl ⟨fun i (meet : _ = B) => ?_, by simp [protocol, first, found]⟩
    simpa [← meet] using List.find?_eq_none.1 found (i, (x i).2)
  | some p =>
    have same : x p.1 = (B, p.2) := by_contra fun ne => honest ⟨p, ne, by simpa using List.find?_some found⟩
    exact .inr ⟨p.1, by simp [protocol, first, found, same]⟩

end RareMeetings
end MerkleOptimal
