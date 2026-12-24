import AnyHardCode.Basic.Tuple

/-! # Lines, rounds and derivations

A line of a proof is also a way of writing a secret, and an inference is also a round trip between Bob and Alice. A
derivation `A ⊢ B` is a staircase, that is, a list of rounds that leads from the line `A` to the line `B`. One calculus,
over any finite field, serves for Part II (shares in `F_p`) and for Parts III and IV (shares in `F_2`).

We ask a little more of a round than Definition 7.1 asks of a gadget. Bob has a field element `u`, Alice has a bit `s` and
a field element `ρ`, and Bob comes to hold `ρ + s u` and nothing else. For `ρ = 0`, the request for `u = 1` is the real one
and the request for `u = 0` is the empty one. What we gain is that rounds can be run inside a secret sharing, share by
share, at no cost. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- A way of writing an element of `F`. Anybody can turn a writing of `v` into a fresh writing of `a v + b`, without
knowing `v`. -/
structure Line (F : Type) [Field F] [Fintype F] [Coded F] : Type 1 where
  Data : Type
  [coded : Coded Data]
  [finite : Finite Data]
  write : F → Law Data
  rewrite : F → F → Data → Law Data
  rewrite_eq : ∀ {v d}, d ∈ (write v).support → ∀ a b, rewrite a b d = write (a * v + b)

attribute [instance] Line.coded Line.finite

section
variable {F : Type} [Field F] [Fintype F] [Coded F]

/-- Whoever has `d` holds the line `A` with the value `v`. -/
abbrev Line.Holds (A : Line F) (v : F) (d : A.Data) : Prop := d ∈ (A.write v).support

/-- The false line. It writes the secret in the clear. -/
def Line.clear (F : Type) [Field F] [Fintype F] [Coded F] : Line F where
  Data := F
  write v := .pure v
  rewrite a b v := .pure (a * v + b)
  rewrite_eq := by simp +contextual

/-- The true line. It writes nothing. -/
def Line.blank (F : Type) [Field F] [Fintype F] [Coded F] : Line F where
  Data := Unit
  write _ := .pure ()
  rewrite _ _ _ := .pure ()
  rewrite_eq _ _ _ := rfl

/-- An inference from `premise` to `conclusion`, as a request from Bob and a reply from Alice. -/
structure Round (F : Type) [Field F] [Fintype F] [Coded F] : Type 1 where
  (premise conclusion : Line F)
  (Memo Request Reply : Type)
  [codedMemo : Coded Memo] [codedRequest : Coded Request] [codedReply : Coded Reply]
  [finiteRequest : Finite Request] [finiteReply : Finite Reply]
  /-- Bob draws a request for `u`, and keeps a memo of how he drew it. -/
  ask : F → Law (Memo × Request)
  /-- Or else he draws it from a writing of `u`, without knowing `u`. -/
  relay : premise.Data → Law Request
  /-- Alice replies, given `s` and `ρ`. -/
  reply : Bool → F → Request → Law Reply
  /-- Bob uses his memo to turn the reply into a writing for the conclusion. -/
  read : Memo → Reply → Law conclusion.Data
  /-- A relay is distributed exactly as a request for the value that Bob holds. -/
  relay_eq : ∀ {u d}, premise.Holds u d → relay d = (ask u).map Prod.snd
  /-- The reply depends on `s` and `ρ` only through `ρ + s u`. So the reply to an empty request shows nothing of `s`. -/
  hide : ∀ {u m q}, (m, q) ∈ (ask u).support → ∀ ρ, reply true ρ q = reply false (ρ + u) q
  /-- Bob comes to hold the conclusion, with that value. -/
  hold : ∀ {u m q}, (m, q) ∈ (ask u).support →
    ∀ ρ, ∀ r ∈ (reply false ρ q).support, ∀ d ∈ (read m r).support, conclusion.Holds ρ d

attribute [instance] Round.codedMemo Round.codedRequest Round.codedReply Round.finiteRequest Round.finiteReply

/-- The greatest number of bits that are sent in a round. -/
def Round.size (R : Round F) : ℕ := width R.Request + width R.Reply

/-- The round for an inference that Bob could make by himself, by the map `f`. -/
def Round.convert (A B : Line F) (f : A.Data → Law B.Data)
    (holds : ∀ v d, A.Holds v d → ∀ d' ∈ (f d).support, B.Holds v d') : Round F where
  premise := A
  conclusion := B
  Memo := Unit
  Request := A.Data
  Reply := A.Data
  ask u := (A.write u).map fun d => ((), d)
  relay d := A.rewrite 1 0 d
  reply s ρ d := A.rewrite (if s then 1 else 0) ρ d
  read _ d := f d
  relay_eq h := by simp [A.rewrite_eq h]
  hide {u m q} h ρ := by
    have : A.Holds u q := by simpa using h
    simp [A.rewrite_eq this, add_comm]
  hold {u m q} h ρ r hr := by
    have : A.Holds u q := by simpa using h
    exact holds ρ r (by simpa [A.rewrite_eq this] using hr)

/-- The round that repeats a line. -/
def Round.id (A : Line F) : Round F := .convert A A (fun d => .pure d) (by simp)

/-- A chain of rounds from `A` to `B`. After its end it repeats `B` forever. -/
structure Derivation (A B : Line F) : Type 1 where
  length : ℕ
  round : ℕ → Round F
  first : (round 0).premise = A
  linked : ∀ j, (round j).conclusion = (round (j + 1)).premise
  done : ∀ j, length ≤ j → round j = .id B

@[inherit_doc] scoped infixr:26 " ⊢ " => Derivation

/-- The total size of the rounds. -/
def Derivation.work {A B : Line F} (d : A ⊢ B) : ℕ := ∑ j ∈ Finset.range d.length, (d.round j).size

end

/-! ## Polynomial time -/

variable {α : Type} {α' : Type} {F : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)] [∀ a, Coded (F a)]

/-- Writing and rewriting take polynomial time. -/
structure Line.Efficient (e : α → Tree) (A : ∀ a, Line (F a)) : Prop where
  bounded : Bounded e fun a => (A a).Data
  write : PApprox (ext e F) fun p => (A p.1).write p.2
  rewrite : PApprox (ext e fun a => F a × F a × (A a).Data) fun p => (A p.1).rewrite p.2.1 p.2.2.1 p.2.2.2

/-- All that the parties do in a round takes polynomial time. -/
structure Round.Efficient (e : α → Tree) (R : ∀ a, Round (F a)) : Prop where
  premise : Line.Efficient e fun a => (R a).premise
  conclusion : Line.Efficient e fun a => (R a).conclusion
  memo : Bounded e fun a => (R a).Memo
  request : Bounded e fun a => (R a).Request
  answer : Bounded e fun a => (R a).Reply
  ask : PApprox (ext e F) fun p => (R p.1).ask p.2
  relay : PApprox (ext e fun a => (R a).premise.Data) fun p => (R p.1).relay p.2
  reply : PApprox (ext e fun a => Bool × F a × (R a).Request) fun p => (R p.1).reply p.2.1 p.2.2.1 p.2.2.2
  read : PApprox (ext e fun a => (R a).Memo × (R a).Reply) fun p => (R p.1).read p.2.1 p.2.2

/-- The derivations have polynomial length, and one machine runs all their rounds in polynomial time. -/
structure Derivation.Efficient (e : α → Tree) {A B : ∀ a, Line (F a)} (d : ∀ a, A a ⊢ B a) : Prop where
  length : PTime e fun a => (d a).length
  round : Round.Efficient (ext e fun _ => ℕ) fun p => (d p.1).round p.2

end AnyHardCode
