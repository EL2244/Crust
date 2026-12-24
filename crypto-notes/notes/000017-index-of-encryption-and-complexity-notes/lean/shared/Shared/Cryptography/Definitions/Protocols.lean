import Shared.Probability.Definitions

/-! # Two parties who agree on a key -/

noncomputable section
namespace Cryptography

/-- Alice and Bob draw independent secrets, which include all their coins. They send messages in turn, starting with
Alice, and then each outputs a key. Every step is a function of the party's secret and the messages so far. -/
structure Protocol (A B M K : Type) where
  secretA : Law A
  secretB : Law B
  messages : ℕ
  sayA : A → List M → M
  sayB : B → List M → M
  keyA : A → List M → K
  keyB : B → List M → K

namespace Protocol
variable {A B M K : Type} (P : Protocol A B M K)

/-- The message that follows the messages `t`. -/
def next (a : A) (b : B) (t : List M) : M := if t.length % 2 = 0 then P.sayA a t else P.sayB b t

/-- The first `i` messages. -/
def history (a : A) (b : B) : ℕ → List M
  | 0 => []
  | i + 1 => history a b i ++ [P.next a b (history a b i)]

/-- All the messages. -/
def transcript (a : A) (b : B) : List M := P.history a b P.messages

/-- The transcript as a table of fixed length, which a circuit can read. -/
def view (a : A) (b : B) : Fin P.messages → M := fun i => P.next a b (P.history a b i)

/-- The probability that the two keys differ. -/
def error : ℝ := P.secretA.ex fun a => P.secretB.pr fun b => P.keyA a (P.transcript a b) ≠ P.keyB b (P.transcript a b)

/-- All the messages, together with Alice's key. -/
def session : Law ((Fin P.messages → M) × K) :=
  P.secretA.bind fun a => P.secretB.map fun b => (P.view a b, P.keyA a (P.transcript a b))

end Protocol
end Cryptography
