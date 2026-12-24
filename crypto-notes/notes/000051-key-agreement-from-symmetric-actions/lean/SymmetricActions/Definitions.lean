import Shared.Quantum.Definitions.Efficient
import Shared.Cryptography.Definitions.Protocols

/-!
# Actions, hard objects and key agreement

The paper lets groups act on the right. Here they act on the left, so the object "xg" of the paper is `g • x`.
-/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Cryptography Shared.Quantum

/-! ## Actions -/

/-- For each `n`, a set of bit strings of one length, the *objects*, on which the symmetric group acts. -/
structure Action where
  length : ℕ → ℕ
  IsObject : ∀ n, Str (length n) → Prop
  relabel : ∀ n, MulAction (Perm (Fin n)) {x // IsObject n x}

/-- The objects with `n` points. -/
def Action.Object (A : Action) (n : ℕ) : Type := {x // A.IsObject n x}

variable {A : Action} {n : ℕ}

instance : MulAction (Perm (Fin n)) (A.Object n) := A.relabel n

/-- Machines and circuits read an object as the string that it is. -/
instance : Coded (A.Object n) := inferInstanceAs (Coded {x // A.IsObject n x})
instance : Bits (A.Object n) := ⟨Fin (A.length n), fun i x => x.1 i⟩

/-- A circuit writes a permutation as the list of its values, in binary. -/
scoped instance : Bits (Perm (Fin n)) := ⟨Idx (Fin n → Fin n), fun i g => bit i ⇑g⟩

/-- Objects have polynomial length, and one Turing machine relabels them in polynomial time. -/
structure Action.IsEfficient (A : Action) : Prop where
  short : ∃ c, ∀ n, A.length n ≤ n ^ c + c
  relabel : Efficient fun n (p : Perm (Fin n) × A.Object n) => p.1 • p.2

/-! ## Quantum circuits and hardness -/

/-- A kind of quantum circuits: a fixed finite set of gates that includes NOT, CNOT, Toffoli and Hadamard, and the choice
whether a circuit may start from a quantum advice state. -/
structure QuantumModel where
  gates : Set QGate
  isGateSet : IsGateSet gates
  advice : Advice

/-- A quantum circuit of size at most `S` has the output distribution `f x` on each input `x`. -/
def QuantumModel.Computes (Q : QuantumModel) {X Y : Type} [Bits X] [Bits Y] (f : X → Law Y) (S : ℝ) : Prop :=
  ∃ s : ℕ, (s : ℝ) ≤ S ∧ HasQCirc Q.gates Q.advice f s

/-- A solver is given two objects and looks for a permutation that takes the first to the second. -/
abbrev Solver (A : Action) (n : ℕ) : Type := A.Object n × A.Object n → Law (Perm (Fin n))

/-- The probability that it finds one. -/
def success (solver : Solver A n) (x x' : A.Object n) : ℝ := (solver (x, x')).pr fun h => h • x = x'

/-- No circuit of size `S`, even one built for `x`, undoes every relabeling of `x` with probability at least 2/3. -/
def Hard (Q : QuantumModel) (x : A.Object n) (S : ℝ) : Prop :=
  ¬∃ solver : Solver A n, Q.Computes solver S ∧ ∀ g : Perm (Fin n), 2 / 3 ≤ success solver x (g • x)

/-- For `x` drawn from `μ` and a uniform relabeling, every circuit of size `S` fails with probability at least `p`. -/
def WeaklyOneWay (Q : QuantumModel) (μ : Law (A.Object n)) (S p : ℝ) : Prop :=
  ∀ solver : Solver A n, Q.Computes solver S →
    (μ.ex fun x => (unif (Perm (Fin n))).ex fun g => success solver x (g • x)) ≤ 1 - p

/-! ## Key agreement -/

/-- Two classical parties with a common input in `X` and private fair coins. They send messages in `M` in turn, and each
then outputs one bit. With `X = Unit` there is no common input. -/
structure Parties (X M : Type) where
  (coins messages : ℕ)
  (sayA sayB : X → Str coins → List M → M)
  (keyA keyB : X → Str coins → List M → F2)

namespace Parties
variable {X M : Type} (P : Parties X M)

/-- The protocol that they run on the common input `x`. Its `error` is the probability that their bits differ. -/
@[reducible] def on (x : X) : Protocol (Str P.coins) (Str P.coins) M F2 :=
  ⟨unif _, unif _, P.messages, P.sayA x, P.sayB x, P.keyA x, P.keyB x⟩

/-- An eavesdropper reads the common input and all the messages, and outputs a bit. -/
abbrev Eavesdropper : Type := X × (Fin P.messages → M) → Law F2

/-- The probability that she outputs Bob's bit, minus 1/2. -/
def advantage (x : X) (eve : P.Eavesdropper) : ℝ :=
  ((unif (Str P.coins)).ex fun a => (unif (Str P.coins)).ex fun b =>
    (eve (x, (P.on x).view a b)).mass (P.keyB x b ((P.on x).transcript a b))) - 1 / 2

/-- Every quantum eavesdropper of size `S` has advantage less than `ε`. -/
def Secure [Bits X] [Bits M] (Q : QuantumModel) (x : X) (S ε : ℝ) : Prop :=
  ∀ eve : P.Eavesdropper, Q.Computes eve S → P.advantage x eve < ε

/-- The parties are Turing machines, the same for all `n`, whose time is polynomial in `T n` and in what they read. The
numbers of coins and messages and the length of a message are computed in unary, so they are polynomial in `n` and `T n`. -/
structure RunIn {X : ℕ → Type} [∀ n, Coded (X n)] {m : ℕ → ℕ} (T : ℕ → ℕ) (P : ∀ n, Parties (X n) (Str (m n))) : Prop where
  format : PolyTimeIn T fun n => ((P n).coins, (P n).messages, m n)
  moves : PolyTimeIn (fun p => T p.1) fun (⟨n, x, r, t⟩ : Σ n, X n × Str (P n).coins × List (Str (m n))) =>
    (List.ofFn ((P n).sayA x r t), List.ofFn ((P n).sayB x r t), (P n).keyA x r t, (P n).keyB x r t)

/-- The parties run in uniform polynomial time. -/
abbrev RunInPolyTime {X : ℕ → Type} [∀ n, Coded (X n)] {m : ℕ → ℕ} (P : ∀ n, Parties (X n) (Str (m n))) : Prop :=
  RunIn (fun _ => 1) P

end Parties

/-! ## Parties who only relabel, send and compare objects -/

/-- An instruction to relabel the common input (`none`) or one of the `k` objects of the latest message. -/
abbrev Recipe (n k : ℕ) : Type := Perm (Fin n) × Option (Fin k)

/-- Parties who never see an object, and so do not depend on the action. A message consists of bits and objects. From
their own coins and the bits sent so far, they choose some recipes and learn which of these give the common input. Then
they choose the bits and recipes of their next message, or their key. -/
structure BlackBoxParties (n : ℕ) where
  (coins messages bits objects : ℕ)
  ask : Str coins → List (Str bits) → List (Recipe n objects)
  say : Str coins → List (Str bits) → List Bool → Str bits × (Fin objects → Recipe n objects)
  (keyA keyB : Str coins → List (Str bits) → List Bool → F2)

namespace BlackBoxParties

open Classical in
/-- What these parties do when the objects are the elements of `X`. -/
def acting (P : BlackBoxParties n) (X : Type) [MulAction (Perm (Fin n)) X] :
    Parties X (Str P.bits × (Fin P.objects → X)) :=
  let make (x : X) (t : List (Str P.bits × (Fin P.objects → X))) (recipe : Recipe n P.objects) : X :=
    recipe.1 • match recipe.2, t.getLast? with
      | some i, some latest => latest.2 i
      | _, _ => x
  let answers x r t := (P.ask r (t.map Prod.fst)).map fun recipe => decide (make x t recipe = x)
  let say x r t := (P.say r (t.map Prod.fst) (answers x r t)).map id (make x t ∘ ·)
  { coins := P.coins, messages := P.messages, sayA := say, sayB := say
    keyA := fun x r t => P.keyA r (t.map Prod.fst) (answers x r t)
    keyB := fun x r t => P.keyB r (t.map Prod.fst) (answers x r t) }

/-- As `Parties.RunIn`. -/
structure RunIn (T : ℕ → ℕ) (P : ∀ n, BlackBoxParties n) : Prop where
  format : PolyTimeIn T fun n => ((P n).coins, (P n).messages, (P n).bits, (P n).objects)
  moves : PolyTimeIn (fun p => T p.1) fun p : Σ n, Str (P n).coins × List (Str (P n).bits) × List Bool =>
    let P := P p.1; let r := p.2.1; let t := p.2.2.1; let answers := p.2.2.2
    (P.ask r t, P.say r t answers, P.keyA r t answers, P.keyB r t answers)

end BlackBoxParties
end SymmetricActions
