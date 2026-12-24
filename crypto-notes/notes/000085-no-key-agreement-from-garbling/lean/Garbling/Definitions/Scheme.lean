import Garbling.Definitions.BlackBox

/-!
# A one-way function with a garbling scheme (Definition 7.1)

The scheme is projective and selectively private, in the terms of Bellare, Hoang and Rogaway. The circuits that it
garbles may have gates for the function and for the algorithms of the scheme itself. The side information `ι` of a
circuit is its `Shape`.
-/

noncomputable section
namespace Garbling
open Cryptography

/-- The five algorithms. -/
inductive Call
  /-- The one-way function. -/
  | f (v : List Bool)
  /-- The label of the bit `b` on input `i`, for the seed `r`. -/
  | lab (r : List Bool) (i : ℕ) (b : Bool)
  /-- The garbling of the circuit `C`, for the seed `r`. -/
  | gb (ι : Shape) (r : Word ι.κ) (C : Word ι.size)
  /-- The evaluation of a garbled circuit followed by the labels of an input. -/
  | ev (ι : Shape) (pair : List Bool)
  /-- The simulator, which is given only the output. -/
  | sim (ι : Shape) (y : Word ι.outputs) (coins : List Bool)

/-- The side information is written in unary. -/
def Shape.unary (ι : Shape) : ℕ := ι.κ + ι.size + ι.inputs + ι.outputs

/-- The public lengths of a label, of a garbled circuit and of the simulator's coins. -/
structure Lengths where
  label : ℕ → ℕ
  garbled : Shape → ℕ
  coins : Shape → ℕ
  polynomial : ∃ c : ℕ, (∀ κ, label κ ≤ (κ + 2) ^ c) ∧ ∀ ι, garbled ι + coins ι ≤ ι.unary ^ c

/-- The length of a garbled circuit with the labels of an input. -/
def Lengths.pair (ℓ : Lengths) (ι : Shape) : ℕ := ℓ.garbled ι + ι.inputs * ℓ.label ι.κ

/-- The number of input and output wires of a gate that makes this call. An argument of the wrong length costs no
more. -/
def Call.wires (ℓ : Lengths) : Call → ℕ
  | f v => 2 * v.length
  | lab r i _ => r.length + (i.log2 + 1) + 1 + ℓ.label r.length
  | gb ι _ _ => ι.κ + ι.size + ℓ.garbled ι
  | ev ι _ => ℓ.pair ι + ι.outputs
  | sim ι _ _ => ι.outputs + ℓ.coins ι + ℓ.pair ι

/-- A way of reading strings as circuits with gates for the five algorithms. The theorems hold for every such way, so
all that is asked is that the gates have no more wires than the description has bits. Between its calls a circuit may
compute anything. -/
structure Language (ℓ : Lengths) where
  circuit (ι : Shape) (C : Word ι.size) (x : Word ι.inputs) : QueryAlg Call (List Bool) (Word ι.outputs)
  wires_le : ∀ ι C x, (circuit ι C x).CostsAtMost (Call.wires ℓ) ι.size

variable {ℓ : Lengths}

/-- No circuit has a gate that evaluates. -/
def Language.EvaluationFree (L : Language ℓ) : Prop := ∀ ι C x P ι' pair, .ev ι' pair ∉ (L.circuit ι C x).asked P

/-- The garbling of `C` followed by the labels of `x`, in the implementation `P`. -/
def enc (P : Call → List Bool) (ι : Shape) (r : Word ι.κ) (C : Word ι.size) (x : Word ι.inputs) : List Bool :=
  P (.gb ι r C) ++ (List.ofFn fun i : Fin ι.inputs => P (.lab (List.ofFn r) i (x i))).flatten

/-- `P` has the public lengths, and evaluating a garbled circuit always gives the output of the circuit. -/
structure Language.Implementation (L : Language ℓ) (P : Call → List Bool) : Prop where
  f_length : ∀ v, (P (.f v)).length = v.length
  lab_length : ∀ r i b, (P (.lab r i b)).length = ℓ.label r.length
  gb_length : ∀ ι r C, (P (.gb ι r C)).length = ℓ.garbled ι
  ev_length : ∀ ι pair, (P (.ev ι pair)).length = ι.outputs
  sim_length : ∀ ι y coins, (P (.sim ι y coins)).length = ℓ.pair ι
  correct : ∀ ι r C x, P (.ev ι (enc P ι r C x)) = List.ofFn ((L.circuit ι C x).run P)

/-! ## Security -/

/-- The security games. The third is only for schemes that promise to be blind. -/
inductive Game (blind : Bool)
  | oneWayness (κ : ℕ)
  | privacy (ι : Shape) (C : Word ι.size) (x : Word ι.inputs)
  | blindness (ι : Shape) (promised : blind)

/-- A uniform string of `n` bits. -/
def randomString (n : ℕ) : Law (List Bool) := law fun w : Word n => List.ofFn w

/-- The output of the simulator. -/
def simulated (ℓ : Lengths) (P : Call → List Bool) (ι : Shape) (y : Word ι.outputs) : Law (List Bool) :=
  (randomString (ℓ.coins ι)).map fun coins => P (.sim ι y coins)

/-- The advantage of the adversary `D` in telling `μ` from `ν`. -/
def distinguishing (D : List Bool → Law (List Bool)) (μ ν : Law (List Bool)) : ℝ :=
  |(μ.bind D).mass [true] - (ν.bind D).mass [true]|

/-- A one-way function with a garbling scheme for the circuits of `L`, which is blind if `blind` is true. -/
def withGarbling (L : Language ℓ) (blind : Bool) : Primitive where
  Call := Call
  cost := Call.wires ℓ
  Correct := L.Implementation
  Game := Game blind
  parameter
    | .oneWayness κ => κ
    | .privacy ι _ _ | .blindness ι _ => ι.κ
  size
    | .oneWayness κ => κ
    | .privacy ι _ _ | .blindness ι _ => ι.unary
  advantage P D
    | .oneWayness κ => (randomString κ).ex fun v => (D (P (.f v))).pr fun v' => P (.f v') = P (.f v)
    | .privacy ι C x => distinguishing D (law fun r => enc P ι r C x) (simulated ℓ P ι ((L.circuit ι C x).run P))
    | .blindness ι _ => distinguishing D ((unif _).bind (simulated ℓ P ι)) (randomString (ℓ.pair ι))

end Garbling
