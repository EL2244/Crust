import Garbling.Definitions.Scheme
import Shared.Cryptography.Definitions.Levels

/-!
# More familiar notions

Theorem 7.3 is about a weak notion of construction and a strong primitive. Here are the usual notions of construction,
and two weaker primitives. The main statements do not depend on this file.
-/

noncomputable section
namespace Garbling
open Cryptography Filter

/-! ## Keys that look random -/

/-- The advantage of `D`, who sees the transcript, in telling Bob's key from a random string of `m` bits. -/
def keyAdvantage {T : Type} (run : Law (T × List Bool × List Bool)) (m : ℕ) (D : T × List Bool → List Bool) : ℝ :=
  (run.pr fun (tr, _, kB) => D (tr, kB) = [true]) -
    run.ex fun (tr, _) => (randomString m).pr fun k => D (tr, k) = [true]

/-- A fully black-box construction of key agreement in which the key is indistinguishable from a random string. -/
structure UsualConstruction (X : Primitive) where
  degree : ℕ
  protocol : ℕ → StringProtocol X.Call
  protocol_cost : ∀ κ, ProtocolCost (protocol κ) X.cost ((κ + 2) ^ degree)
  messages_le : ∀ κ, (protocol κ).messages ≤ (κ + 2) ^ degree
  keyLength : ℕ → ℕ
  /-- The keys agree almost always, or at least noticeably more often than by chance. -/
  agree : ∀ P, X.Correct P → ∀ᶠ κ in atTop,
    1 / (2 : ℝ) ^ keyLength κ + 1 / (κ + 2 : ℝ) ^ degree ≤ (execution (protocol κ) P).pr fun (_, kA, kB) => kA = kB
  /-- The reduction calls the distinguisher on a security parameter, a transcript and a candidate for the key. -/
  reduction : X.Game → List Bool → List Bool →
    Law (QueryAlg (X.Call ⊕ ℕ × List (List Bool) × List Bool) (List Bool) (List Bool))
  reduction_cost : ∀ game advice challenge, ∀ alg ∈ (reduction game advice challenge).support,
    alg.CostsAtMost (Sum.elim X.cost Prod.fst) ((X.size game + advice.length + 2) ^ degree)
  secure : ∀ P, X.Correct P → ∀ D : ℕ × List (List Bool) × List Bool → List Bool,
    ¬Negligible (fun κ => keyAdvantage (execution (protocol κ) P) (keyLength κ) fun seen => D (κ, seen)) →
      X.BrokenBy P fun game advice challenge => (reduction game advice challenge).map (·.run (Sum.elim P D))

/-! ## Keys that cannot be predicted -/

/-- A fully black-box construction of key agreement in which the key is found only with negligible probability. This is
the notion of security in Definition A.1 of Garg, Hajiabadi, Mahmoody and Mohammed. -/
structure UnpredictableConstruction (X : Primitive) where
  degree : ℕ
  protocol : ℕ → StringProtocol X.Call
  protocol_cost : ∀ κ, ProtocolCost (protocol κ) X.cost ((κ + 2) ^ degree)
  messages_le : ∀ κ, (protocol κ).messages ≤ (κ + 2) ^ degree
  /-- The keys agree almost always, or at least noticeably often. -/
  agree : ∀ P, X.Correct P → ∀ᶠ κ : ℕ in atTop,
    1 / (κ + 2 : ℝ) ^ degree ≤ (execution (protocol κ) P).pr fun (_, kA, kB) => kA = kB
  reduction : X.Game → List Bool → List Bool → Law (QueryAlg (X.Call ⊕ ℕ × List (List Bool)) (List Bool) (List Bool))
  reduction_cost : ∀ game advice challenge, ∀ alg ∈ (reduction game advice challenge).support,
    alg.CostsAtMost (Sum.elim X.cost Prod.fst) ((X.size game + advice.length + 2) ^ degree)
  secure : ∀ P, X.Correct P → ∀ eve : ℕ → List (List Bool) → List Bool,
    ¬Negligible (fun κ => (execution (protocol κ) P).pr fun (tr, _, kB) => eve κ tr = kB) →
      X.BrokenBy P fun game advice challenge =>
        (reduction game advice challenge).map (·.run (Sum.elim P (Function.uncurry eve)))

/-! ## The function alone, and the garbling of Garg, Hajiabadi, Mahmoody and Mohammed -/

/-- A one-way function that preserves lengths. -/
def oneWayFunction : Primitive where
  Call := List Bool
  cost v := 2 * v.length
  Correct f := ∀ v, (f v).length = v.length
  Game := ℕ
  parameter κ := κ
  size κ := κ
  advantage f D κ := (randomString κ).ex fun v => (D (f v)).pr fun v' => f v' = f v

/-- The algorithms of Garg et al. -/
inductive PlainCall
  | f (v : List Bool)
  /-- The garbled circuit, followed by the labels of `0` and `1` for each input in turn. Allowing only `κ` coins leaves
  a construction fewer schemes to cope with. -/
  | garble (ι : Shape) (coins : Word ι.κ) (C : Word ι.size)
  | ev (ι : Shape) (pair : List Bool)
  | sim (ι : Shape) (y : Word ι.outputs) (coins : List Bool)

/-- A way of reading strings as circuits with gates for the one-way function. -/
structure PlainLanguage where
  circuit (ι : Shape) (C : Word ι.size) (x : Word ι.inputs) : QueryAlg (List Bool) (List Bool) (Word ι.outputs)
  wires_le : ∀ ι C x, (circuit ι C x).CostsAtMost (2 * ·.length) ι.size

/-- From the output of `garble`, keep the garbled circuit and the labels of `x`. -/
def Lengths.select (ℓ : Lengths) (ι : Shape) (out : List Bool) (x : Word ι.inputs) : List Bool :=
  out.take (ℓ.garbled ι) ++ (List.ofFn fun i : Fin ι.inputs =>
    ((out.drop (ℓ.garbled ι)).drop ((2 * i + (x i).toNat) * ℓ.label ι.κ)).take (ℓ.label ι.κ)).flatten

/-- `P` has the public lengths, and evaluates correctly. -/
structure PlainLanguage.Implementation (L : PlainLanguage) (ℓ : Lengths) (P : PlainCall → List Bool) : Prop where
  f_length : ∀ v, (P (.f v)).length = v.length
  garble_length : ∀ ι r C, (P (.garble ι r C)).length = ℓ.garbled ι + 2 * ι.inputs * ℓ.label ι.κ
  ev_length : ∀ ι pair, (P (.ev ι pair)).length = ι.outputs
  sim_length : ∀ ι y coins, (P (.sim ι y coins)).length = ℓ.pair ι
  correct : ∀ ι r C x,
    P (.ev ι (ℓ.select ι (P (.garble ι r C)) x)) = List.ofFn ((L.circuit ι C x).run fun v => P (.f v))

/-- The primitive of Garg et al.: a one-way function, and garbling for circuits with gates for that function. -/
def plainGarbling (ℓ : Lengths) (L : PlainLanguage) : Primitive where
  Call := PlainCall
  cost
    | .f v => 2 * v.length
    | .garble ι _ _ => ι.κ + ι.size + ℓ.garbled ι + 2 * ι.inputs * ℓ.label ι.κ
    | .ev ι _ => ℓ.pair ι + ι.outputs
    | .sim ι _ _ => ι.outputs + ℓ.coins ι + ℓ.pair ι
  Correct := L.Implementation ℓ
  Game := Game (blind := false)
  parameter
    | .oneWayness κ => κ
    | .privacy ι _ _ => ι.κ
  size
    | .oneWayness κ => κ
    | .privacy ι _ _ => ι.unary
  advantage P D
    | .oneWayness κ => oneWayFunction.advantage (fun v => P (.f v)) D κ
    | .privacy ι C x => distinguishing D (law fun r => ℓ.select ι (P (.garble ι r C)) x)
        ((randomString (ℓ.coins ι)).map fun coins => P (.sim ι ((L.circuit ι C x).run fun v => P (.f v)) coins))

end Garbling
