import Shared.Probability.Definitions
import Shared.Quantum.Definitions.Degree
import Shared.Quantum.Definitions.Queries

/-!
# Product spaces, degrees, certificates, decision trees and quantum queries

These are the conventions of Section 4.1 of the paper, with the few that Section 9 adds. Probability distributions
(`Law`), degrees (`DegreeIn`) and quantum algorithms (`QueryAlgorithm`) are those of the shared library.
-/

noncomputable section
namespace AaronsonAmbainis
open Function Shared.Quantum

/-! ## Product spaces -/

/-- A product of finitely many finite sets, each with a probability distribution. -/
structure ProductSpace : Type 1 where
  /-- The coordinates. -/
  Coord : Type
  /-- The values that a coordinate can take. -/
  Value : Coord → Type
  [fintypeCoord : Fintype Coord]
  [decidableEqCoord : DecidableEq Coord]
  [fintypeValue : ∀ i, Fintype (Value i)]
  [decidableEqValue : ∀ i, DecidableEq (Value i)]
  /-- The distribution of a coordinate. It need not have full support. -/
  marginal : ∀ i, Law (Value i)

namespace ProductSpace

attribute [instance] fintypeCoord decidableEqCoord fintypeValue decidableEqValue

/-- A point `x : Ω` has a value `x i` in each coordinate `i`. -/
instance : CoeSort ProductSpace Type := ⟨fun Ω => ∀ i, Ω.Value i⟩

/-- The distribution of a random point, whose coordinates are independent. -/
def law (Ω : ProductSpace) : Law Ω := Law.pi Ω.marginal

/-- Uniformly random strings `ι → α`. -/
abbrev uniform (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α] : ProductSpace where
  Coord := ι
  Value _ := α
  marginal _ := unif α

end ProductSpace

variable {Ω : ProductSpace} {V β : Type}

/-! ## Functions on a product space -/

/-- A function has degree at most `d` if it is a sum of functions that depend on at most `d` coordinates each. -/
abbrev DegreeAtMost [AddCommMonoid V] (d : ℕ) (f : Ω → V) : Prop := DegreeIn (fun x : Ω => x) d f

/-- `m` is a median of `f`. -/
structure IsMedian (f : Ω → ℝ) (m : ℝ) : Prop where
  below : 1 / 2 ≤ Ω.law.pr fun x => f x ≤ m
  above : 1 / 2 ≤ Ω.law.pr fun x => m ≤ f x

/-- `E |f(x) - f(x⁽ⁱ⁾)|`: how far `f` moves on average when coordinate `i` is drawn again. -/
def meanChange (f : Ω → ℝ) (i : Ω.Coord) : ℝ :=
  Ω.law.ex fun x => (Ω.marginal i).ex fun v => |f x - f (update x i v)|

/-- `E (f(x) - f(x⁽ⁱ⁾))²`: the mean square of that change. -/
def meanSquareChange (f : Ω → ℝ) (i : Ω.Coord) : ℝ :=
  Ω.law.ex fun x => (Ω.marginal i).ex fun v => (f x - f (update x i v)) ^ 2

/-- `Iᵢ[f] = E |f - Eᵢ f|²`, where `Eᵢ` averages over coordinate `i`. This is the influence as it is normalized in the
polynomial compatibility conjecture. -/
def influence (f : Ω → ℂ) (i : Ω.Coord) : ℝ :=
  Ω.law.ex fun x => ‖f x - ∑ v, ((Ω.marginal i).mass v : ℂ) * f (update x i v)‖ ^ 2

/-! ## Fractional certificates -/

/-- Every input `x` puts a nonnegative weight `W x i` on each coordinate `i`, and these add up to at most `L`. -/
structure AreWeights (W : Ω → Ω.Coord → ℝ) (L : ℝ) : Prop where
  nonneg : ∀ x i, 0 ≤ W x i
  sum_le : ∀ x, ∑ i, W x i ≤ L

/-- The total weight of the coordinates in which `x` and `z` differ. -/
def changedWeight (w : Ω.Coord → ℝ) (x z : Ω) : ℝ := ∑ i, if x i = z i then 0 else w i

/-- The weight of coordinate `i`, on average over the inputs. -/
def expectedWeight (W : Ω → Ω.Coord → ℝ) (i : Ω.Coord) : ℝ := Ω.law.ex fun x => W x i

/-- **Definition 4.1.** `W` is a fractional certificate of size `L` for `f`: changing any set of coordinates of `x` moves
`f` by at most their total weight at `x`. -/
structure IsCertificate (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L : ℝ) : Prop extends AreWeights W L where
  change_le : ∀ x z, |f z - f x| ≤ changedWeight (W x) x z

/-! ## Decision trees -/

/-- A deterministic classical algorithm that queries a point of `Ω` and has an output in `β`. Each node reads a set of
coordinates, in one round of parallel queries. (Reading them one after another would take as many queries.) -/
inductive QueryTree (Ω : ProductSpace) (β : Type) : Type
  | output (b : β)
  | read (S : Finset Ω.Coord) (next : (∀ i : S, Ω.Value i) → QueryTree Ω β)

namespace QueryTree

/-- The output on the input `x`. -/
def eval : QueryTree Ω β → Ω → β
  | output b, _ => b
  | read S next, x => (next (S.restrict x)).eval x

/-- The number of queries on the input `x`. -/
def queries : QueryTree Ω β → Ω → ℕ
  | output _, _ => 0
  | read S next, x => S.card + (next (S.restrict x)).queries x

/-- The number of rounds on the input `x`. -/
def rounds : QueryTree Ω β → Ω → ℕ
  | output _, _ => 0
  | read S next, x => 1 + (next (S.restrict x)).rounds x

/-- The coordinates that are read on the input `x`. -/
def queried : QueryTree Ω β → Ω → Finset Ω.Coord
  | output _, _ => ∅
  | read S next, x => S ∪ (next (S.restrict x)).queried x

/-- The leaf that `x` reaches, as the set of the inputs that give the same answers. -/
def leaf (t : QueryTree Ω β) (x : Ω) : Set Ω := {z | ∀ i ∈ t.queried x, z i = x i}

/-- The tree makes at most `D` queries on every input. -/
def DepthAtMost (t : QueryTree Ω β) (D : ℝ) : Prop := ∀ x, t.queries x ≤ D

end QueryTree

/-! ## Quantum queries -/

/-- A way to query the points of `Ω` in superposition. Controlled on a coordinate `i`, a query to `x` applies to an
answer register a unitary that depends only on `i` and `x i`. The standard oracle and the phase oracle are examples. -/
structure QuantumAccess (Ω : ProductSpace) : Type 1 where
  Answer : Type
  [fintype : Fintype Answer]
  [decidableEq : DecidableEq Answer]
  gate : ∀ i, Ω.Value i → Op Answer
  gate_isUnitary : ∀ i v, IsUnitary (gate i v)

attribute [instance] QuantumAccess.fintype QuantumAccess.decidableEq

/-- The query register holds a coordinate and an answer. -/
abbrev QuantumAccess.Query (O : QuantumAccess Ω) : Type := Ω.Coord × O.Answer

/-- The unitary that makes one query to `x`. -/
def QuantumAccess.oracle (O : QuantumAccess Ω) (x : Ω) : Op O.Query := controlled fun i => O.gate i (x i)

end AaronsonAmbainis
