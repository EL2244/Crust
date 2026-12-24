import SumOfPermutations.Constructions.Graphs
import SumOfPermutations.Simulator

/-!
# From matchings to sums of permutations (Section 13)

In each construction, a query to a permutation is answered by one query to a matching.
-/

noncomputable section
namespace SumOfPermutations

/-- How to answer the primitive queries `Q` of a construction with the help of one matching for each key in `K`. -/
structure Translation (Γ : Graph) (K X Q R : Type) where
  input : K × Γ.X → X
  ask : Q → K × Ask Γ
  read : Q → Entry Γ → R

/-- The simulator translates its query, and passes it to the simulator for matchings. -/
def Translation.simulator {Γ : Graph} {K X Q R : Type} (T : Translation Γ K X Q R) : Procedure X Γ.Y Q R (Sim.Memory Γ K) where
  start := (SumOfPermutations.simulator Γ K).start
  answer m q := do
    let r ← (Sim.answer m (T.ask q).1 (T.ask q).2).rename T.input
    pure (T.read q r.1, r.2)

namespace Translation
variable (G K : Type) [AddGroup G] [Fintype G] (m : ℕ)

variable {G} in
/-- The end of an edge on the side `i` of the bipartite graph. -/
def side (e : Entry (bipartite G)) (i : Fin 2) : G :=
  if e.vertex.1 = i then e.vertex.2 else ((bipartite G).mate e.vertex e.color).2

variable {m} in
/-- The first or the second end of an oriented edge of the complete graph. -/
def tip (e : Entry (complete m)) (b : ZMod 2) : ZMod 2 × Bits m :=
  if b = 0 then e.vertex else (complete m).mate e.vertex e.color

/-- The matching for the key `k` joins `E_{0,k}(x)` to `E_{1,k}(x)`. -/
def keyedSumOfTwo : Translation (bipartite G) K (K × G) ((Fin 2 × K) × Bool × G) G where
  input := id
  ask q := (q.1.2, if q.2.1 then .forward q.2.2 else .inverse (q.1.1, q.2.2))
  read q e := if q.2.1 then side e q.1.1 else e.input

/-- The matching joins `P₀(x)` to `P₁(x)`. -/
def sumOfTwo : Translation (bipartite G) Unit G (Fin 2 × Bool × G) G where
  input := Prod.snd
  ask q := ((), if q.2.1 then .forward q.2.2 else .inverse (q.1, q.2.2))
  read q e := if q.2.1 then side e q.1 else e.input

/-- The matching joins `P₀(x)` to `P₁(P₀(x))`. -/
def edmd : Translation (bipartite G) Unit G (Fin 2 × Bool × G) G where
  input := Prod.snd
  ask q := ((), if q.2.1 then (if q.1 = 0 then .forward q.2.2 else .inverse ((0 : Fin 2), q.2.2)) else .inverse (q.1, q.2.2))
  read q e := if q.2.1 then side e q.1 else if q.1 = 0 then e.input else side e 0

/-- The matching for the key `k` joins `E_k(0‖x)` to `E_k(1‖x)`. -/
def keyedSumOfOne : Translation (complete m) K (K × Bits m) (K × Bool × ZMod 2 × Bits m) (ZMod 2 × Bits m) where
  input := id
  ask q := (q.1, if q.2.1 then .forward q.2.2.2 else .inverse q.2.2)
  read q e := if q.2.1 then tip e q.2.2.1 else (if tip e 0 = q.2.2 then 0 else 1, e.input)

/-- The matching joins `P(0‖x)` to `P(1‖x)`. -/
def sumOfOne : Translation (complete m) Unit (Bits m) (Bool × ZMod 2 × Bits m) (ZMod 2 × Bits m) where
  input := Prod.snd
  ask q := (keyedSumOfOne Unit m).ask ((), q)
  read q := (keyedSumOfOne Unit m).read ((), q)

end Translation

end SumOfPermutations
