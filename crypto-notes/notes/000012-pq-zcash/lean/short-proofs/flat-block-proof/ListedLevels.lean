import RowLevels.TowerDefs
import RowLevels.InnerLevelRows
import RowLevels.TopLevelRows
import FoldTower.InstanceCoinDefinitions
/-!
# The opening of the flat block proof at its listed parameters: definitions

The label of a challenge is its error before grinding.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FlatBlock
open PolyMultLevels FoldTowerTests BlockRowFolds
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

/-- The error that g bits of grinding bring down to 2^(-lam). -/
noncomputable def ground (lam g : ℕ) : ℝ≥0 := 2 ^ g / 2 ^ lam

/-- t points: 64-bit numbers reduced modulo ℓ, read as places in the list dom of evaluation points. -/
def points (dom : ℕ → B) (ℓ t : ℕ) (q : Fin t → Fin (2 ^ 64)) (i : Fin t) : B := dom (q i % ℓ)

/-- Seven uniform samples, or ten coded ones with distinct fixed points. -/
inductive Samples (c : Code B F) : (τ : ℕ) → (c.Pts τ 4 → c.Pts τ 4) → Prop
  | uniform : Samples c 7 id
  | coded (i₁ i₂ : Fin c.ν) (y : Fin 10 → F) : y.Injective → Samples c 10 (c.coded i₁ i₂ y)

/-- A stack of levels with the parameters of listed rows, for any bases, layouts and evaluation points. The labels
are ground lam g, with g the listed grinding of the round. A fold adds 2/|F| to its parameter, and the points of an
inner level add 1/|F|, so these are taken off here. -/
inductive Listed (B F : Type) [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] (lam : ℕ) :
    (X : Type) → Stage F X → List LRow → TRow → Prop
  | last {x : TRow} (hx : x ∈ lastLevels) (hl : x.lam = lam) (L : Last B F) (hc : L.c = 4) (hd : L.d = x.ρ.d)
      (hH : L.H = x.H) (hw : L.w = x.w) (hp : L.p = x.p) (hZ : 2 ^ 128 - 2 ^ 64 ≤ #L.Z)
      (dom : ℕ → B) (inj : Set.InjOn dom (Set.Iio x.ρ.n)) :
      Listed B F lam _ (L.stage ((range x.ρ.n).image dom) x.ρ.A 13 (ground lam 10) (ground lam x.gz)
        (ground lam 10) (ground lam x.gq) (points dom x.ρ.n x.t)) [] x
  | inner {x : LRow} (hx : x ∈ levels) (hl : x.lam = lam) (l : Lvl B F) (hμ : l.μ = 2 ^ x.ν) (hH : l.H = x.H)
      (hν : l.c.ν = x.lc) (he : l.e = 9) (hτ : l.τ' = x.τ') (hZ : 2 ^ 128 - 2 ^ 64 ≤ #l.Z)
      (dom : ℕ → B) (inj : Set.InjOn dom (Set.Iio x.ℓ)) (hD : l.c.Dom = (range x.ℓ).image dom)
      {τ : ℕ} (z : l.c.Pts τ 4 → l.c.Pts τ 4) (hz : Samples l.c τ z)
      {J X : Type} [Fintype J] [Fintype X] (e : Basis J B F) (es : J → F)
      (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0)
      (bas : J → X → B[X]) (hb : ∀ j y, (bas j y).degree < l.N₁)
      {up : Stage F X} {xs : List LRow} {y : TRow} (hup : Listed B F lam X up xs y) :
      Listed B F lam _ (l.stage (r := 3) x.a 2 z (ground lam x.gf) (ground lam x.gf - 2 / Fintype.card F) 0
        (ground lam x.gz) (ground lam x.gq - 1 / Fintype.card F) (points dom x.ℓ x.t) es bas up) (x :: xs) y

/-- Every challenge is drawn from a nonempty set and has label at most e. -/
def Labels {O : Type} (e : ℝ≥0) : Proto O → Prop
  | .done _ => True
  | .send _ next => ∀ m, Labels e (next m)
  | @Proto.coin _ ε Ch _ next => ε ≤ e ∧ Nonempty Ch ∧ ∀ c, Labels e (next c)

section Front
variable {E J X : Type} [Field E] [Algebra E F] [Fintype E] [Fintype J] [Fintype X]

/-- The sum of the cells of the table φ with the weights Ψ. The basis e packs the cells, elements of E, into words. -/
noncomputable def onCells (e : Basis J E F) (Ψ : J → X → F) (φ : X → F) : F :=
  ∑ j, ∑ x, Ψ j x * algebraMap E F (e.repr (φ x) j)

/-- A front, then the switch. The front is any rounds that end in the outcome of their checks, weights and a value. -/
noncomputable def switched (E : Type) [Field E] [Algebra E F] [Fintype E] (m : ℕ) (es : J → F)
    (front : Proto (Prop × (J → X → F) × F)) : Proto (Prop × Dual F (X → F) × F) :=
  front.bind fun c => (switch m (Fintype.card E) (firstW (Fintype.card E) (finrank E F) es c.2.1) c.2.2).bind fun d =>
    .done (c.1, d)

/-- A front for the relation a b = c between two sums of cells: the prover sends a and b, and a coin merges them. -/
noncomputable def productFront (Ψ₁ Ψ₂ : J → X → F) (c : F) : Proto (Prop × (J → X → F) × F) :=
  .send (F × F) fun a => .coin (1 / Fintype.card F) F fun γ => .done (a.1 * a.2 = c, Ψ₁ + γ • Ψ₂, a.1 + γ * a.2)
end Front

/-- The numbers of inner levels of the 45 entries, in the order of the lists. -/
def heights : List ℕ := [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]

/-- The entries: inner levels from level 0 up, and the last level. -/
def entries : List (List LRow × TRow) := (heights.splitLengths levels).zip lastLevels
end FlatBlock
