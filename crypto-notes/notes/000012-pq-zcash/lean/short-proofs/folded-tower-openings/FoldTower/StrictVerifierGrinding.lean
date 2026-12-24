import FoldTower.TowerOracleProof
import FoldTower.InstanceTowerDefinitions
/-! Definitions: stricter verifiers; grinding by label. -/
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels

/-- The first protocol parses its messages into those of the second (or has more messages), has larger
labels, and accepts less. Erased columns that are read as zero and rejected at the points are a case. -/
inductive Refines {St Wit : Type} : Proto (Outcome St Wit) → Proto (Outcome St Wit) → Prop
  | done {o o'} : o.st = o'.st → o.extracted = o'.extracted → (o.accept → o'.accept) →
      Refines (.done o) (.done o')
  | parse {M M' : Type} {n n'} (φ : M → M') : (∀ m, Refines (n m) (n' (φ m))) →
      Refines (.send M n) (.send M' n')
  | more {M : Type} {n π} : (∀ m, Refines (n m) π) → Refines (.send M n) π
  | coin {Ch : Type} [Fintype Ch] {ε ε' : ℝ≥0} {n n'} : ε' ≤ ε → (∀ c, Refines (n c) (n' c)) →
      Refines (.coin ε Ch n) (.coin ε' Ch n')

variable {B F Pos Col O : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

/-- In a round with the label `e` an answer decodes to each coin with probability at most
`2^-(g e) / |coins|`: `g e` bits are ground. -/
def Grinds {Str Ans : Type} [Fintype Ans] (g : ℝ≥0 → ℕ) : (π : Iop Pos Col O) → π.Format Str Ans → Prop
  | .done _, _ => True
  | .send _ next, f => ∀ m, Grinds g (next m) (f.2 m)
  | @Iop.coin _ _ _ e Ch _ next, f =>
    (∀ c, Pr (fun a => f.1 a = some c) ≤ 1 / 2 ^ g e / Fintype.card Ch) ∧ ∀ c, Grinds g (next c) (f.2 c)
  | .commit next, f => Grinds g next f
  | .read _ _ next, f => ∀ c, Grinds g (next c) (f c)

/-- The verifier that stops (`none`, a rejection) when it reads an erased column. -/
noncomputable def strict (erased : Col → Prop) : Iop Pos Col O → Iop Pos Col (Option O)
  | .done o => .done (some o)
  | .send M next => .send M fun m => strict erased (next m)
  | @Iop.coin _ _ _ e Ch _ next => .coin e Ch fun c => strict erased (next c)
  | .commit next => .commit (strict erased next)
  | .read j x next => .read j x fun c => if erased c then .done none else strict erased (next c)

/-- Folds of `Π` have the label `e`; the labels of its other rounds meet `P`. -/
def Inner.Labels {V : Type} [AddCommGroup V] [Module F V] {τ : ℕ} (e : ℝ≥0) (P : ℝ≥0 → Prop) :
    {h : ℕ} → Inner F V τ h → Prop
  | _, done .. => True
  | _, send _ next => ∀ m, Labels e P (next m)
  | _, @coin _ _ _ _ _ _ _ e' _ _ next => P e' ∧ ∀ c, Labels e P (next c)
  | _, fold e' _ next => e' = e ∧ ∀ y, Labels e P (next y)

/-- At least the bits of row `x` are ground at samples, folds, points and last rounds. -/
def Row.Ground (x : Row) (g : ℝ≥0 → ℕ) : Prop :=
  (x.way.η x.q x.n x.k x.a x.R = 0 ∨ x.gf ≤ g (x.way.η x.q x.n x.k x.a x.R)) ∧
  x.gf ≤ g (x.way.L x.n x.k x.a * (x.roots / x.q) + x.way.ε x.q x.n x.k x.a x.j x.R) ∧
  x.gp ≤ g (ptsErr x.q x.n x.A x.t x.Lp x.m) ∧ x.gl ≤ g (2 / x.q)
end FoldTowerTests
