import RowLevels.InnerLevelDefs
/-! Definitions for the step from one level of the block proof to the next. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]
namespace Lvl
variable (l : Lvl B F) {τ : ℕ}

/-- The value after a sum round with message m. -/
def nextVal (m : F × F) (cl y : F) : F := m.1 + (if l.c.lag then cl - 2 * m.1 - m.2 else cl) * y + m.2 * y ^ 2

/-- As folds, the folds being the sum rounds for the claim w φ = cl on the table. -/
noncomputable def run (εf εχ ε₈ : ℝ≥0) : {h : ℕ} → l.c.Pts τ (h + 1) → (v s : Fin τ → F) →
    Dual F (Tab (h + 1) l.c.Row) → F → Proto ((Fin (h + 1) → F) × l.End)
  | 0, z, v, s, w, cl => .send (F × F) fun m =>
      .coin (εf + εχ + 2 / Fintype.card F) (F × (Fin l.τ' → l.Z)) fun a =>
      (l.tail ε₈ (fun t => (z t).2) (l.c.move z v s a.1)
        ((foldW l.c.lag a.1 w).comp (LinearMap.pi fun _ => LinearMap.id), l.nextVal m cl a.1) a.2).bind
      fun o => .done (![a.1], o)
  | _ + 1, z, v, s, w, cl => .send (F × F) fun m => .coin (εf + 2 / Fintype.card F) F fun y =>
      .send (Fin τ → F) fun s' =>
      (run εf εχ ε₈ (l.c.rest z) (l.c.move z v s y) s' (foldW l.c.lag y w) (l.nextVal m cl y)).bind
      fun o => .done (Fin.cons y o.1, o.2)

variable {l} {t : ℕ} (o : l.End) (x : Fin t → B) (γ : Fin l.τ' ⊕ Fin t → F)
/-- The final equations, the left sides merged; Φ has weight 1. -/
noncomputable def End.left (G : B[X]) : F :=
  ∑ u, eqw o.out.1 u * aeval o.ζ (l.σ.cmp G u) + (∑ j, γ (.inl j) * aeval (o.χ j) G +
    ∑ i, γ (.inr i) * algebraMap B F (G.eval (x i)))
/-- The final equations, the right sides merged; W gives the folded columns at the points. -/
noncomputable def End.right (W : B → F) : F :=
  o.h.eval o.ζ + (∑ j, γ (.inl j) * (∑ i ∈ range (finrank B F),
      conj B (finrank B F - i) ((l.Lam o.ζ o.Z).eval (conj B i (o.χ j)) * o.p j i)) +
    ∑ i, γ (.inr i) * algebraMap B F
      (Algebra.trace B F ((l.Lam o.ζ o.Z).eval (algebraMap B F (x i)) * W (x i))))
end Lvl

/-- The words of a table. -/
def words {c : Code B F} {h : ℕ} : Tab h c.Row →ₗ[F] ((Fin h → Bool) × Fin c.k → F) where
  toFun φ x := φ x.1 x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The G held by words: cell j of word x is the coefficient of bas j x (0 on unused cells). -/
noncomputable def readG {X J : Type} [Fintype X] [Fintype J] (e : Basis J B F) (bas : J → X → B[X])
    (φ : X → F) : B[X] := ∑ j, ∑ x, e.repr (φ x) j • bas j x

/-- The final equations and the switch, for [F:B] = 2^m: points and weights in one draw, then the switch. It ends in the points and one
claim on the words of the next level. -/
noncomputable def handOn {l : Lvl B F} {X J Q : Type} [Fintype X] [Fintype J] [Fintype Q] {t : ℕ} (o : l.End)
    (W : B → F) (εq : ℝ≥0) (pts : Q → Fin t → B) (m : ℕ) (es : J → F) (bas : J → X → B[X]) :
    Proto (Q × Dual F (X → F) × F) :=
  .coin (εq + 1 / Fintype.card F) (Q × (Fin l.τ' ⊕ Fin t → F)) fun a =>
  (switch m (Fintype.card B) (firstW (Fintype.card B) (finrank B F) es fun j x => o.left (pts a.1) a.2 (bas j x))
    (o.right (pts a.1) a.2 W)).bind fun c => .done (a.1, c)
end BlockRowFolds
