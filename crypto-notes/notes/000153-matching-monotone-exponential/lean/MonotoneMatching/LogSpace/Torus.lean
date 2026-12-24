import MonotoneMatching.Graph.Expander
import MonotoneMatching.LogSpace.Calculus

/-! # Steps in the Margulis–Gabber–Galil graph are computed in logarithmic space -/

namespace MonotoneMatching

variable {k : ℕ} {q : Env → ℕ}

/-- Numbers that represent the coordinates of the point `p` are computed in logarithmic space. -/
def LogPoint (k : ℕ) (p : ∀ e, Torus (q e)) : Prop :=
  ∃ x y, LogFun k x ∧ LogFun k y ∧ ∀ e, p e = ((x e : ZMod (q e)), (y e : ZMod (q e)))

variable {p p' : ∀ e, Torus (q e)}

theorem LogPoint.eq (hq : LogFun k q) (hp : LogPoint k p) (hp' : LogPoint k p') : LogPred k fun e => p e = p' e := by
  obtain ⟨x, y, hx, hy, eq⟩ := hp
  obtain ⟨x', y', hx', hy', eq'⟩ := hp'
  exact .congr (p := fun e => x e % q e = x' e % q e ∧ y e % q e = y' e % q e) (by logspace) fun e => by
    simp only [eq, eq', Prod.mk.injEq, ZMod.natCast_eq_natCast_iff']

variable [∀ e, NeZero (q e)]

/-- A shear adds `2 y + c` to `x`, or `2 x + c` to `y`. Its inverse adds `q - 1` times as much. -/
theorem LogPoint.generator (hq : LogFun k q) (hp : LogPoint k p) (g : Generator) :
    LogPoint k fun e => Margulis.family (q e) g (p e) := by
  obtain ⟨x, y, hx, hy, eq⟩ := hp
  have minus (e : Env) : ((q e - 1 : ℕ) : ZMod (q e)) = -1 := by rw [Nat.cast_sub (NeZero.pos (q e))]; simp
  have shears (i : Fin 4) : ∃ c : ℕ,
      (∀ q, Margulis.generators q i = Margulis.shear c) ∨ ∀ q, Margulis.generators q i = Margulis.shear' c := by
    refine ⟨i % 2, ?_⟩
    fin_cases i <;> simp [Margulis.generators]
  rcases g with i | i <;> obtain ⟨c, h | h⟩ := shears i
  · exact ⟨fun e => x e + (2 * y e + c), y, by logspace, hy, by simp [Margulis.family, h, eq]⟩
  · exact ⟨x, fun e => y e + (2 * x e + c), hx, by logspace, by simp [Margulis.family, h, eq]⟩
  · refine ⟨fun e => x e + (q e - 1) * (2 * y e + c), y, by logspace, hy, ?_⟩
    simp [Margulis.family, Margulis.shear, h, eq, minus, sub_eq_add_neg]
  · refine ⟨x, fun e => y e + (q e - 1) * (2 * x e + c), hx, by logspace, ?_⟩
    simp [Margulis.family, Margulis.shear', h, eq, minus, sub_eq_add_neg]

theorem LogPoint.walk (hq : LogFun k q) (hp : LogPoint k p) : ∀ word, LogPoint k fun e => walk (q e) word (p e)
  | [] => hp
  | g :: word => by simpa only [walk_cons, Equiv.Perm.mul_apply] using (hp.walk hq word).generator hq g

end MonotoneMatching
