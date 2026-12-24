import Extraction.Basic
/-! Merkle paths under a fixed function h. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
variable {Str Hash : Type} (h : Str → Hash) (node : Hash × Hash → Str)

/-- A collision of h. -/
def Coll (x : Str × Str) : Prop := x.1 ≠ x.2 ∧ h x.1 = h x.2
/-- The two children of the parent of node x at index p with sibling y. -/
def kids (p : ℕ) (x y : Hash) : Hash × Hash := if p % 2 = 0 then (x, y) else (y, x)
/-- The root reached from x at index p along the siblings, bottom first. -/
def climb : Hash → ℕ → List Hash → Hash
  | x, _, [] => x
  | x, p, y :: ys => climb (h (node (kids p x y))) (p / 2) ys
/-- Climb two paths together and stop at the first level where the outputs meet. -/
noncomputable def clash : Str → Str → ℕ → List Hash → List Hash → Str × Str
  | a, a', p, y :: ys, y' :: ys' =>
      if h a = h a' then (a, a') else clash (node (kids p (h a) y)) (node (kids p (h a') y')) (p / 2) ys ys'
  | a, a', _, _, _ => (a, a')

theorem kids_inj {p : ℕ} {x y x' y' : Hash} (e : kids p x y = kids p x' y') : x = x' := by
  unfold kids at e; split_ifs at e <;> simp_all

/-- Two paths of one length from different inputs to one root give a collision. -/
theorem clash_coll (hn : Function.Injective node) (ys : List Hash) : ∀ (ys' : List Hash) (a a' : Str) (p : ℕ),
    a ≠ a' → ys.length = ys'.length → climb h node (h a) p ys = climb h node (h a') p ys' →
    Coll h (clash h node a a' p ys ys') := by
  induction ys with
  | nil => intro ys' a a' p hne hl e; cases ys' with
    | nil => exact ⟨hne, e⟩
    | cons _ _ => simp at hl
  | cons y ys ih => intro ys' a a' p hne hl e; cases ys' with
    | nil => simp at hl
    | cons y' ys' =>
      simp only [clash]; split_ifs with hh
      · exact ⟨hne, hh⟩
      · exact ih ys' _ _ _ (fun e' => hh (kids_inj (hn e'))) (by simpa using hl) e
end TapeTheorems
