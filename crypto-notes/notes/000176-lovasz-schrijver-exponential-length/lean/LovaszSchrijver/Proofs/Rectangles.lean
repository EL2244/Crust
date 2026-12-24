import LovaszSchrijver.Nodes
import LovaszSchrijver.Proofs.Lines

/-!
# A linear line is a comparison of two numbers

Suppose that each variable belongs either to the row or to the column. Then a context is a rectangle, a product of
literals is a function of the row times a function of the column, and an affine function is the slack of a node. So each
linear line has a node that fails exactly where the line does.
-/

noncomputable section

namespace LSLowerBound
open ProofSystems BranchAndCut
variable {X Y W : Type} {point : X → Y → W → Bool}

/-- In the assignment `point x y`, each variable is determined by the row `x` or by the column `y`. -/
def SplitsVariables (point : X → Y → W → Bool) : Prop :=
  ∀ w, (∃ r : X → Bool, ∀ x y, point x y w = r x) ∨ ∃ c : Y → Bool, ∀ x y, point x y w = c y

/-- The slack of the node `g` is the left-hand side of the line `l` in its context, and elsewhere `g` holds. -/
structure Represents (point : X → Y → W → Bool) (g : Node X Y) (l : Line W) : Prop where
  slack_eq {x y} : point x y ∈ l.points → g.slack x y = l.f (point x y)
  mem_points {x y} : g.Fails x y → point x y ∈ l.points

theorem Represents.fails_iff {g : Node X Y} {l : Line W} (h : Represents point g l) {x : X} {y : Y} :
    g.Fails x y ↔ point x y ∈ l.points ∧ l.f (point x y) < 0 :=
  ⟨fun fails => ⟨h.mem_points fails, h.slack_eq (h.mem_points fails) ▸ sub_neg.2 fails⟩,
    fun ⟨mem, neg⟩ => sub_neg.1 ((h.slack_eq mem).trans_lt neg)⟩

namespace SplitsVariables
variable (split : SplitsVariables point)
include split

/-- A context is a rectangle. -/
theorem rectangle (l : Line W) : ∃ (A : Set X) (B : Set Y), ∀ x y, point x y ∈ l.points ↔ x ∈ A ∧ y ∈ B := by
  have one (w : W) (b : Bool) : ∃ (A : Set X) (B : Set Y), ∀ x y, point x y w = b ↔ x ∈ A ∧ y ∈ B := by
    obtain ⟨r, h⟩ | ⟨c, h⟩ := split w
    · exact ⟨{x | r x = b}, .univ, by simp [h]⟩
    · exact ⟨.univ, {y | c y = b}, by simp [h]⟩
  choose A B h using one
  exact ⟨{x | ∀ w b, l.context w = some b → x ∈ A w b}, {y | ∀ w b, l.context w = some b → y ∈ B w b}, fun x y => by
    simp only [Line.points, Set.mem_ofPred_eq, h, forall_and]⟩

/-- A product of literals is a nonnegative function of the row times one of the column. -/
theorem literals (ws : List (Literal W)) : ∃ (α : X → ℝ) (β : Y → ℝ), (∀ x, 0 ≤ α x) ∧ (∀ y, 0 ≤ β y) ∧
    ∀ x y, (ws.map (literal · (point x y))).prod = α x * β y := by
  induction ws with
  | nil => exact ⟨1, 1, by simp⟩
  | cons w ws ih =>
    obtain ⟨α, β, hα, hβ, eq⟩ := ih
    simp only [List.map_cons, List.prod_cons, eq]
    obtain ⟨r, h⟩ | ⟨c, h⟩ := split w.1
    · exact ⟨fun x => if r x = w.2 then α x else 0, β, fun x => ite_nonneg (hα x) le_rfl, hβ, by simp [literal, h]⟩
    · exact ⟨α, fun y => if c y = w.2 then β y else 0, hα, fun y => ite_nonneg (hβ y) le_rfl, by simp [literal, h]⟩

/-- An affine function is the slack of a node. -/
theorem affine {f : (W → Bool) → ℝ} (hf : HasCubeDegreeLE f 1) : ∃ g : Node X Y, ∀ x y, g.slack x y = f (point x y) := by
  suffices ∀ d, HasCubeDegreeLE f d → d ≤ 1 → ∃ g : Node X Y, ∀ x y, g.slack x y = f (point x y) from this 1 hf le_rfl
  clear hf
  intro d hf
  induction hf using HasDegreeLEIn.induction with
  | const a => exact fun _ => ⟨⟨0, fun _ => a⟩, by simp [Node.slack]⟩
  | add f f' d _ _ ih ih' =>
    intro hd
    obtain ⟨g, hg⟩ := ih hd
    obtain ⟨g', hg'⟩ := ih' hd
    exact ⟨⟨g.a + g'.a, g.b + g'.b⟩, fun x y => by simp only [← hg, ← hg', Node.slack, Pi.add_apply]; ring⟩
  | mul_coord f d w hf =>
    intro hd
    obtain ⟨a, ha⟩ := hasDegreeLEIn_zero_iff.1 (hf.mono (by omega))
    obtain ⟨r, h⟩ | ⟨c, h⟩ := split w
    · exact ⟨⟨fun x => -if r x then a else 0, 0⟩, by simp [Node.slack, cubePoint, ha, h]⟩
    · exact ⟨⟨0, fun y => if c y then a else 0⟩, by simp [Node.slack, cubePoint, ha, h]⟩

/-- Every linear line has a node: that of its affine function, confined to the rectangle of its context. -/
theorem exists_represents [Finite X] [Finite Y] {l : Line W} (linear : l.Linear) : ∃ g, Represents point g l := by
  obtain ⟨f, affine, is⟩ := linear
  obtain ⟨g, hg⟩ := split.affine affine
  obtain ⟨A, B, rectangle⟩ := split.rectangle l
  obtain ⟨g', inside, outside⟩ := g.exists_restriction (· ∈ A) (· ∈ B)
  refine ⟨g', @fun x y mem => ?_, @fun x y fails => (rectangle x y).2 (outside x y fails)⟩
  obtain ⟨hx, hy⟩ := (rectangle x y).1 mem
  simp only [is mem, ← hg, Node.slack, inside x y hx hy]

end SplitsVariables
end LSLowerBound
