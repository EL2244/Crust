import LovaszSchrijver.Definitions.Circuits
import LovaszSchrijver.Nodes

/-!
# Infinite values

A wire may carry `±∞`, but a node compares real numbers. So we replace `±∞` by `±Λ`. Only finitely many values occur, and
for all large `Λ` this changes no comparison. We also negate values, to turn a minimum into a maximum.
-/

noncomputable section

namespace LSLowerBound
open Filter

/-! ## Replacing infinity by a large number -/

/-- The value, with `±∞` replaced by `±Λ`. -/
def clip (Λ : ℝ) : EReal → ℝ
  | ⊥ => -Λ
  | ⊤ => Λ
  | (r : ℝ) => r

@[simp] theorem clip_bot (Λ : ℝ) : clip Λ ⊥ = -Λ := rfl
@[simp] theorem clip_top (Λ : ℝ) : clip Λ ⊤ = Λ := rfl
@[simp] theorem clip_coe (Λ r : ℝ) : clip Λ r = r := rfl
@[simp] theorem clip_zero (Λ : ℝ) : clip Λ 0 = 0 := rfl
@[simp] theorem clip_one (Λ : ℝ) : clip Λ 1 = 1 := rfl

theorem eventually_clip_lt_clip {u v : EReal} (h : u < v) : ∀ᶠ Λ in atTop, clip Λ u < clip Λ v := by
  filter_upwards [eventually_gt_atTop (-clip 0 v), eventually_gt_atTop (clip 0 u)] with Λ hv hu
  cases u <;> cases v <;>
    simp only [clip_bot, clip_top, clip_coe, not_lt_bot, not_top_lt, EReal.coe_lt_coe_iff] at * <;> linarith

theorem eventually_clip_lt_iff (u v : EReal) : ∀ᶠ Λ in atTop, clip Λ u < clip Λ v ↔ u < v := by
  rcases lt_trichotomy u v with h | rfl | h
  · exact (eventually_clip_lt_clip h).mono fun _ h' => iff_of_true h' h
  · exact .of_forall fun _ => by simp
  · exact (eventually_clip_lt_clip h).mono fun _ h' => iff_of_false h'.not_gt h.not_gt

theorem eventually_clip_le_clip {u v : EReal} (h : u ≤ v) : ∀ᶠ Λ in atTop, clip Λ u ≤ clip Λ v :=
  (eventually_clip_lt_iff v u).mono fun _ e => not_lt.1 fun lt => (e.1 lt).not_ge h

theorem clip_le (Λ : ℝ) {v : EReal} (h : v ≠ ⊥) : clip Λ v ≤ v := by cases v <;> simp_all

theorem le_clip (Λ : ℝ) {v : EReal} (h : v ≠ ⊤) : v ≤ clip Λ v := by cases v <;> simp_all

variable {V X Y : Type}

/-- The node of a wire that carries `u x` in the row `x` and `v y` in the column `y`. -/
def comparison (Λ : ℝ) (u : X → EReal) (v : Y → EReal) : Node X Y := ⟨fun x => clip Λ (u x), fun y => clip Λ (v y)⟩

theorem eventually_fails_iff [Finite X] [Finite Y] (u : X → EReal) (v : Y → EReal) :
    ∀ᶠ Λ in atTop, ∀ x y, (comparison Λ u v).Fails x y ↔ v y < u x :=
  eventually_all.2 fun x => eventually_all.2 fun y => eventually_clip_lt_iff (v y) (u x)

/-! ## Negating all values and exchanging rows with columns -/

@[simp] theorem clip_neg (Λ : ℝ) (v : EReal) : clip Λ (-v) = -clip Λ v := by
  cases v
  exacts [(neg_neg Λ).symm, rfl, rfl]

/-- The same comparison, with the roles of the row and the column exchanged. -/
def Node.transpose (g : Node X Y) : Node Y X := ⟨fun y => -g.b y, fun x => -g.a x⟩

@[simp] theorem Node.slack_transpose (g : Node X Y) (x : X) (y : Y) : g.transpose.slack y x = g.slack x y :=
  neg_sub_neg _ _

@[simp] theorem Node.fails_transpose {g : Node X Y} {x : X} {y : Y} : g.transpose.Fails y x ↔ g.Fails x y :=
  neg_lt_neg_iff

theorem transpose_comparison (Λ : ℝ) (u : X → EReal) (v : Y → EReal) :
    (comparison Λ (fun y => -v y) fun x => -u x).transpose = comparison Λ u v := by
  simp [comparison, Node.transpose]

/-- The three kinds of nodes are symmetric in rows and columns. -/
theorem Node.Infers.transpose {violates : V → X → Y → Prop} {m : ℕ} {premises : List (Node X Y)} {g : Node X Y}
    (h : Node.Infers violates m premises g) :
    Node.Infers (fun u y x => violates u x y) m (premises.map Node.transpose) g.transpose := by
  have factor (p : Node X Y) : ∃ p' : Node Y X, (∀ x y, p'.slack y x = p.slack x y) ∧
      (p ∈ Node.one :: premises → p' ∈ Node.one :: premises.map Node.transpose) := by
    by_cases one : p = .one
    · exact ⟨.one, fun _ _ => one ▸ rfl, fun _ => List.mem_cons_self⟩
    · exact ⟨p.transpose, p.slack_transpose, fun h => .tail _ (List.mem_map_of_mem ((List.mem_cons.1 h).resolve_left one))⟩
  choose T slack mem using factor
  cases h with
  | leaf u h => exact .leaf u fun y x fails => h x y (Node.fails_transpose.1 fails)
  | union hp hq h => exact .union (List.mem_map_of_mem hp) (List.mem_map_of_mem hq) fun y x => by simpa using h x y
  | conical summands short uses h =>
    refine .conical (summands.map fun j => ⟨j.β, j.α, j.β_nonneg, j.α_nonneg, T j.left, T j.right, T j.squared⟩)
      (by simpa using short) (List.forall_mem_map.2 fun j hj => ⟨mem _ (uses j hj).1, mem _ (uses j hj).2⟩)
      fun y x fails => ?_
    rw [Node.slack_transpose, h x y (Node.fails_transpose.1 fails), List.map_map]
    exact congrArg _ (List.map_congr_left fun j _ => by simp only [Function.comp, Summand.value, slack, mul_comm (j.α x)])

end LSLowerBound
