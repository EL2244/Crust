import WalkingOut.Staircases.RecipeCircuits
import WalkingOut.Staircases.Routes
import Shared.Cryptography.Definitions.Encodings

/-!
# The walk on a staircase is efficient if its parts are

Bob's work in a round is to follow his route, which takes three products and one use of his rule for each step, and to
act on a point. Alice acts on one point for each move.
-/

noncomputable section
namespace WalkingOut.Staircase
open Complexity Cryptography
open scoped RightActions
variable {G X α β : Type} [Group G] [Bits G] [Bits α] [Bits β] {D L M m s t j : ℕ}

/-! ## Rules that keep a state -/

/-- A mask is written as an element of `G`. -/
theorem isProj_mask {H : Subgroup G} {h : α → H} (known : IsProj h) : IsProj fun a => (h a : G) := known

/-- A rule may keep a state, which it computes from `g₀` and updates after each mask. -/
theorem hasCirc_state (W : Staircase G X D L) {start : G → β} {update : β → G → β} (first : HasCirc start s)
    (later : HasCirc (fun p : β × G => update p.1 p.2) M) (le : j ≤ L) :
    HasCirc (fun p : G × (Fin L → W.H) => (W.earlier p.2 j).foldl update (start p.1)) (s + j * M) := by
  induction j with
  | zero => exact (first.comp_proj IsProj.id.fst).mono (Nat.le_add_right _ _)
  | succ j ih =>
    have mask : IsProj fun p : G × (Fin L → W.H) => (p.2 ⟨j, le⟩ : G) := isProj_mask (by fun_prop)
    refine ((later.comp₂ (ih (by omega)) (mask.hasCirc (s := 0))).congr fun p => ?_).mono (by linarith)
    rw [W.earlier_succ _ le, List.foldl_append]
    rfl

/-! ## Efficient staircases -/

variable [MulAction Gᵐᵒᵖ X] [Bits X]

/-- `M` bounds the numbers of moves and steps, the lengths of group elements and points, and the circuit sizes of the
product, the action, the test and the rule. -/
structure Efficient (W : Staircase G X D L) (M : ℕ) : Prop where
  short : D ≤ M ∧ L ≤ M ∧ len G ≤ M ∧ len X ≤ M
  product : HasCirc (fun p : G × G => p.1 * p.2) M
  action : HasCirc (fun p : X × G => p.1 <• p.2) M
  test : HasCirc W.Z M
  index : ∀ j ≤ L, HasCirc (fun p : G × (Fin L → W.H) => W.index p.1 (W.earlier p.2 j)) M
  correction : ∀ j ≤ L, HasCirc (fun p : G × (Fin L → W.H) => W.correction p.1 (W.earlier p.2 j)) M

namespace Efficient
variable {W : Staircase G X D L} (fast : W.Efficient M)
include fast

theorem mul {g h : α → G} (left : HasCirc g s) (right : HasCirc h t) : HasCirc (fun a => g a * h a) (s + t + M) :=
  HasCirc.comp₂ (φ := (· * ·)) fast.product left right

theorem act {y : α → X} {g : α → G} (point : HasCirc y s) (element : HasCirc g t) :
    HasCirc (fun a => y a <• g a) (s + t + M) :=
  HasCirc.comp₂ (φ := (· <• ·)) fast.action point element

/-- From a list with one entry for each move, Bob takes the entry for the correct move of step `j`. -/
theorem select (le : j ≤ L) {list : α → Fin D → β} {route : α → G × (Fin L → W.H)} (listed : IsProj list)
    (known : IsProj route) (short : len β ≤ M) :
    HasCirc (fun a => list a (W.index (route a).1 (W.earlier (route a).2 j))) (4 * (M * M)) := by
  refine ((listed.hasCirc (s := 0)).lookup ((fast.index j le).comp_proj known)).mono ?_
  grw [Fintype.card_fin, len_fin_le, short, fast.short.1]
  linarith [Nat.le_mul_self M]

/-- The first `j` steps of Bob's route. -/
theorem route (le : j ≤ L) : HasCirc (fun p : G × (Fin L → W.H) => W.route p.1 p.2 j le) (j * (8 * (M * M))) := by
  induction j with
  | zero => exact IsProj.id.fst.hasCirc
  | succ j ih =>
    have move := fast.select (Nat.le_of_succ_le le) (.const W.move) .id fast.short.2.2.1
    have mask : IsProj fun p : G × (Fin L → W.H) => (p.2 ⟨j, le⟩ : G) := isProj_mask (by fun_prop)
    refine (fast.mul (fast.mul (fast.mul (ih (by omega)) move) (mask.hasCirc (s := 0)))
      (fast.correction j (by omega))).mono ?_
    linarith [Nat.le_mul_self M]

end Efficient

/-- Every ingredient of the walk has size `9 M³`. -/
theorem Efficient.recipe {W : Staircase G X D (m + 1)} (fast : W.Efficient M) :
    W.recipe.Sized noGates (9 * (M * (M * M))) := by
  obtain ⟨moves, steps, elements, points⟩ := fast.short
  have square := Nat.le_mul_self M
  have cube := Nat.mul_le_mul_left M square
  have start {α : Type} [Bits α] : HasCirc (fun _ : α => W.x) 0 := (IsProj.const W.x).hasCirc
  -- What Bob uses when he relays or reads at step `j`.
  have own : IsProj fun x : W.RouteCoins × (Fin D → X) => (x.1.1, x.1.2.1) := by fun_prop
  have answer (j : Fin (m + 1)) := fast.select j.isLt.le IsProj.id.snd own points
  have correction (j : Fin (m + 1)) := (fast.correction j j.isLt.le).comp_proj own
  refine ⟨?short, fun j => ?stair, fun i => ?relay, fun j => ?top, fun a j => ?answer, ?test⟩
  case short =>
    simp only [len_prod, len_fun, Fintype.card_fin, show len W.H = len G from rfl]
    grw [moves, steps, elements, points]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  case stair =>
    refine ((fast.act start (fast.route j.isLt.le)).comp_proj (f := fun b : W.RouteCoins => (b.1, b.2.1))
      (by fun_prop)).with.mono ?_
    grw [j.isLt.le.trans steps]
    linarith
  case relay =>
    have mask := (isProj_mask ((IsProj.apply i.castSucc).comp own.snd)).hasCirc (s := 0)
    exact (fast.act (answer i.castSucc) (fast.mul mask (correction i.castSucc))).with.mono (by omega)
  case top =>
    have fresh : IsProj fun b : W.RouteCoins => b.2.2 j := by fun_prop
    exact (fast.act start (fresh.hasCirc (s := 0))).with.mono (by omega)
  case answer =>
    have each (u : Fin D) : HasCirc (fun x : W.AliceCoins × X => W.respond a u (x.1 j u) x.2) (2 * M) := by
      have coins : IsProj fun x : W.AliceCoins × X => x.1 j u := by fun_prop
      cases a
      · exact (fast.act start (coins.snd.hasCirc (s := 0))).mono (by omega)
      · exact (fast.act (IsProj.id.snd.hasCirc (s := 0)) (fast.mul ((IsProj.const (W.move u)).hasCirc (s := 0))
          ((isProj_mask coins.fst).hasCirc (s := 0)))).mono (by omega)
    refine (HasCirc.pi_const each).with.mono ?_
    grw [Fintype.card_fin, moves]
    linarith
  case test => exact (fast.test.comp (fast.act (answer (.last m)) (correction (.last m)))).with.mono (by omega)

/-- **One run has polynomial size.** -/
theorem Efficient.sized {W : Staircase G X D L} (fast : W.Efficient M) (pos : 1 ≤ L) (two : 2 ≤ M) :
    W.conversation.Sized (M ^ 13) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' pos
  have steps := fast.short.2.1
  have cube := (Nat.le_mul_self M).trans (Nat.mul_le_mul_left M (Nat.le_mul_self M))
  refine Conversation.sizedWith_noGates.1 (fast.recipe.conversation ?_)
  calc (4 * m + 1) * (7 * (9 * (M * (M * M))) + 4 * m + 6)
    _ ≤ (4 * M) * (128 * (M * (M * M))) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 ^ 9 * M ^ 4 := by ring
    _ ≤ M ^ 9 * M ^ 4 := by gcongr
    _ = M ^ 13 := by ring

end WalkingOut.Staircase
