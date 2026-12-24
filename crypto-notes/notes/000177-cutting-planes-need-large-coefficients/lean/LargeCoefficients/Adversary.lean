import LargeCoefficients.Adversary.Extension
import LargeCoefficients.Statements
/-!
# The adversary (Section 4): proof of Theorem 3.4

The paper follows the adversary from the last node down to a leaf. Here the same argument is an induction from the leaves
upward. A node is *harmless* if for every row `x` there are `w` vertices, those that the node remembers, such that no pair
`(x, y)` that is safe on them lies in the triangle.

* A leaf is harmless, because a safe pair shows no differing bit.
* A union of two harmless nodes is harmless with `2w` vertices.
* If its row function takes few values, it is then harmless with `w` vertices, once a few rows and columns are discarded.
  This is `forgetting`, and it is where the shift is made.
* The last node, whose triangle is everything, is not harmless.
-/
noncomputable section
namespace LargeCoefficients
open Finset ProofSystems

namespace Game
variable {G : Game} {g g' g'' : G.Node} {X X' : Set G.Row} {Y Y' : Set G.Column} {size : ℕ}

/-- Within `X × Y`, safety on the `size` vertices that the node remembers for a row keeps a pair out of the triangle. -/
def Harmless (g : G.Node) (X : Set G.Row) (Y : Set G.Column) (size : ℕ) : Prop :=
  ∀ x ∈ X, ∃ I, #I ≤ size ∧ ∀ y ∈ Y, Safe x y I → ¬g.Contains x y

theorem Harmless.mono (h : Harmless g X Y size) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : Harmless g X' Y' size :=
  fun x hx => (h x (hX hx)).imp fun _ h => ⟨h.1, fun y hy => h.2 y (hY hy)⟩

/-- A leaf remembers the vertices of its weight, and a union node what either premise remembers. -/
theorem DagStep.harmless {premises} (step : G.DagStep premises g) (pos : 0 < size)
    (h : ∀ g' ∈ premises, Harmless g' X Y size) : Harmless g X Y (2 * size) := fun x hx => by
  cases step with
  | leaf bit differs =>
    refine ⟨bit.1.vertices, bit.1.card_vertices.trans (by omega), fun y _ safe inside => ?_⟩
    simpa [(differs x y inside).2] using safe.bits_le (differs x y inside).1
  | @union _ g' g'' covered =>
    obtain ⟨I', small', outside'⟩ := h g' (by simp) x hx
    obtain ⟨I'', small'', outside''⟩ := h g'' (by simp) x hx
    exact ⟨I' ∪ I'', (card_union_le _ _).trans (by omega), fun y hy safe inside => (covered x y inside).elim
      (outside' y hy (safe.mono subset_union_left)) (outside'' y hy (safe.mono subset_union_right))⟩

variable [NeZero G.n] [NeZero G.L]

/-- By the extension lemma, the triangle of a harmless node has no room for a state. -/
theorem Harmless.no_state (adm : G.Admissible) (h : Harmless g X Y (2 * G.w))
    (inside : ∀ x ∈ X, ∀ y ∈ Y, g.Contains x y) : ¬HasState X Y := fun state => by
  classical
  choose! J small outside using h
  obtain ⟨x, hx, y, hy, safe⟩ := extension_lemma adm state (fun x => if x ∈ X then J x else ∅) (by grind)
  exact outside x hx y hy (by rwa [ite_eq_left hx] at safe) (inside x hx y hy)

/-- **Forgetting.** A node that is harmless with `2w` vertices is harmless with `w`, for the rows that are shiftable and the
columns that are dense. -/
theorem forgetting (adm : G.Admissible) (h : Harmless g X Y (2 * G.w)) :
    Harmless g {x | Shiftable X g.a G.w x} {y | DenseBelow Y g.b G.w G.θ y} G.w := by
  intro x ⟨I, small, shiftable⟩
  refine ⟨I, small, fun y dense safe inside => ?_⟩
  -- Shift the piece that is cut off from the root. This gives a state among the rows above `x` and the columns below `y`.
  obtain ⟨t, x', pos, lowered, spread⟩ := shiftable (cutOff x y I) fun _ hu => (mem_cutOff.1 hu).1
  obtain ⟨safe', rooted⟩ := safe.shift pos lowered
  have state : HasState {x' | x' ∈ X ∧ g.a x ≤ g.a x'} {y' | y' ∈ Y ∧ g.b y' ≤ g.b y} :=
    ⟨x', y, I, small, safe', rooted, spread, dense _ (card_image_le.trans small)⟩
  refine (h.mono (fun _ h => h.1) fun _ h => h.1).no_state adm (fun _ above _ below => ?_) state
  exact below.2.trans_lt (inside.trans_le above.2)

/-- Discarding the exceptions node by node makes all nodes harmless, at a small price for each. -/
theorem exists_all_harmless (adm : G.Admissible) {nodes : List G.Node} (dag : Derivation G.DagStep nodes)
    (few : ∀ g ∈ nodes, (Set.range g.a).ncard ≤ G.R) :
    ∃ X Y, (∀ g ∈ nodes, Harmless g X Y G.w) ∧ 1 - nodes.length * (2 * (1 / 2) ^ G.w) ≤ (unif G.Row).pr (· ∈ X) ∧
      1 - nodes.length * (1 / 4) ^ G.w ≤ (unif G.Column).pr (· ∈ Y) := by
  have pos : 0 < G.w := Nat.zero_lt_of_lt adm.four_le_w
  induction dag with
  | nil => exact ⟨.univ, .univ, by simp, by simp, by simp⟩
  | @cons earlier _ g _ step premises ih =>
    obtain ⟨X, Y, harmless, rows, columns⟩ := ih fun g hg => few g (.tail _ hg)
    refine ⟨{x | x ∈ X ∧ Shiftable X g.a G.w x}, {y | y ∈ Y ∧ DenseBelow Y g.b G.w G.θ y},
      List.forall_mem_cons.2 ⟨?_, fun g hg => (harmless g hg).mono (fun _ h => h.1) fun _ h => h.1⟩, ?_, ?_⟩
    · exact (forgetting adm (step.harmless pos fun g hg => harmless g (premises hg))).mono (fun _ h => h.2) fun _ h => h.2
    · have lost := shifting_lemma X g.a G.w <| by
        rw [card_vertex]; exact (le_div_iff₀ (by positivity)).1 (few g (.head _))
      have := (unif G.Row).pr_and_add_pr_and_not (· ∈ X) (Shiftable X g.a G.w)
      simp only [List.length_cons, Nat.cast_succ, Set.mem_ofPred_eq]
      linarith
    · have lost := dense_columns Y g.b G.w θ_pos.le (θ := G.θ)
      have total : (Fintype.card (G.Vertex × Fin G.L) + 1) ^ G.w * G.θ = (1 / 4) ^ G.w := by
        rw [Fintype.card_prod, card_vertex, Fintype.card_fin, θ, mul_one_div, ← div_pow]
        congr 1; push_cast; field_simp
      have := (unif G.Column).pr_and_add_pr_and_not (· ∈ Y) (DenseBelow Y g.b G.w G.θ)
      simp only [List.length_cons, Nat.cast_succ, Set.mem_ofPred_eq]
      linarith

/-- A rectangle with most rows and most columns has a state in which nothing is remembered. -/
theorem hasState_of_large (pos : 0 < G.w) (rows : 1 / 2 < (unif G.Row).pr (· ∈ X))
    (columns : 1 / 2 < (unif G.Column).pr (· ∈ Y)) : HasState X Y := by
  obtain ⟨I, x, empty, spread⟩ := exists_spread (X := X) (w := 1) (by rwa [pow_one])
  obtain rfl : I = ∅ := by simpa using empty
  have base : (2 : ℝ) ≤ 4 * G.N * G.L + 4 := by have : (0 : ℝ) ≤ 4 * G.N * G.L := (by positivity); linarith
  have : G.θ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (base.trans (le_self_pow₀ (by linarith) pos.ne'))
  exact ⟨x, fun _ => (0, 0), ∅, by simp, safe_empty, by simp [Rooted], spread,
    this.trans_lt (columns.trans_eq (Law.pr_congr _ fun y => .rfl))⟩

end Game

/-- **Theorem 3.4.** -/
theorem many_values : ManyValues := by
  intro G adm nodes ⟨dag, last, mem, everything⟩ short
  have hw := adm.four_le_w
  have hn : 0 < G.n := Nat.zero_lt_of_lt adm.k_lt_n
  have : NeZero G.n := ⟨hn.ne'⟩
  have : NeZero G.L := ⟨fun zero => adm.le_L.not_gt <| by
    have : 0 < G.w := by omega
    simpa only [zero, Nat.cast_zero, mul_zero, zero_add] using mul_pos (by positivity) (Real.log_pos (by norm_num))⟩
  by_contra! few
  obtain ⟨X, Y, harmless, rows, columns⟩ := Game.exists_all_harmless adm dag few
  have loss : nodes.length * (1 / 2 : ℝ) ^ G.w ≤ 1 / 8 := calc
    _ ≤ 2 ^ (G.w - 3) * (1 / 2 : ℝ) ^ (G.w - 3 + 3) := by
      rw [Nat.sub_add_cancel (by omega)]; gcongr; exact_mod_cast short
    _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have : nodes.length * (1 / 4 : ℝ) ^ G.w ≤ nodes.length * (1 / 2 : ℝ) ^ G.w := by gcongr; norm_num
  refine Game.Harmless.no_state adm (fun x hx => ?_) (fun x _ y _ => everything x y)
    (Game.hasState_of_large (X := X) (Y := Y) (by omega) (by linarith) (by linarith))
  exact (harmless last mem x hx).imp fun I h => ⟨by omega, h.2⟩

end LargeCoefficients
