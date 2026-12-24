import WalkingOut.Staircases.Codes.ZeroColumns
import WalkingOut.Staircases.Routes

/-!
# The staircase of codes

Bob finds a relation among the columns of his first code, and always takes a move that shortens it. He carries the
relation along, because finding it again from the code alone would mean finding a dual word of low weight. After `k`
steps he has reached a zero column. Few codes have one to begin with, and hiding is decisional code equivalence.
-/

noncomputable section
namespace WalkingOut.CodeStaircase
open Complexity Cryptography
open scoped Classical RightActions
variable {F : Type} [Field F] {n k D : ℕ}

/-! ## Bob's rule -/

section
variable [NeZero D] (moves : Fin D → GL (Fin n) F)

/-- Bob takes the first move of the list that shortens his relation `u`. -/
def choice (u : Fin n → F) : Fin D := ((List.finRange D).find? fun i => Shortens (moves i) u).getD 0

theorem shortens_choice {u : Fin n → F} (h : ∃ i, Shortens (moves i) u) : Shortens (moves (choice moves u)) u := by
  unfold choice
  cases found : List.find? _ _ with
  | none => simp_all
  | some i => simpa using List.find?_some found

/-- The relation that Bob holds when he has set out from the code `start` and passed the given masks. -/
def relationAfter (start : Code F n k) (masks : List (GL (Fin n) F)) : Fin n → F :=
  masks.foldl (fun u mask => carry mask (carry (moves (choice moves u)) u)) (firstRelation start)

end

/-! ## The staircase -/

variable [Fintype F]

instance : NeZero (numMoves F n) := ⟨Nat.succ_ne_zero _⟩

variable (F n) in
/-- The moves of the walk on codes, numbered in some way. -/
def allMoves : Fin (numMoves F n) → GL (Fin n) F := move ∘ (Fintype.equivFinOfCardEq (card_moveIndex F n)).symm

theorem range_allMoves : Set.range (allMoves F n) = Set.range move := EquivLike.range_comp _ _

/-- The staircase of codes, at the public code `x`. -/
@[simps] def staircase (x : Code F n k) : Staircase (GL (Fin n) F) (Code F n k) (numMoves F n) k where
  x := x
  H := (Mask.toGLHom F n).range
  move := allMoves F n
  Z := hasZeroColumn
  index g₀ masks := choice (allMoves F n) (relationAfter (allMoves F n) (x <• g₀) masks)
  correction _ _ := 1

/-- A step with Bob's move and any mask removes a column from his relation, unless only one is left. -/
theorem hammingNorm_step_le (u : Fin n → F) (mask : Mask F n) :
    hammingNorm (carry mask.toGL (carry (allMoves F n (choice (allMoves F n) u)) u)) ≤ max 1 (hammingNorm u - 1) := by
  obtain ⟨index, shortens⟩ := exists_move_shortens u
  obtain ⟨i, listed⟩ : move index ∈ Set.range (allMoves F n) := range_allMoves.ge ⟨index, rfl⟩
  rw [hammingNorm_carry_mask]
  exact shortens_choice _ ⟨i, listed ▸ shortens⟩

variable (x : Code F n k)

/-- After `j` steps, Bob holds a relation among at most `k + 1 - j` columns of his code. -/
theorem relation_along_route (lt : k < n) (g₀ : GL (Fin n) F) (f : Fin k → (staircase x).H) {j : ℕ} (le : j ≤ k) :
    let u := relationAfter (allMoves F n) (x <• g₀) ((staircase x).earlier f j)
    IsRelation (x <• (staircase x).route g₀ f j le) u ∧ hammingNorm u ≤ k + 1 - j := by
  induction j with
  | zero => exact firstRelation_spec lt _
  | succ j ih =>
    obtain ⟨relation, short⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨mask, (is_mask : mask.toGL = _)⟩ := (f ⟨j, le⟩).property
    rw [(staircase x).earlier_succ f le, relationAfter, List.foldl_concat, ← relationAfter, Staircase.route,
      staircase_correction, mul_one, op_smul_mul, op_smul_mul, ← is_mask]
    exact ⟨(relation.carry _).carry _, (hammingNorm_step_le _ mask).trans (by omega)⟩

/-- **Codes meet the conditions of Definition 9.1.** -/
theorem staircase_valid [lt : Fact (k < n)] (large : 2 * n ≤ Fintype.card F ^ k) : (staircase x).Valid where
  rare :=
    calc (staircase x).δ = (unif (Code F n k)).pr fun y => hasZeroColumn y := by rw [← x.law_smul]; rfl
      _ ≤ n / (Fintype.card F : ℝ) ^ k := pr_hasZeroColumn_le
      _ ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) two_pos).2 (by norm_cast; omega)
  reachesBottom g₀ f :=
    have ⟨relation, short⟩ := relation_along_route x lt.out g₀ f le_rfl
    relation.zero_column (by omega)

/-- **Hiding is decisional code equivalence,** at the same size and with the same advantage. A uniform invertible matrix
takes `x` to a uniform code, and the subgroup of masks lists each mask once. -/
theorem hiding_iff [Bits F] (S : ℕ) (ε : ℝ) : (staircase x).Hiding S ε ↔ DCE F n k S ε := by
  have : Nonempty (Code F n k) := ⟨x⟩
  have uniform_mask : (law fun mask : Mask F n => ⟨mask.toGL, mask, rfl⟩) = unif (staircase x).H :=
    law_bijective (MonoidHom.ofInjective (f := Mask.toGLHom F n) Mask.toGL_injective).bijective
  have masked : (law fun p : GL (Fin n) F × (staircase x).H => (x <• p.1, x <• (p.1 * p.2))) =
      law fun p : Code F n k × Mask F n => (p.1, p.1 <• p.2) := by
    rw [← law_comp_snd fun _ => uniform_mask, ← law_comp_fst fun _ => x.law_smul]
    simp only [op_smul_mul, Code.smul_mask]
  have unrelated : (law fun p : GL (Fin n) F × GL (Fin n) F => (x <• p.1, x <• p.2)) = unif _ :=
    law_pair_unif x.law_smul fun _ => x.law_smul
  rw [dce_iff, ← masked, ← unrelated]
  rfl

end WalkingOut.CodeStaircase
