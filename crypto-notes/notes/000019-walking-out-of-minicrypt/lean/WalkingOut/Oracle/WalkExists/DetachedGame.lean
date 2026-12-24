import WalkingOut.Oracle.WalkExists.FreshStrings
import WalkingOut.Oracle.WalkExists.HighTop

/-!
# A random child looks detached (Section 10.4, the claim in italics)

A distinguisher that makes `S` queries will not find the coins that lead from a parent to the string that it was given.
So that string might as well be the top of a separate tree, of the right height.
-/

noncomputable section
namespace WalkingOut.Oracle.Shape
open Complexity Cryptography Finset Forest
variable {P : Shape} {B S θ t : ℕ} {σ : ℝ} {U : Finset P.forest.Cell} {x₀ x : P.forest.Config} {j : Fin P.T}
  {b : P.Body}

/-- The string of the child of `b` at clock `j`, under a move or a mask with uniform coins. -/
def randomChild (j : ℕ) (b : P.Body) (isMove : Bool) (x : P.forest.Config) : Law (Str P.s) :=
  law (childString x j b isMove)

/-- The output of `D` in the *detached game*: it receives a uniform string, which is the top of a separate tree of
extended height `t`. -/
def detached (μ : Law P.forest.Config) (D : Str P.s → P.forest.Test S θ) (j : Fin P.T) (t : ℕ) : Law F2 :=
  μ.bind fun x => law fun Y => (D Y).algorithm.run (answerDetached x (j.succ, .inr Y) (P.BitsLe t))

/-- The chance that uniform coins are among `B` that are fixed or `S` that are tried. It is the main term of the paper's
`g₀`. -/
abbrev guessing (P : Shape) (B S : ℕ) : ℝ := (B + S) / 2 ^ P.κ

/-- The chance that one of `S` queries finds a string that has dropped from height `R - 1` to the cut-off `θ`. -/
abbrev dropping (P : Shape) (S θ : ℕ) : ℝ := S * (2 ^ θ / 2 ^ (P.α * (P.R - 1)))

/-- The chance that the detached tree meets the rest of the forest or one of `B` fixed cells. -/
abbrev colliding (B : ℕ) (σ : ℝ) : ℝ := (3 * B + 1 + σ) * σ

/-! ## Nobody guesses the coins -/

/-- An event that holds for at most one string of `k` bits has probability at most `2^(-k)`. -/
theorem pr_le_of_one_string {k : ℕ} {E : Str k → Prop} (unique : ∀ r r', E r → E r' → r = r') :
    (unif (Str k)).pr E ≤ 1 / 2 ^ k := by
  by_cases occurs : ∃ r, E r
  · obtain ⟨r', happens⟩ := occurs
    exact (Law.pr_mono _ fun r => (unique r r' · happens)).trans (by simp [pr_unif_eq])
  · exact (Law.pr_eq_zero _ (not_exists.1 occurs)).trans_le (by positivity)

/-- Uniform coins rarely select a fixed cell. -/
theorem pr_coins_fixed_le (few : #{c ∈ U | c.1 = j} ≤ B) (b : P.Body) (isMove : Bool) :
    ((unif (Str P.κ)).pr fun r => (j, b, isMove, r) ∈ U) ≤ B / 2 ^ P.κ :=
  calc _ ≤ (unif (Str P.κ)).pr (· ∈ {c ∈ U | c.1 = j}.image (·.2.2.2)) :=
        Law.pr_mono _ fun r mem => mem_image.2 ⟨_, mem_filter.2 ⟨mem, rfl⟩, rfl⟩
    _ ≤ B / Fintype.card (Str P.κ) := by rw [pr_unif_mem]; gcongr; exact card_image_le.trans few
    _ = B / 2 ^ P.κ := by simp

/-! ## Hanging the tree below a random cell -/

/-- The run in the detached game does not depend on the coins `r`. Each of its queries notices for at most one `r` that
the tree has been hung below the cell with these coins. -/
theorem pr_hanging_noticed_le (D : P.forest.Test S θ) (height : HasHeight x (j.castSucc, b) t) (isMove : Bool)
    (label bit : Str P.s × Str P.α) :
    ((unif (Str P.κ)).pr fun r => D.algorithm.run (answer (overwrite x (j, b, isMove, r) (label, bit))) ≠
      D.algorithm.run (answerDetached x (j.succ, .inr label.1) (P.BitsLe (P.next t isMove bit.2)))) ≤ S / 2 ^ P.κ := by
  have hangs (r : Str P.κ) : Hangs x (j.succ, .inr label.1) (P.BitsLe (P.next t isMove bit.2)) (j, b, isMove, r)
      (overwrite x (j, b, isMove, r) (label, bit)) :=
    { others := fun c _ ne => by simp [overwrite, ne]
      leads := by simp [overwrite, child]
      height := fun u => by simp [bitsLe_next, ← height _, IsCorrect, overwrite] }
  rw [← mul_one_div]
  refine pr_output_changes_le D.few (by positivity) fun q _ => pr_le_of_one_string fun r r' noticed noticed' => ?_
  by_contra ne
  exact (spares_one (z := (j, b, isMove, r)) (z' := (j, b, isMove, r')) (by simpa using ne) rfl q).elim
    (mt (hangs r).answer_eq noticed) (mt (hangs r').answer_eq noticed')

/-- **A random child looks detached.** If the parent `b` has the extended height `t`, then its child is within
`(B + S) 2^(-κ)` of a detached top, whose height comes from `t` and an independent move `m`. -/
theorem child_looks_detached (few : #{c ∈ U | c.1 = j} ≤ B) (height : ∀ y, HasHeight (patch U x₀ y) (j.castSucc, b) t)
    (isMove : Bool) (D : Str P.s → P.forest.Test S θ) :
    Close (P.guessing B S) (verdict (outside U x₀) D (randomChild j b isMove))
      ((unif (Str P.α)).bind fun m => detached (outside U x₀) D j (P.next t isMove m)) := by
  -- Draw the child's cell again, and use the same new values for the detached top.
  let μ := (outside U x₀).prod (unif ((Str P.s × Str P.α) × Str P.s × Str P.α))
  let real (r : Str P.κ) (x : P.forest.Config) : F2 := (D (childString x j b isMove r)).algorithm.run (answer x)
  let hybrid : Law F2 := μ.bind fun (x, v) => law fun r => real r (overwrite x (j, b, isMove, r) v)
  have from_real : Close (B / 2 ^ P.κ) (verdict (outside U x₀) D (randomChild j b isMove)) hybrid := by
    have same (r) (new : (j, b, isMove, r) ∉ U) :
        (outside U x₀).map (real r) = μ.map fun (x, v) => real r (overwrite x (j, b, isMove, r) v) :=
      congrArg (·.map (real r)) (outside_bind_overwrite (z := (j, b, isMove, r)) (by simpa [Fixed] using new) x₀).symm
    convert (Close.of_bad (unif (Str P.κ)) same).mono (pr_coins_fixed_le few b isMove) using 1
    exacts [(outside U x₀).bind_comm _ fun x r => .pure (real r x), μ.bind_comm _ _]
  have to_detached : Close (S / 2 ^ P.κ) hybrid (μ.bind fun (x, label, bit) => law fun _ : Str P.κ =>
      (D label.1).algorithm.run (answerDetached x (j.succ, .inr label.1) (P.BitsLe (P.next t isMove bit.2)))) := by
    refine Close.bind_support μ fun (x, label, bit) possible => (close_map_map _ _ _).mono ?_
    obtain ⟨y, rfl⟩ : ∃ y, patch U x₀ y = x := mem_support_law.1 (Law.mem_support_prod.1 possible).1
    have string (r) : childString (overwrite (patch U x₀ y) (j, b, isMove, r) (label, bit)) j b isMove r = label.1 := by
      simp [childString_eq, overwrite]
    simpa only [real, string] using pr_hanging_noticed_le (D label.1) (height y) isMove label bit
  rw [guessing, add_div]
  convert from_real.trans to_detached using 1
  ext φ
  simp [μ, detached, Law.ex_prod, ex_unif_pair, (unif (Str P.α)).ex_comm (outside U x₀),
    (unif (Str P.α)).ex_comm (unif (Str P.s))]

/-- In particular, a fresh string looks like a detached top with the height of its root. -/
theorem fresh_looks_detached (few : #{c ∈ U | c.1 = j} ≤ B) (t : ℕ) (D : Str P.s → P.forest.Test S θ) :
    Close (P.guessing B S) (verdict (outside U x₀) D (randomChild j (P.rootAt t) false))
      (detached (outside U x₀) D j t) := by
  simpa [next] using child_looks_detached (x₀ := x₀) few (fun _ => hasHeight_root _ _ t) false D

/-! ## A high top -/

/-- A uniform string is rarely the parent or the child of a fixed cell. -/
theorem pr_mem_endpoints_le (sparse : P.forest.Sparse 1 σ) (U : Finset P.forest.Cell) (x₀ : P.forest.Config)
    (j : Fin P.T) : ((unif (Str P.s)).pr fun Y => (j.succ, .inr Y) ∈ endpoints U x₀) ≤ 2 * #U * σ :=
  let c : P.forest.Cell := (j, P.rootAt 0, false, 0)
  calc _ = (unif (P.forest.Value c)).pr fun v => P.forest.childOf c v ∈ endpoints U x₀ := (pr_unif_fst _).symm
    _ ≤ #(endpoints U x₀) * sparse.weight c := sparse.pr_mem c _
    _ ≤ 2 * #U * σ := mul_le_mul (mod_cast card_endpoints_le U x₀) (sparse.weight_le le_rfl trivial)
        (sparse.weight_nonneg c) (by positivity)

/-- A detached top of height at least `R - 1` looks like a uniform string, which is dead. -/
theorem high_tree_looks_dead (sparse : P.forest.Sparse 1 σ) (few : #U ≤ B) (high : P.R - 1 ≤ t)
    (D : Str P.s → P.forest.Test S θ) :
    Close (P.dropping S θ + colliding B σ) (detached (outside U x₀) D j t)
      (verdict (outside U x₀) D fun _ => unif (Str P.s)) := by
  have nonneg := sparse.nonneg
  have each (Y) (unrevealed : (j.succ, .inr Y) ∉ endpoints U x₀) := (close_map_map _ _ _).mono <|
    high_top_goes_unnoticed (φ := P.BitsLe t) sparse (fun _ => trivial) (by simp) unrevealed
      (fun _ low => (Nat.mul_le_mul_left P.α high).trans low.2) (D Y)
  convert (Close.bind_of_bad (unif (Str P.s)) (by positivity) each).mono ?_ using 1
  · exact Law.bind_comm _ _ _
  · exact Law.bind_comm _ _ _
  · unfold dropping colliding
    linarith [pr_mem_endpoints_le sparse U x₀ j, mul_le_mul_of_nonneg_right (Nat.cast_le.2 few : (#U : ℝ) ≤ B) nonneg]

end WalkingOut.Oracle.Shape
