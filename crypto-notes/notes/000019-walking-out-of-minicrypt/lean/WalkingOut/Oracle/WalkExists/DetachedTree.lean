import WalkingOut.Oracle.Forest.Heights

/-!
# A detached tree (Section 10.4)

We compare the last string that a distinguisher receives with the top of a separate tree. Since every label has
children, that tree is already there: it is enough to make one more label `Y` a root.

Now hang the tree below a cell `z`, in place of that cell's child. This changes the answer to a given query for at most
one `z` of each clock.
-/

namespace WalkingOut.Oracle.Forest
variable {W : Forest} {Λ : W.Label → ℕ → Prop} {x x' : W.Config} {h Y : W.Label} {t : ℕ} {z z' : W.Cell} {φ : ℕ → Prop}

/-- The roots, and the label `Y`, which has height at most `t` if `φ t` holds. -/
def withTop (Y : W.Label) (φ : ℕ → Prop) (h : W.Label) (t : ℕ) : Prop := W.root h t ∨ h = Y ∧ φ t

/-- The answers in the detached game. -/
def answerDetached (x : W.Config) (Y : W.Label) (φ : ℕ → Prop) : W.Query → W.Answer :=
  answerWith (HeightVia (withTop Y φ) (fun _ => True) x) x

/-- The configuration `x'` is `x` with the detached tree hung below the cell `z`, where its top gets the heights `φ`. -/
structure Hangs (x : W.Config) (Y : W.Label) (φ : ℕ → Prop) (z : W.Cell) (x' : W.Config) : Prop where
  others : ∀ c b, c ≠ z → x' (c, b) = x (c, b)
  leads : child x' z = Y
  height : ∀ t, φ t ↔ IsCorrect x' z ∧ HeightLe x (W.parent z) (t + W.drop z)

/-- The height of a label does not depend on a cell that leads from it. -/
theorem HeightLe.parent_congr (path : HeightLe x (W.parent z) t) (others : ∀ c b, c ≠ z → x' (c, b) = x (c, b)) :
    HeightLe x' (W.parent z) t :=
  path.of_earlier fun c b earlier => others c b (by rintro rfl; exact earlier.false)

/-- The new heights are those of the detached game without the cell `z`. -/
theorem Hangs.heightLe_iff (hangs : Hangs x Y φ z x') : HeightLe x' h t ↔ HeightVia (withTop Y φ) (· ≠ z) x h t := by
  obtain ⟨others, rfl, height⟩ := hangs
  refine ⟨fun path => ?_, fun path => ?_⟩
  · induction path with
    | base root low => exact .base (.inl root) low
    | @step c t _ path correct ih =>
      obtain rfl | ne := eq_or_ne c z
      · have above := HeightLe.parent_congr path fun c b ne => (others c b ne).symm
        exact .base (.inr ⟨rfl, (height t).2 ⟨correct, above⟩⟩) le_rfl
      · exact .step' ne (child_congr (others c _ ne)).symm ih ((isCorrect_congr (others c _ ne)).1 correct)
  · refine path.congr ?_ fun c _ ne _ _ correct =>
      ⟨trivial, child_congr (others c _ ne), (isCorrect_congr (others c _ ne)).2 correct⟩
    rintro h t (root | ⟨rfl, top⟩)
    · exact .base root le_rfl
    · obtain ⟨correct, above⟩ := (height t).1 top
      exact .step trivial (above.parent_congr others) correct

/-- A path uses at most one cell of each clock. -/
theorem HeightVia.avoids_one (path : HeightVia Λ (fun _ => True) x h t) (ne : z ≠ z')
    (clocks : W.clock (W.parent z) = W.clock (W.parent z')) :
    HeightVia Λ (· ≠ z) x h t ∨ HeightVia Λ (· ≠ z') x h t := by
  induction path with
  | base start low => exact .inl (.base start low)
  | @step c t _ path correct ih =>
    have avoids {d} (ne : c ≠ d) (clocks : W.clock (W.parent c) = W.clock (W.parent d)) :
        HeightVia Λ (· ≠ d) x (child x c) t :=
      .step ne (path.congr (fun _ _ start => .base start le_rfl)
        fun _ _ _ earlier _ correct => ⟨by rintro rfl; omega, rfl, correct⟩) correct
    obtain rfl | not_first := eq_or_ne c z
    · exact .inr (avoids ne clocks)
    obtain rfl | not_second := eq_or_ne c z'
    · exact .inl (avoids not_first clocks.symm)
    exact ih.imp (.step not_first · correct) (.step not_second · correct)

/-- The answer to the query in the detached game does not depend on the cell `z`. -/
def Spares (x : W.Config) (Y : W.Label) (φ : ℕ → Prop) (z : W.Cell) : W.Query → Prop
  | .inl c => c ≠ z
  | .inr (h, _) => ∀ t, HeightVia (withTop Y φ) (fun _ => True) x h t → HeightVia (withTop Y φ) (· ≠ z) x h t

theorem Hangs.answer_eq (hangs : Hangs x Y φ z x') : ∀ {q}, Spares x Y φ z q → answer x' q = answerDetached x Y φ q
  | .inl c, spares => Prod.ext (child_congr (hangs.others c _ spares)) rfl
  | .inr (h, θ), spares => by
    have same (t : ℕ) : HeightLe x' h t ↔ HeightVia (withTop Y φ) (fun _ => True) x h t :=
      hangs.heightLe_iff.trans ⟨(·.imp (fun _ _ => id) fun _ _ => trivial), spares t⟩
    simp only [answer, answerDetached, answerWith, same]

/-- **A query depends on at most one cell of each clock.** For a Height query, these are the cells of a path that gives
the label its least height. -/
theorem spares_one (ne : z ≠ z') (clocks : W.clock (W.parent z) = W.clock (W.parent z')) (q : W.Query) :
    Spares x Y φ z q ∨ Spares x Y φ z' q := by
  classical
  obtain c | ⟨h, θ⟩ := q
  · exact (ne.ne_or_ne c).imp Ne.symm Ne.symm
  by_cases alive : ∃ t, HeightVia (withTop Y φ) (fun _ => True) x h t
  · refine ((Nat.find_spec alive).avoids_one ne clocks).imp ?_ ?_ <;>
      exact fun lowest t path => lowest.mono (Nat.find_min' alive path)
  · exact .inl fun t path => (alive ⟨t, path⟩).elim

end WalkingOut.Oracle.Forest
