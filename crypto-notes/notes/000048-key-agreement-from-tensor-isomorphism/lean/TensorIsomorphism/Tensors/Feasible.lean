import TensorIsomorphism.Tensors.Ladder

/-! # The ladder of tensors and its preimage samplers take polynomial time -/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix Schedule

/-! ## The moves -/

section Moves
variable {α : Type} {F : α → GF} {k m n : α → ℕ}

@[ptime] theorem ptime_addRow {e : α → Tree} {M : ∀ a, Mat (F a) (m a) (n a)} {r : ∀ a, Fin (n a) → F a}
    (hM : PTime e M) (hr : PTime e r) : PTime e fun a => addRow (M a) (r a) :=
  .matrixOf (.finSnoc hM.rows hr)

variable [Coded α] (hF : PTime enc F) (hk : PTime enc k) (hm : PTime enc m) (hn : PTime enc n)
include hF hm hn

theorem matrix_slices : Slices F fun a => Mat (F a) (m a) (n a) :=
  ⟨hF, by polytime, by polytime, by polytime, by polytime, inferInstance, by polytime⟩

include hk

theorem drop_feasible :
    Move.Feasible (fun a => (drop : ListMove (F a) (k a) (Mat (F a) (m a) (n a)) _ _)) fun _ => 0 := by
  refine (matrix_slices hF hm hn).feasible_of_lift (matrix_slices hF ?_ ?_) hk hk (fun a => drop_lifts (n := n a))
    (fun _ M w => drop.correct M w ()) ?_ ?_ ?_ ?_
  all_goals (try dsimp +instances only [drop]); polytime

theorem row_feasible :
    Move.Feasible (fun a => (row : ListMove (F a) (k a) (Mat (F a) (m a) (n a)) _ _)) fun a => 1 / (F a).q ^ k a :=
  Grow.feasible (fun _ => splitRow) (matrix_slices hF hm hn) (matrix_slices hF hm.succ hn) hk hn
    (by simp only [splitRow_apply]; polytime)
    (ptime_addRow PTime.var.fst PTime.var.snd)

theorem col_feasible :
    Move.Feasible (fun a => (col : ListMove (F a) (k a) (Mat (F a) (m a) (n a)) _ _)) fun a => 1 / (F a).q ^ k a :=
  Grow.feasible (fun _ => splitColumn) (matrix_slices hF hm hn) (matrix_slices hF hm hn.succ) hk hm
    (by simp only [splitColumn_apply]; polytime)
    (.congr (f := fun p : Σ a, Mat (F a) (m a) (n a) × (Fin (m a) → F a) => addColumn p.2.1 p.2.2)
      (by polytime) fun _ => rfl)

end Moves

/-! ## The ladder -/

variable {α : Type} [Coded α] {F : α → GF} {n : α → ℕ} (hF : PTime enc F) (hn : PTime enc n)
include hn

theorem ptime_tensorFormat {j : α → ℕ} (hj : PTime enc j) : (PTime enc fun a => (tensorFormat (F a) (n a) (j a)).n₁) ∧
    (PTime enc fun a => (tensorFormat (F a) (n a) (j a)).n₂) ∧
      PTime enc fun a => (tensorFormat (F a) (n a) (j a)).n₃ := by
  have closed (F n j) :
      tensorFormat F n j = if n = 0 then ⟨0, 0, min j 1⟩ else formatAt n ((j + n - 1) % (n ^ 2 + n)) := by
    split_ifs with zero
    exacts [zero ▸ format_of_zero F j, format_eq F (by omega) j]
  simp only [closed, formatAt, apply_ite Format.n₁, apply_ite Format.n₂, apply_ite Format.n₃]
  refine ⟨?_, ?_, ?_⟩ <;> polytime

include hF

/-- The distances `ζ` add up over the moves of a level, and only Row or Col contributes. -/
theorem tensorStep_feasible {f : α → Format} (h₁ : PTime enc fun a => (f a).n₁) (h₂ : PTime enc fun a => (f a).n₂)
    (h₃ : PTime enc fun a => (f a).n₃) :
    Move.Feasible (fun a => (tensorStep (F a) (n a) (f a)).2) fun a => 1 / (F a).q ^ (f a).n₁ := by
  have rows : PTime enc fun a => (f a).n₂ - (f a).n₁ := by polytime
  have columns : PTime enc fun a => (f a).n₃ - 1 := by polytime
  have cutting := cut_feasible (matrix_slices hF h₂ h₃) h₁
  have adding := (row_feasible hF h₁ h₂ h₃).andThen (cut_feasible (matrix_slices hF h₂.succ h₃) (by polytime))
  have dropping := (drop_feasible hF h₁ h₂ h₃).andThen ((col_feasible hF h₁ rows columns).andThen
    (cut_feasible (matrix_slices hF rows columns.succ) (by polytime)))
  exact .ite (Y := fun a f => Tensor (F a) f) (V := fun a f => Fin f.n₁ → F a) (by polytime)
    (cutting.mono fun a => ((F a).inv_pow_pos _).le)
    (.ite (Y := fun a f => Tensor (F a) f) (V := fun a f => Fin f.n₁ → F a) (by polytime) (adding.mono (by simp))
      (dropping.mono (by simp)))

theorem tensorLadder_moves :
    Move.Feasible (fun l : α × ℕ => (tensorStep (F l.1) (n l.1) (tensorFormat (F l.1) (n l.1) l.2)).2)
      fun l => 1 / (F l.1).q ^ (tensorFormat (F l.1) (n l.1) l.2).n₁ :=
  have hn' : PTime enc fun l : α × ℕ => n l.1 := hn.pull _ PTree.self.fst
  have ⟨h₁, h₂, h₃⟩ := ptime_tensorFormat (F := fun l : α × ℕ => F l.1) hn' PTime.self.snd
  tensorStep_feasible (hF.pull _ PTree.self.fst) hn' h₁ h₂ h₃

theorem tensorLadder_efficient : Ladder.IsEfficient fun a => tensorLadder (F a) (n a) := by
  have top : NearlySamplable fun a =>
      law fun M : Fin (n a) → Mat (F a) (n a) (n a) => (M, (unitVector 0 : Fin (n a) → F a)) := by
    efficiently
  have hF' : PTime enc fun l : α × ℕ => F l.1 := hF.pull _ PTree.self.fst
  have ⟨h₁, h₂, h₃⟩ := ptime_tensorFormat (F := fun l : α × ℕ => F l.1) (hn.pull Prod.fst PTree.self.fst) PTime.self.snd
  refine ⟨?_, top, ?_, (matrix_slices hF' h₂ h₃).written.arrow (.fin h₁), ?_, ?_, ?_, ?_, ?_,
    (tensorLadder_moves hF hn).toIsEfficient, ?_⟩
  all_goals dsimp +instances only [tensorLadder]; efficiently

end TensorIsomorphism
