import RankBarrier.Circuits.Building
import RankBarrier.Programs.Algebra

/-!
# Circuits simulate branching programs

Multiply the layers from right to left. Each step applies a matrix of at most `w²` linear forms to a column that has already
been computed, and so takes `O(n w²)` gates.
-/

namespace RankBarrier

open MvPolynomial

variable {F α : Type} [Field F] {n d : ℕ}

/-- Any `w` entries of a column that has a program of width `w` take `6 n w²` gates for each layer. -/
theorem IsProgram.derives {w : ℕ} {T : Matrix α Unit (MvPolynomial (Fin n) F)} (h : IsProgram w d T) (hn : 1 ≤ n)
    (hw : 1 ≤ w) (I : Finset α) (few : I.card ≤ w) :
    Derives F (d * (w * (6 * n * w))) (Set.range fun i => (1, X i)) ((fun i => (d, T i ())) '' I) := by
  induction h with
  | layer hM =>
    refine (Derives.image fun i _ => .linear (hM i ())).mono ?_
    rw [Fintype.card_fin, one_mul]
    exact Nat.mul_le_mul few (by nlinarith)
  | @cons _ ι _ e M T card hM _ ih =>
    rw [add_one_mul]
    refine (ih .univ card).andThen ((Derives.image fun i _ => ?_).mono (Nat.mul_le_mul_right _ few))
    refine (Derives.sum (s := n * 2 + 2) (f := fun k => M i k * T k ()) fun k _ => ?_).mono ?_
    · refine Derives.mul (s := n * 2 + 1) (s' := 0) (t := 1) (t' := e) ?_ (.of_mem ?_) (add_comm 1 e)
      · exact ((Derives.linear (hM i k)).mono (by rw [Fintype.card_fin])).inputs Set.subset_union_left
      · exact .inr ⟨k, Finset.mem_univ k, rfl⟩
    · rw [Finset.card_univ]
      nlinarith

variable {w : ℝ} {f : MvPolynomial (Fin n) F}

/-- **A program with `d` layers and width `w` has a homogeneous circuit of size `6 n d w²`.** -/
theorem HasProgram.hasHomogeneousCircuit (h : HasProgram d w f) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    HasHomogeneousCircuit (6 * n * d * w ^ 2) f := by
  obtain ⟨k, pos, le, program⟩ := h.exists_isProgram hd
  refine ((program.derives hn pos .univ pos).outputs (S'' := {(d, f)}) (by simp)).hasHomogeneousCircuit ?_
  calc _ = 6 * n * d * (k : ℝ) ^ 2 := by push_cast; ring
    _ ≤ _ := by gcongr

theorem HasProgram.hasCircuit (h : HasProgram d w f) (hn : 1 ≤ n) (hd : 1 ≤ d) : HasCircuit (6 * n * d * w ^ 2) f :=
  (h.hasHomogeneousCircuit hn hd).hasCircuit

end RankBarrier
