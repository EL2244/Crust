import Shared.Complexity.Machines.Simulation
import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Calculus.Finset

/-! However slowly a computable function grows, and however long it takes to compute, some function below it tends to infinity
and takes polynomial time. -/

namespace Complexity

open Finset

/-- Below every computable, non-decreasing, unbounded `χ` there is a polynomial-time function that tends to infinity. On the
input `n` it runs the machine for `χ` on each `i < n` for `n` steps, and returns the largest value that it has seen. -/
theorem TuringComputable.exists_polyTime_below {χ : ℕ → ℕ} (computable : TuringComputable χ) (mono : Monotone χ)
    (unbounded : ∀ b, ∃ n, b ≤ χ n) :
    ∃ R : ℕ → ℕ, PolyTime R ∧ (∀ n, R n ≤ χ n) ∧ (∀ n, R n ≤ n) ∧ ∀ b, ∃ n₀, ∀ n ≥ n₀, b ≤ R n := by
  obtain ⟨M, T, computes⟩ := computable
  classical
  let seen (n r : ℕ) : Prop := ∃ i < n, ∃ v < n, r < v ∧ M.Outputs (encode i) (encode v) n
  refine ⟨fun n => #{r ∈ range n | seen n r}, PTime.polyTime ?_, fun n => ?_,
    fun n => (card_filter_le _ _).trans (card_range n).le, fun b => ?_⟩
  · have hn : PTime enc fun n : ℕ => n := .self
    refine (hn.finsetRange.finsetFilter (p := seen) ?_).card
    refine PDec.bexLT (p := fun (p : Σ _ : ℕ, ℕ) (i : ℕ) => ∃ v < p.1, p.2 < v ∧ M.Outputs (encode i) (encode v) p.1) hn.weaken ?_
    refine PDec.bexLT (p := fun (p : Σ _ : Σ _ : ℕ, ℕ, ℕ) (v : ℕ) => p.1.2 < v ∧ M.Outputs (encode p.2) (encode v) p.1.1)
      hn.weaken.weaken (.and (by ptime) ?_)
    exact M.pdec_outputs (PTime.encode (by ptime)) (PTime.encode .var) hn.weaken.weaken.weaken
  · refine (card_le_card fun r hr => ?_).trans (card_range (χ n)).le
    obtain ⟨i, hi, v, -, lt, outputs⟩ := (mem_filter.1 hr).2
    obtain rfl : v = χ i := encode_injective (outputs.unique (computes i))
    exact mem_range.2 (lt.trans_le (mono hi.le))
  · obtain ⟨i, hi⟩ := unbounded b
    refine ⟨T i + i + χ i + 1, fun n hn => (card_range b).ge.trans (card_le_card fun r hr => ?_)⟩
    have := mem_range.1 hr
    exact mem_filter.2 ⟨mem_range.2 (by omega), i, by omega, χ i, by omega, by omega, (computes i).mono (by omega)⟩

end Complexity
