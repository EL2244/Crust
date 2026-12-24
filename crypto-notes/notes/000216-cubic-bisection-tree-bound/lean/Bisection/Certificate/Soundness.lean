import Bisection.Certificate.Comparison
import Bisection.Certificate.LastStepBounds
import Bisection.Rule.Segments

/-! # What the checks prove

A run starts from the state with no mass. Each check carries the bound on to the next saved state, by one round or along
a segment. The last state gives the probabilities of the colors.

Each file of the program has its proofs beside it in this folder:
* `Kernel` in `Loops`;
* `Packed` in `Digits`, `Masks`, `Moves` and `Entries`;
* `Weights` in `WeightBounds`;
* `WeightTables` and `Tables` in `Values` and `TableBounds`;
* `Program` in `RoundBounds` and `Comparison`;
* `LastStep` in `LastStepBounds`. -/

noncomputable section

open Finset MeasureTheory

namespace Bisection.Certificate

/-- The state is a lower bound for the distribution of the message after `k` rounds, as the color `c` sees it. -/
structure Reaches (c : Bool) (k : ℕ) (P : State) : Prop where
  short : P.length ≤ 11
  isBelow : IsBelow c k P.masses

variable {c : Bool} {k : ℕ} {P Q : State} {s : Stored} {i j : ℕ}

theorem State.length_load (s : Stored) (i : ℕ) : (State.load s i).length ≤ 11 := by
  cases i <;> simp [State.load]

theorem Reaches.mono {k' : ℕ} (h : Reaches c k P) (later : k ≤ k') : Reaches c k' P := ⟨h.short, h.isBelow.mono later⟩

/-- Appendix A starts from these tables. -/
theorem Reaches.nextTails_le (h : Reaches c k P) {m : ℤ} (hm : -5 ≤ m ∧ m ≤ 5) (x z : ℤ) :
    (nth (nextTails c P P) (5 - m).toNat .zero).value x z ≤ (gridP x z).real {t | m ≤ favor c (k + 1) t} :=
  (nextTails_le_nextFrom c P h.short (mem_messages.2 hm) x z).trans (h.isBelow.nextFrom_le m x z)

/-- A check that passes proves the inequality (7.7). -/
theorem leadsTo_of_exceeds {t : ℕ} (check : exceeds (nextTails c P Q) (.load s i) (.load s j) t = true)
    (short : Q.length ≤ 11) (ht : t ≤ 2000000) :
    LeadsTo c P.masses Q.masses (blend (State.load s i).masses (State.load s j).masses (t / 1000000)) := by
  intro m hm x z
  have range := mem_messages.1 hm
  have bound := tail_le_of_exceeds check ht (n := (5 - m).toNat) (by omega) x z
  rw [show (5 - m).toNat + 1 = (6 - m).toNat by omega, State.sum_take, State.sum_take, ← massFrom_blend] at bound
  exact bound.trans (nextTails_le_nextFrom c P short hm x z)

/-- The start. -/
theorem reaches_zero (c : Bool) (s : Stored) : Reaches c 0 (.load s 0) := by
  refine ⟨State.length_load s 0, State.masses_nonneg _, fun m _ x z => ?_⟩
  rw [← State.sum_take, State.load, List.take_nil]
  exact measureReal_nonneg

/-- One round. -/
theorem Reaches.next (h : Reaches c k P) (check : exceeds (nextTails c P P) (.load s 0) (.load s j) 1000000 = true) :
    Reaches c (k + 1) (.load s j) := by
  have leads := leadsTo_of_exceeds check h.short (by omega)
  rw [show ((1000000 : ℕ) : ℝ) / 1000000 = 1 by norm_num, blend_one] at leads
  exact ⟨State.length_load s j, h.isBelow.next leads (State.masses_nonneg _)⟩

theorem advance_le_nextPoint (a₀ a₁ a₂ : ℕ) {t : ℕ} (ht : t ≤ 1000000) :
    (advance a₀ a₁ a₂ t / 1000000 : ℝ) ≤ nextPoint (a₀ / 1000000) (a₁ / 1000000) (a₂ / 1000000) (t / 1000000) := by
  have bound : advance a₀ a₁ a₂ t * 1000000 ^ 2 ≤ (1000000 - t) ^ 2 * a₀ + 2 * t * (1000000 - t) * a₁ + t ^ 2 * a₂ := by
    rw [advance]
    exact Nat.mul_le_of_le_div _ _ _ (Nat.min_le_right ..)
  rw [← Nat.cast_le (α := ℝ)] at bound
  push_cast [Nat.cast_sub ht] at bound
  rw [nextPoint]
  linarith

/-- `n` rounds along a segment. The bound on `a₀`, `a₁` and `a₂` keeps the digits from overflowing. -/
theorem Reaches.segment {a₀ a₁ a₂ n : ℕ} (h : Reaches c k (.load s i))
    (first : exceeds (nextTails c (.load s i) (.load s i)) (.load s i) (.load s j) a₀ = true)
    (mixed : exceeds (nextTails c (.load s i) (.load s j)) (.load s i) (.load s j) a₁ = true)
    (last : exceeds (nextTails c (.load s j) (.load s j)) (.load s i) (.load s j) a₂ = true)
    (arrives : Nat.repeat (advance a₀ a₁ a₂) n 0 = 1000000)
    (small : a₀ ≤ 2000000 ∧ a₁ ≤ 2000000 ∧ a₂ ≤ 2000000 := by decide) : Reaches c (k + n) (.load s j) := by
  have segment : IsSegment c _ _ _ _ _ := ⟨leadsTo_of_exceeds first h.short small.1,
    leadsTo_of_exceeds mixed (State.length_load s j) small.2.1,
    leadsTo_of_exceeds last (State.length_load s j) small.2.2⟩
  have inside : ∀ n, Nat.repeat (advance a₀ a₁ a₂) n 0 ≤ 1000000
    | 0 => Nat.zero_le _
    | n + 1 => by rw [Nat.repeat, advance]; exact Nat.min_le_left ..
  have below := segment.isBelow h.isBelow (State.masses_nonneg _)
    (t := fun n => (Nat.repeat (advance a₀ a₁ a₂) n 0 : ℕ) / 1000000) (by simp [Nat.repeat])
    (fun n => ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), (div_le_one (by norm_num)).2 (mod_cast inside n)⟩)
    (fun n => advance_le_nextPoint a₀ a₁ a₂ (inside n)) n
  rw [arrives, show ((1000000 : ℕ) : ℝ) / 1000000 = 1 by norm_num, blend_one] at below
  exact ⟨State.length_load s j, below⟩

/-- The end: a lower bound for the probability of an increasing event on an edge. -/
theorem Reaches.lastStep_le (h : Reaches c k P) (hk : k ≤ 240) {F : Bool → Bool → Bool} (mono : IsIncreasing F) :
    κ ^ 2 * (lastStep c P F / 2 ^ 80) ≤ (gaussians Site).real
      {Z | F (coloring (idealLabels Z) 241 root = c) (coloring (idealLabels Z) 241 root' = c)} :=
  (lastStep_le_sum c P mono).trans (h.isBelow.sum_le_probability (j := 241) (by omega) mono)

end Bisection.Certificate
