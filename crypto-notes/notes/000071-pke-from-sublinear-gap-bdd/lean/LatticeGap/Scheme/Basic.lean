import LatticeGap.Definitions.Scheme
/-! # Two small facts about the scheme -/
namespace LatticeGap

theorem width_nonneg (n q : ℕ) : 0 ≤ width n q := by unfold width; positivity

theorem read_write {n q : ℕ} [NeZero q] (v : Vec n q) : read q (write v) = v :=
  funext fun _ => ZMod.natCast_zmod_val _

end LatticeGap
