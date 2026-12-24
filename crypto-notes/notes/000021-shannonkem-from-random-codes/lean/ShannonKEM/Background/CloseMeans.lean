import ShannonKEM.GeneralForm.Decoding
import ShannonKEM.SquareRootBound.Trial.OneInstance
import ShannonKEM.Background.CloseNumbers
import ShannonKEM.Background.KeepTactic
/-! Rules for bounding the difference between two probabilities. Two games that agree unless a bad
event happens differ by at most the indicator of that event, and such bounds pass to means. -/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {α : Type}
theorem Near.le {x y z z' : ℚ} (h : Near x y z) (l : z ≤ z') : Near x y z' := ⟨Rat.le_trans h.1 l, Rat.le_trans h.2 l⟩
/-- Functions that differ by at most `b` everywhere have means that differ by at most `b`. -/
theorem near_const [Finite α] [Nonempty α] {f g : α → ℚ} {b : ℚ} (h : ∀ a, Near (f a) (g a) b) : Near (avg f) (avg g) b := avg_const (α := α) b ▸ near_avg h
/-- Two events that agree unless `r` happens have indicators that differ by at most that of `r`. -/
theorem near_ind {p q r : Prop} (h : ¬ r → (p ↔ q)) : Near (ind p) (ind q) (ind r) := by
  by_cases c : r
  · have := ind_01 p; have := ind_01 q; rw [ind_pos c]; constructor <;> lin
  · rw [ind_congr (h c), ind_neg c]; exact ⟨le_of_eq Rat.sub_self, le_of_eq Rat.sub_self⟩
end ShannonKEM
