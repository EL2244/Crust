import ThreeQueryLCC.Statements
import ThreeQueryLCC.Correctors.Odd

/-! # Theorem 1.2

With three queries, the exponent `1 - 2 / (q - 1)` of Theorem 8.3 is zero. -/

namespace ThreeQueryLCC

/-- **Theorem 1.2.** -/
theorem threeQueryBound : ThreeQueryBound := by
  obtain ⟨K, bound⟩ := (Correctors.smoothBound_odd le_rfl).bits_le (by norm_num) (by norm_num) (by norm_num)
  exact ⟨K, fun A _ _ _ n ρ C hn hρ hρ1 lcc => (bound A n ρ _ C hn hρ hρ1 le_rfl lcc).trans_eq (by norm_num)⟩

end ThreeQueryLCC
