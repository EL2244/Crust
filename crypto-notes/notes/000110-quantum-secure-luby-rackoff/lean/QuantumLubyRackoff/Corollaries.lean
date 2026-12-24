import QuantumLubyRackoff.FiveRounds
import QuantumLubyRackoff.FourRounds
import QuantumLubyRackoff.Corollaries.Networks
import QuantumLubyRackoff.Examples

/-! # Other round functions and more rounds (Corollaries 13.2 and 13.3) -/

namespace QuantumLubyRackoff

/-- The attacker sees no difference at all between 2q-wise independent round functions and uniform ones. -/
theorem five_rounds_limited_independence : FiveRoundsLimitedIndependence := by
  intro n A f first last inner
  have same := accepts_network_eq A id (f := f) (f' := ![f 0, random, random, random, f 4]) fun
    | 0 | 4 => .inl rfl
    | 1 | 2 | 3 => .inr ⟨inner _ (by decide), rfl⟩
  exact (congrArg (|· - _|) same).trans_le (five_rounds n _ _ first last A)

theorem four_rounds_limited_independence : FourRoundsLimitedIndependence := by
  intro n A f limited
  have same := accepts_network_eq A (false, ·) (f := f) (f' := fun _ => random) fun i => .inr ⟨limited i, rfl⟩
  exact ⟨(congrArg (|· - _|) same).trans_le (four_rounds n A),
    (congrArg (|· - _|) same).trans_le (four_rounds_against_function n A)⟩

/-- The rounds after the fifth are a permutation that is independent of the first five. -/
theorem five_or_more_rounds : FiveOrMoreRounds := by
  intro n r le A
  obtain ⟨rest, split⟩ := network_random_of_le (G := Word n) le
  have five : (fun _ : Fin 5 => random (G := Word n)) = ![random, random, random, random, random] := funext fun
    | 0 | 1 | 2 | 3 | 4 => rfl
  rw [split, five]
  exact five_rounds_surrounded n _ _ xorUniversal_random xorUniversal_random (rest.map (1, ·)) A

end QuantumLubyRackoff
