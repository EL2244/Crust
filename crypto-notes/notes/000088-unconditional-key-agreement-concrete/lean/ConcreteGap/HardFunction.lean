import ConcreteGap.HardFunction.Numbers
import ConcreteGap.HardFunction.Time

/-!
# The lower bounds for the hard function

`hardFunction` follows a chain of 64 look-ups, each linear in the string. It takes polynomial time
(`polyTime_hardFunction`). A circuit whose halves take 64 turns cannot guess the bit at the end of such a chain
(`LinearChain.pr_guess_le`, `pr_chainBit_le`). Given a random cut, every circuit that passes a numerical criterion takes
that many turns (`Criterion.Covers.hardOnAverage`). Each of the four random cuts gives one bound.
-/

namespace ConcreteGap.HardFunction

/-- The bound `4.7 N`, from the length `2⁴⁴` on. -/
theorem hard_from_two_pow_44 (cuts : RandomCuts 0.13 2.48e7) : HardOnAverage hardFunction 4.7 (2 ^ 44) :=
  covers44.hardOnAverage cuts (by norm_num [criterion44])

/-- The bound `4.83 N`, from the length `2⁴⁸` on. -/
theorem hard_from_two_pow_48 (cuts : RandomCuts 0.128 4.9e8) : HardOnAverage hardFunction 4.83 (2 ^ 48) :=
  covers48.hardOnAverage cuts (by norm_num [criterion48])

/-- The bound `5 N`, from the length `2⁶⁵` on. -/
theorem hard_from_two_pow_65 (cuts : RandomCuts 0.1242 5.61e13) : HardOnAverage hardFunction 5 (2 ^ 65) :=
  covers65.hardOnAverage cuts (by norm_num [criterion65])

/-- The bound `5.06 N`, from the length `2⁸⁵` on. -/
theorem hard_from_two_pow_85 (cuts : RandomCuts 0.123 1.04e18) : HardOnAverage hardFunction 5.06 (2 ^ 85) :=
  covers85.hardOnAverage cuts (by norm_num [criterion85])

end ConcreteGap.HardFunction
