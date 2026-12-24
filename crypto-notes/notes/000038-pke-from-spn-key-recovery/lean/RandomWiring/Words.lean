import RandomWiring.Definitions.Basic
import Shared.Complexity.Bits.Basic

/-! # Elementary facts about words -/

namespace RandomWiring
open Complexity Cryptography

variable {F : Type} [Words F]

instance Words.linearBits : LinearBits F where
  inj _ _ same := toBits.injective same
  bit_add i x y := congrFun (map_add toBits x y) i
  surj := toBits.surjective

@[simp] theorem len_word : len F = width F := by
  show Nat.card (Fin (width F)) = _
  simp

theorem card_word : Fintype.card F = 2 ^ width F := by rw [card_eq_two_pow_len, len_word]

theorem width_pos : 0 < width F := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  have two : 1 < Fintype.card F := Fintype.one_lt_card
  simp [card_word, zero] at two

instance Words.charP : CharP F 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by rw [← one_add_one_eq_two, LinearBits.add_self])

end RandomWiring
