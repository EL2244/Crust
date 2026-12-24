import SmallMemory.Attacks.Fits

/-!
# Giving each wanted row a block of its own

Eve places row `i` at position `α i + β` modulo a prime, for uniform `α ≠ 0` and `β`, and cuts the positions into blocks.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover
open Finset

/-- A random way to put the rows `I` into the blocks `J`, each with the places `P`. It is described by a key of `bits` bits,
and two given rows share a block with probability at most `ε`. -/
structure Placement (I J P : Type) (bits : ℕ) (ε : ℝ) where
  Key : Type
  [fintype : Fintype Key]
  fits : Fits Key bits
  keys : Law Key
  place : Key → I ↪ J × P
  rarely_share : ∀ i i', i' ≠ i → (keys.pr fun κ => (place κ i').1 = (place κ i).1) ≤ ε

attribute [instance] Placement.fintype

variable {I J P : Type} {bits : ℕ} {ε : ℝ}

theorem nonempty_placement [Fintype I] [Fintype J] [Fintype P] {b : ℕ} (rows : Fintype.card I ≤ 2 ^ b)
    (places : 2 * 2 ^ b ≤ Fintype.card (J × P)) (short : 2 * (b + 1) ≤ bits) :
    Nonempty (Placement I J P bits (Fintype.card P / 2 ^ b)) := by
  classical
  obtain ⟨p, prime, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ b) b.two_pow_pos.ne'
  have := Fact.mk prime
  obtain ⟨number⟩ : Nonempty (I ↪ ZMod p) := Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; omega)
  obtain ⟨cut⟩ : Nonempty (ZMod p ↪ J × P) := Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; omega)
  let Slope := {α : ZMod p // α ≠ 0}
  have : Nonempty Slope := ⟨1, one_ne_zero⟩
  have slopes : Fintype.card Slope = p - 1 := by simp [Slope]
  let position (κ : Slope × ZMod p) (i : I) : ZMod p := κ.1.1 * number i + κ.2
  refine ⟨{ Key := Slope × ZMod p, keys := unif _, fits := ?_, rarely_share := fun i i' distinct => ?_
            place := fun κ => .trans ⟨position κ, fun i i' e => by simpa [position, κ.1.2] using e⟩ cut }⟩
  · exact ((Fits.of_card_le (a := b + 1) (by omega)).prod (.of_card_le (a := b + 1) (by rw [ZMod.card]; omega))).mono (by omega)
  -- The positions of two rows determine the key.
  have count : #{κ | (cut (position κ i')).1 = (cut (position κ i)).1} ≤ Fintype.card (ZMod p × P) := by
    refine card_le_card_of_injOn (fun κ => (position κ i, (cut (position κ i')).2)) (fun _ _ => mem_univ _) fun κ hκ κ' hκ' e => ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hκ hκ' e
    have second : position κ i' = position κ' i' := cut.injective (Prod.ext (by rw [hκ, hκ', e.1]) e.2)
    have first := e.1
    simp only [position] at first second
    have slope : κ.1.1 = κ'.1.1 :=
      mul_right_cancel₀ (sub_ne_zero.2 (number.injective.ne distinct)) (by linear_combination second - first)
    exact Prod.ext (Subtype.ext slope) (by simpa [slope] using first)
  rw [pr_unif, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity)]
  have := Nat.mul_le_mul count (show 2 ^ b ≤ p - 1 by omega)
  exact_mod_cast this.trans_eq (by simp only [Fintype.card_prod, slopes, ZMod.card]; ring)

/-- A given wanted row is alone in its block at least half of the time. -/
theorem Placement.half_le_pr_alone (pl : Placement I J P bits ε) (others : Finset I) {i : I} (hi : i ∉ others)
    (few : #others * ε ≤ 1 / 2) : 1 / 2 ≤ pl.keys.pr fun κ => ¬∃ i' ∈ others, (pl.place κ i').1 = (pl.place κ i).1 := by
  rw [Law.pr_not]
  linarith [pl.keys.pr_exists_mem_le_card_mul others fun i' hi' => pl.rarely_share i i' fun e => hi (e ▸ hi')]

end SmallMemory.Attacks.Grover
