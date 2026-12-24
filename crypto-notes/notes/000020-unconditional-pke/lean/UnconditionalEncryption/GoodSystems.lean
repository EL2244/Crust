import UnconditionalEncryption.Puzzles
import UnconditionalEncryption.GoodSystems.RandomTests

/-!
# Good puzzle systems exist (Section 11.3)

Choose all positions and vectors at random. Both properties of a good system follow from tests on single blocks, and with
enough blocks every test is passed in many of them.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset

/-- The sum of `ξ(λ)` over one block does not depend on the positions. -/
theorem PuzzleSystem.sum_stringParity {H L : ℕ} (S : PuzzleSystem H L) (l : S.Puzzle → Str (L + 1)) (j : Fin S.blocks) :
    ∑ i, S.stringParity l (j, i) = ∑ a, l a ⬝ᵥ S.vec a j := by
  unfold stringParity
  rw [sum_comm]
  simp

/-- There is a test for every parity of the solutions, and one for every position and every parity that involves `H` puzzles. -/
abbrev Test (H L m : ℕ) : Type :=
  {l : Str m → Str (L + 1) // l ≠ 0} ⊕ {l : Str m → Str (L + 1) // H ≤ hammingNorm l} × Fin H

/-- The bit that a test assigns to a block with the positions `x.1` and the vectors `x.2`. -/
def Test.bit {H L m : ℕ} (x : (Str m → Fin H) × (Str m → Str (L + 1))) : Test H L m → F2
  | .inl l => ∑ a, l.1 a ⬝ᵥ x.2 a
  | .inr (l, i) => ∑ a, if x.1 a = i then l.1 a ⬝ᵥ x.2 a else 0

theorem Test.card_le (h L m : ℕ) : Fintype.card (Test (2 ^ h) L m) ≤ 2 ^ ((L + 1) * 2 ^ m + h + 1) := by
  have parities : Fintype.card (Str m → Str (L + 1)) = 2 ^ ((L + 1) * 2 ^ m) := by simp [pow_mul]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_add 2 _ h, mul_two, ← parities]
  exact Nat.add_le_add ((Fintype.card_subtype_le _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)))
    (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _))

/-- **Lemma 11.5.** For `H = 2 ^ h` and `q ≥ (L + 1) μ + log H + 1`, there is a good system with `16 q` blocks. -/
theorem exists_good {h L m q : ℕ} (large : (L + 1) * 2 ^ m + h + 1 ≤ q) :
    ∃ pos vec, (⟨m, 16 * q, pos, vec⟩ : PuzzleSystem (2 ^ h) L).Good := by
  obtain ⟨block, passes⟩ := exists_passing q (fun (t : Test (2 ^ h) L m) x => t.bit x = 1)
    ((Test.card_le h L m).trans (Nat.pow_le_pow_right two_pos large)) <| by
      rintro (l | ⟨l, i⟩)
      · exact le_trans (b := 1 / 2) (by norm_num) ((pr_unif_snd _).trans (pr_parity_eq_one l.2)).ge
      · exact le_pr_parity_at i l.2
  let S : PuzzleSystem (2 ^ h) L := ⟨m, 16 * q, fun a j => (block j).1 a, fun a j => (block j).2 a⟩
  refine ⟨S.pos, S.vec, fun l nonzero zero => ?independence, fun l many => ?weight⟩
  case independence =>
    obtain ⟨j, passed⟩ := card_pos.1 (lt_of_lt_of_le (by omega) (passes (.inl ⟨l, nonzero⟩)))
    have odd : ∑ i, S.stringParity l (j, i) = 1 := (S.sum_stringParity l j).trans (mem_filter.1 passed).2
    exact zero_ne_one ((sum_eq_zero fun i _ => congrFun zero (j, i)).symm.trans odd)
  case weight =>
    have column (i : Fin (2 ^ h)) : q ≤ #{j : Fin (16 * q) | S.stringParity l (j, i) ≠ 0} :=
      (passes (.inr (⟨l, many⟩, i))).trans <| card_le_card fun j passed =>
        mem_filter.2 ⟨mem_univ j, ne_of_eq_of_ne (mem_filter.1 passed).2 one_ne_zero⟩
    calc 16 * q * 2 ^ h = 16 * ∑ _i : Fin (2 ^ h), q := by simp; ring
      _ ≤ 16 * ∑ i, #{j : Fin (16 * q) | S.stringParity l (j, i) ≠ 0} :=
          Nat.mul_le_mul_left _ (sum_le_sum fun i _ => column i)
      _ = 16 * hammingNorm (S.stringParity l) := by
          simp only [hammingNorm, card_filter]
          rw [Fintype.sum_prod_type_right]

/-- Good systems exist with the parameters (11.2), for any number `2 ^ m` of puzzles. -/
theorem exists_good_standard (h m : ℕ) :
    ∃ pos vec, (⟨m, 2 ^ (12 + h + m), pos, vec⟩ : PuzzleSystem (2 ^ h) (13 * h + 65)).Good := by
  rw [show 2 ^ (12 + h + m) = 16 * (256 * 2 ^ h * 2 ^ m) by ring]
  refine exists_good ?_
  have small : h < 2 ^ h := Nat.lt_two_pow_self
  calc (13 * h + 65 + 1) * 2 ^ m + h + 1 = (13 * h + 66) * 2 ^ m + (h + 1) * 1 := by ring
    _ ≤ (13 * h + 66) * 2 ^ m + (h + 1) * 2 ^ m := by gcongr; exact Nat.one_le_two_pow
    _ = (14 * h + 67) * 2 ^ m := by ring
    _ ≤ 256 * 2 ^ h * 2 ^ m := Nat.mul_le_mul_right _ (by omega)

/-- So the protocol exists for every `H = 2 ^ h`. -/
theorem Protocol.exists_isStandard (h : ℕ) : ∃ P : Protocol, P.IsStandard h := by
  obtain ⟨pos, vec, outer⟩ := exists_good_standard h (3 * h + 11)
  obtain ⟨pos', vec', inner⟩ := exists_good_standard h (8 * h + 34)
  exact ⟨⟨_, _, ⟨_, _, pos, vec⟩, ⟨_, _, pos', vec'⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, outer, inner⟩

end UnconditionalEncryption
