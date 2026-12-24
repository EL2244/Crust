import Mathlib
/-! When vectors act on a set, those that fix a point form a linear code, whose cosets correspond to the points of the
orbit. A code with few cosets has a small set of check positions. For a prime `p` these are a basis modulo the code. For
any other modulus the same count works with the least prime factor of `p`. -/
namespace Choiceless
open Finset

section
variable {W Γ X : Type} [AddCommGroup W] [Group Γ] [MulAction Γ X] (γ : AddChar W Γ) (x : X)

/-- The vectors that fix `x`. -/
def fixing : AddSubgroup W := ((MulAction.stabilizer Γ x).comap γ.toMonoidHom).toAddSubgroup'

theorem index_fixing : (fixing γ x).index = (Set.range fun a => γ a • x).ncard :=
  let := MulAction.compHom X γ.toMonoidHom
  MulAction.index_stabilizer (Multiplicative W) x

end

variable {p : ℕ} [NeZero p] {ι : Type} [Finite ι]

/-- Enlarging a code divides the number of its cosets by a divisor of a power of `p`. -/
private theorem minFac_mul_index_le {W W' : AddSubgroup (ι → ZMod p)} (lt : W < W') :
    p.minFac * W'.index ≤ W.index := by
  have divides : W.relIndex W' ∣ p ^ Nat.card ι := by
    simpa [Nat.card_fun] using (W.relIndex_dvd_index_of_le lt.le).trans W.index_dvd_card
  obtain ⟨q, prime, factor⟩ := Nat.exists_prime_and_dvd (AddSubgroup.relIndex_eq_one.not.2 lt.not_ge)
  rw [← AddSubgroup.relIndex_mul_index lt.le]
  gcongr
  exact (Nat.minFac_le_of_dvd prime.two_le (prime.dvd_of_dvd_pow (factor.trans divides))).trans
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos divides (NeZero.pos _)) factor)

/-- Among the positions `E` there are logarithmically many *check positions* `B`: the unit vector at any position of `E`
can be completed to a codeword by changing it on `B`. They are chosen greedily. -/
theorem exists_check_positions [DecidableEq ι] (W : AddSubgroup (ι → ZMod p)) (E : Finset ι) :
    ∃ B ⊆ E, p.minFac ^ B.card ≤ W.index ∧ ∀ f ∈ E, ∃ a ∈ W, ∀ g ∉ B, a g = if g = f then 1 else 0 := by
  induction E using Finset.induction_on generalizing W with
  | empty => exact ⟨∅, Subset.rfl, Nat.pos_of_ne_zero W.index_ne_zero_of_finite, by simp⟩
  | insert f E new ih =>
    simp only [forall_mem_insert]
    by_cases hf : Pi.single f 1 ∈ W
    · obtain ⟨B, sub, size, complete⟩ := ih W
      exact ⟨B, sub.trans (subset_insert _ _), size, ⟨_, hf, fun g _ => Pi.single_apply ..⟩, complete⟩
    -- Otherwise `f` is a check position, and we add its unit vector to the code.
    obtain ⟨B, sub, size, complete⟩ := ih (W ⊔ .zmultiples (Pi.single f 1))
    refine ⟨insert f B, insert_subset_insert f sub, ?_, ⟨0, W.zero_mem, by simp +contextual⟩, fun e he => ?_⟩
    · grw [card_insert_of_notMem fun h => new (sub h), pow_succ', size]
      exact minFac_mul_index_le (by simpa using hf)
    · obtain ⟨_, mem, agrees⟩ := complete e he
      obtain ⟨a, ha, _, ⟨k, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 mem
      refine ⟨a, ha, fun g hg => ?_⟩
      rw [mem_insert, not_or] at hg
      simpa [hg.1] using agrees g hg.2

end Choiceless
