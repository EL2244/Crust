import RingLPN.Ring.Ideals
import RingLPN.Ring.Parity

/-! # At least a quarter of the ring are units (Section 7) -/

noncomputable section
namespace RingLPN.Cyclic
open Complexity Finset

/-- In a finite ring, an element that annihilates no minimal ideal is a unit. -/
theorem isUnit_of_factors {S : Type} [CommRing S] [Finite S] {a : S} (h : ∀ A : Ideal S, IsAtom A → a ∉ A.annihilator) :
    IsUnit a := by
  refine isUnit_iff_mem_nonZeroDivisors_of_finite.2 (mem_nonZeroDivisors_iff_left.2 fun x zero => ?_)
  refine Ideal.span_singleton_eq_bot.1 ((eq_bot_or_exists_atom_le _).resolve_right fun ⟨A, atom, le⟩ => h A atom ?_)
  exact Submodule.annihilator_mono le ((Submodule.mem_annihilator_span_singleton x a).2 zero)

variable {n : ℕ} [NeZero n] [Fact n.Prime] (odd : Odd n)
include odd

/-- There are at most `n / log n` factors of even weight, and a uniform element vanishes in each with probability below
`1 / n`. -/
theorem pr_vanishes_in_factor_le : ((unif (R n)).pr fun a => ∃ A ∈ evenFactors n, a ∈ A.annihilator) ≤ 1 / 2 := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have few : #(evenFactors n) * 2 ≤ n := (card_evenFactors_mul_le odd).trans' <|
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_pos one_lt_two (Fact.out : n.Prime).two_le))
  refine (Law.pr_exists_mem_le_card_mul _ _ (p := 1 / n) fun A factor => ?_).trans ?_
  · obtain ⟨atom, even⟩ := mem_evenFactors.1 factor
    obtain ⟨x, mem, nonzero⟩ := A.ne_bot_iff.1 atom.ne_bot
    refine (Law.pr_mono _ fun a kills => Submodule.mem_annihilator.1 kills x mem).trans <|
      (pr_eq_zero_le (· * x) (fun _ _ => add_mul ..) fun _ => Ideal.mem_span_singleton'.1).trans ?_
    exact one_div_le_one_div_of_le pos <| mod_cast lt_two_pow_leastDim.le.trans <|
      Nat.pow_le_pow_right two_pos (leastDim_le odd (even x mem) nonzero)
  · rw [mul_one_div, div_le_div_iff₀ pos two_pos, one_mul]
    exact mod_cast few

/-- An element of odd weight that vanishes in no factor of even weight is a unit. -/
theorem quarter_le_pr_isUnit : 1 / 4 ≤ (unif (R n)).pr IsUnit := by
  have half : ((unif (R n)).pr fun a => ¬ ∃ A ∈ evenFactors n, a ∈ A.annihilator) ≤ (withParity n 1).pr IsUnit := by
    rw [withParity_eq_law (R.parity_Φ odd), pr_law]
    refine Law.pr_mono _ fun a good => isUnit_of_factors fun A atom kills => ?_
    rw [Submodule.mem_annihilator] at kills
    have even : IsEven A := fun x mem => by simpa [R.parity_Φ odd] using congrArg R.parity (kills x mem)
    exact good ⟨A, mem_evenFactors.2 ⟨atom, even⟩, Submodule.mem_annihilator.2 fun x mem => by
      simpa [add_mul, mul_comm Φ x, R.mul_Φ, even x mem] using kills x mem⟩
  rw [Law.pr_not, withParity, Law.pr_cond (by rw [pr_parity]; norm_num), pr_parity] at half
  linarith [pr_vanishes_in_factor_le odd, (unif (R n)).pr_mono fun a (h : a.parity = 1 ∧ IsUnit a) => h.2]

end RingLPN.Cyclic
