import MaxCutOneWay.Reduction.Carries

/-!
# The carries of a sum are unique

The reduction only asks whether some guess of the carries is right. The verifier has to count, so it needs to know that
a sum of zero is seen for exactly one guess.
-/

noncomputable section
namespace MaxCutOneWay.Verifier
open MerklePuzzles Finset

variable {K W d B q : ℕ} [NeZero K]

/-- The guess says that nothing is carried into the first place. -/
abbrev Proper (c : Fin d → Fin K) : Prop := ∀ i : Fin d, (c i).val = carry c i

/-- That part of a guess is never used, so it may be set to zero. -/
theorem exists_proper (c : Fin d → Fin K) : ∃ c' : Fin d → Fin K, Proper c' ∧ carry c' = carry c := by
  have same : carry (fun i : Fin d => if 0 < i.val then c i else 0) = carry c := funext fun i => by
    by_cases inside : 0 < i ∧ i < d
    · simp [carry, inside.1, inside.2]
    · simp only [carry, dite_eq_right inside]
  refine ⟨_, fun i => ?_, same⟩
  rw [same]
  by_cases pos : 0 < i.val <;> simp [carry, pos]

variable (base : 0 < B) (large : K * B ≤ q)
include base large

/-- Each column of the addition determines the next carry. -/
theorem carry_unique {w : Fin K → Bounded W} {c c' : Fin d → Fin K}
    (same : ∑ t, digitVector B q c t (w t) = ∑ t, digitVector B q c' t (w t)) (i : ℕ) (le : i ≤ d) :
    carry c i = carry c' i := by
  have small (c : Fin d → Fin K) (i : ℕ) : B * carry c i < q := by
    have lt : carry c i < K := by unfold carry; split_ifs; exacts [Fin.is_lt _, NeZero.pos K]
    exact (Nat.mul_lt_mul_of_pos_left lt base).trans_le ((mul_comm ..).trans_le large)
  have once (y : ZMod q) : (∑ t : Fin K, if t.val = 0 then y else 0) = y := by simp
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    have column := congrFun same ⟨i, le⟩
    simp only [Finset.sum_apply, digitVector, sum_add_distrib, once, ih (Nat.le_of_succ_le le), Nat.cast_add] at column
    have equal : ((B * carry c (i + 1) : ℕ) : ZMod q) = (B * carry c' (i + 1) : ℕ) := by linear_combination -column
    refine Nat.eq_of_mul_eq_mul_left base ?_
    rw [← ZMod.val_cast_of_lt (small c _), equal, ZMod.val_cast_of_lt (small c' _)]

/-- **Exactly one proper guess is right if the integers add up to zero,** and none is right otherwise. -/
theorem sum_right_guesses (terms : 2 ≤ K) (enough : K * W < B ^ d) (w : Fin K → Bounded W) :
    (∑ c : Fin d → Fin K, if Proper c ∧ ∑ t, digitVector B q c t (w t) = 0 then 1 else 0) =
      if ∑ t, (w t).val = 0 then 1 else 0 := by
  have guessing := sum_eq_zero_iff_digitVector terms base large enough w
  split_ifs with zero
  · obtain ⟨c₀, right₀⟩ := guessing.1 zero
    obtain ⟨c, proper, same⟩ := exists_proper c₀
    have right : ∑ t, digitVector B q c t (w t) = 0 := by unfold digitVector at right₀ ⊢; rwa [same]
    rw [Fintype.sum_eq_single c, ite_eq_left ⟨proper, right⟩]
    refine fun c' ne => ite_eq_right fun ⟨proper', right'⟩ => ne (funext fun i => Fin.ext ?_)
    rw [proper', proper, carry_unique base large (right'.trans right.symm) i i.2.le]
  · exact sum_eq_zero fun c _ => ite_eq_right fun right => zero (guessing.2 ⟨c, right.2⟩)

end MaxCutOneWay.Verifier
