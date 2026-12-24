import DecodingToLWE.SmallErrors.HidingTheLines
import DecodingToLWE.Tools.FixedWeight

/-! # Where the square root comes from (Section 2.3)

The small errors that replace a large one stay in its plane, and there are at most `d Q` of them. They pile up only if two large
errors fall into one plane. A plane has d² ≥ Q² points, so this is rare only if Q² is well below the inverse of the noise rate,
which is about the dimension. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical
local prefix:max "#" => Fintype.card

section
variable {Z I M α : Type} {d Q : ℕ}

/-! ## Large errors in different planes -/

/-- Small errors come only from a large error in the same plane. -/
theorem same_plane {P X : Point Z d} {v : ZMod Q} (h : smallErrors P v X ≠ 0) : v ≠ 0 ∧ X.1 = P.1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨lt, -, line⟩ := (ite_ne_right_iff.1 hi).1
  exact ⟨fun zero => by simp [zero] at lt, (Prod.mk.inj line).1⟩

/-- Each of the `Q` lines has one point with a given first coordinate. -/
theorem smallErrors_in_row [NeZero d] (P : Point Z d) (v : ZMod Q) (z : Z) (y : ZMod d) :
    ∑ x, smallErrors P v (z, y, x) ≤ Q := by
  simp only [smallErrors]; rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => Finset.sum_le_one_iff.2 fun x x' _ _ hx hx' => ?_).trans (by simp)
  have line := (ite_ne_right_iff.1 hx).1
  have line' := (ite_ne_right_iff.1 hx').1
  exact ⟨add_right_cancel (Prod.mk.inj (line.2.2.trans line'.2.2.symm)).2, ite_eq_left line⟩

/-- No plane has two large errors, even from different copies. -/
def InDistinctPlanes (ν : I × Point Z d → ZMod Q) : Prop := ∀ a b, a.2.1 = b.2.1 → ν a ≠ 0 → ν b ≠ 0 → a = b

variable [Fintype Z] [Fintype I] [Fintype M] [NeZero d]

/-- **One large error becomes at most `d Q` small ones.** -/
theorem sum_smallErrors_le (P : Point Z d) (v : ZMod Q) : ∑ X, smallErrors P v X ≤ d * Q := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single P.1
    (fun z _ other => Finset.sum_eq_zero fun _ _ => by_contra fun h => other (same_plane h).2) (by simp), Fintype.sum_prod_type]
  exact (Finset.sum_le_card_nsmul _ _ Q fun y _ => smallErrors_in_row P v _ y).trans (by simp)

/-- If no plane has two large errors, then all errors are 0 or 1. -/
theorem InDistinctPlanes.binary {ν : I × Point Z d → ZMod Q} (distinct : InDistinctPlanes ν) (prime : d.Prime) (le : Q ≤ d) :
    ∃ t ≤ hammingNorm ν * (d * Q), HasOnes t (summed ν) := by
  have binary (X : Point Z d) : ∑ a, smallErrors a.2 (ν a) X ≤ 1 := Finset.sum_le_one_iff.2 fun a b _ _ ha hb =>
    ⟨distinct a b ((same_plane ha).2.symm.trans (same_plane hb).2) (same_plane ha).1 (same_plane hb).1,
      (smallErrors_le_one prime le a.2 X (ν a)).antisymm (Nat.pos_of_ne_zero ha)⟩
  refine ⟨_, ?_, fun X => by have := binary X; unfold summed; omega, rfl⟩
  calc hammingNorm (summed ν) ≤ ∑ X, ∑ a, smallErrors a.2 (ν a) X := by
        rw [hammingNorm_eq_sum]
        exact Finset.sum_le_sum fun X _ => by unfold summed; split <;> omega
    _ ≤ hammingNorm ν * (d * Q) := by
        rw [Finset.sum_comm, hammingNorm_eq_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        split
        next zero => exact (Finset.sum_eq_zero fun X _ => by_contra fun h => (same_plane h).1 zero).trans_le (Nat.zero_le _)
        next => exact (sum_smallErrors_le _ _).trans (one_mul _).ge

/-! ## This is the usual case -/

/-- Two given positions both have an error with probability at most ρ². -/
theorem pr_two_errors [Zero α] {ψ : Law α} {ρ : ℝ} (rate : ψ.pr (· ≠ 0) ≤ ρ) (a b : M) :
    (iid ψ M).pr (fun ν => a ≠ b ∧ ν a ≠ 0 ∧ ν b ≠ 0) ≤ ρ ^ 2 := by
  by_cases same : a = b
  · exact (pr_eq_zero fun _ _ h => h.1 same).trans_le (sq_nonneg ρ)
  have both := Law.pr_pi_forall_mem (fun _ : M => ψ) {a, b} fun _ x => x ≠ 0
  rw [Finset.prod_const, Finset.card_pair same] at both
  exact (pr_mono fun ν h => by simp [h.2]).trans (both.trans_le (pow_le_pow_left₀ (pr_nonneg _ _) rate 2))

/-- At the rate `ρ` a plane expects `#I d² ρ` large errors, and the probability that it gets two is at most the square of that
number. -/
theorem pr_collision {ψ : Law (ZMod Q)} {ρ : ℝ} (rate : ψ.pr (· ≠ 0) ≤ ρ) :
    (iid ψ (I × Point Z d)).pr (¬ InDistinctPlanes ·) ≤ #Z * (#I * d ^ 2 * ρ) ^ 2 := by
  have pairs := Law.pr_exists_le_card_mul_const _ fun x : Z × (I × ZMod d × ZMod d) × I × ZMod d × ZMod d =>
    pr_two_errors rate (x.2.1.1, x.1, x.2.1.2) (x.2.2.1, x.1, x.2.2.2)
  refine (pr_mono fun ν collision => ?_).trans (pairs.trans_eq (by simp only [Fintype.card_prod, ZMod.card]; push_cast; ring))
  refine by_contra fun none => collision ?_
  rintro ⟨i, z, a⟩ ⟨j, z', b⟩ (rfl : z = z') ha hb
  exact by_contra fun ne => none ⟨(z, (i, a), j, b), ne, ha, hb⟩

/-- Markov's inequality for the number of errors. -/
theorem pr_many_errors [Zero α] [DecidableEq α] {ψ : Law α} {ρ N : ℝ} (rate : ψ.pr (· ≠ 0) ≤ ρ) (pos : 0 < N) :
    ((iid ψ M).pr fun ν => N < hammingNorm ν) ≤ #M * ρ / N := by
  refine (Law.pr_gt_le _ (fun ν => (hammingNorm ν).cast_nonneg) pos).trans (div_le_div_of_nonneg_right ?_ pos.le)
  refine (Law.ex_card_filter _ Finset.univ fun i (ν : M → α) => ν i ≠ 0).trans_le ?_
  exact (Finset.sum_le_card_nsmul _ _ ρ fun i _ => (Law.pr_pi_apply (fun _ => ψ) i (· ≠ 0)).trans_le rate).trans (by simp)

end

/-- **At least half of the time, the errors are a few ones among zeros.** -/
theorem usually_binary (s : Sizes) : 1 / 2 ≤ s.summedErrors.pr fun e => ∃ t ≤ s.maxOnes, HasOnes t e := by
  have collision := pr_collision (I := Fin s.z) (Z := Fin s.planes) (d := s.d) s.largeError_rate
  have many := pr_many_errors (M := Fin s.z × s.Equation) s.largeError_rate (Nat.cast_pos.2 (Nat.pow_pos (n := 9) s.z_pos))
  rw [Fintype.card_fin, Fintype.card_fin] at collision
  rw [Fintype.card_prod, Fintype.card_fin] at many
  have otherwise : (s.summedErrors.pr fun e => ¬ ∃ t ≤ s.maxOnes, HasOnes t e) ≤ 1 / 4 + 1 / 4 := by
    rw [Sizes.summedErrors, pr_map]
    refine (Law.pr_le_add _ fun ν bad => ?_).trans (add_le_add (collision.trans s.few_collisions) (many.trans s.few_large_errors))
    refine imp_iff_not_or.1 fun distinct => Nat.cast_lt.2 (not_le.1 fun few => bad ?_)
    obtain ⟨t, le, binary⟩ := distinct.binary s.prime s.Q_le_d
    exact ⟨t, le.trans (Nat.mul_le_mul_right _ few), binary⟩
  rw [pr_not] at otherwise
  linarith

end DecodingToLWE.Lines
