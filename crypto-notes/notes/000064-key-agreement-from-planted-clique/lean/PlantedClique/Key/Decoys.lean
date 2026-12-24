import PlantedClique.Security.Definitions
import Shared.Cryptography.Indist
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.EfronStein

/-!
# One key bit from one pattern (Section 12.1)

In a real run Alice can read Bob's sign, and in a null run Eve cannot. To have both, Alice hides each real run among
very many null ones. Here `run true` is a real run and `run false` a null one. Each gives a transcript, Alice's sign and
Bob's sign, and nothing else about them matters. `OnePattern.lean` puts in the runs and the numbers of the protocol.

The paper passes from null runs to real ones through the event that a test is far from its mean (Lemma 13.8). We do not
need that, since `StaysSmall` already speaks of mean squares.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cryptography Finset Function

variable {V X : Type} {S blocks decoys : ℕ} {c δ ε γ : ℝ} {run : Bool → Law (V × Bool × Bool)}

/-- **Construction 12.1.** In each block Alice makes one run real, at a secret place. Bob draws his key bit `β` and
sends its product with his sign in every run. Alice multiplies by her signs and takes a vote among the real runs. The
result is the transcript, Alice's key and Bob's key. The product of two signs is written `==`. -/
def keyBit (run : Bool → Law (V × Bool × Bool)) (blocks decoys : ℕ) :
    Law ((Fin blocks → Fin (decoys + 1) → V × Bool) × Bool × Bool) :=
  (unif (Fin blocks → Fin (decoys + 1))).bind fun place => (unif Bool).bind fun β =>
    (Law.pi fun g => Law.pi fun i => run (i = place g)).map fun r =>
      (fun g i => ((r g i).1, β == (r g i).2.2),
        decide (0 ≤ ∑ g, sgn ((β == (r g (place g)).2.2) == (r g (place g)).2.1)), β)

/-- **Proposition 12.2(a),** for any run. If the two signs of a real run have correlation at least `γ`, then the vote is
nearly always right, by Hoeffding's bound. -/
theorem keyBit_error (hγ : 0 ≤ γ) (correlated : γ ≤ (run true).ex fun r => sgn r.2.1 * sgn r.2.2) :
    ((keyBit run blocks decoys).pr fun r => r.2.1 ≠ r.2.2) ≤ Real.exp (-(blocks * γ ^ 2 / 2)) := by
  refine Law.ex_le_const (unif _) fun place => Law.ex_le_const (unif _) fun β => ?_
  let runs := Law.pi fun g => Law.pi fun i => run (i = place g)
  let agree (r : V × Bool × Bool) := sgn r.2.1 * sgn r.2.2
  -- The real runs are independent, so their two signs nearly always agree more often than not.
  have rare : (runs.pr fun r => ∑ g, agree (r g (place g)) ≤ 0) ≤ Real.exp (-(blocks * γ ^ 2 / 2)) := by
    have tail := Law.hoeffding_lower (μ := fun g => Law.pi fun i => run (i = place g)) (S := univ) (l := fun _ => -1)
      (u := fun _ => 1) (X := fun g r => agree (r (place g))) (t := blocks * γ)
      (fun _ _ _ _ => abs_le.1 (by simp [agree, abs_mul])) (by positivity)
    simp only [Law.ex_pi_apply (fun i => run (i = place _)) _ agree, decide_true, sum_const, card_fin, nsmul_eq_mul,
      Law.hoeffding_exponent_mul] at tail
    refine (runs.pr_mono fun r lost => ?_).trans (tail.trans_eq (congrArg _ (by ring)))
    grw [lost, correlated, sub_self]
  -- And a real run votes for β exactly if its two signs agree.
  refine (runs.pr_mono fun r wrong => ?_).trans rare
  have votes : ∑ g, sgn ((β == (r g (place g)).2.2) == (r g (place g)).2.1) = sgn β * ∑ g, agree (r g (place g)) := by
    simp only [sgn_beq, mul_sum, agree, mul_assoc, mul_comm (sgn (r _ _).2.1)]
  simp only [votes] at wrong
  cases β
  · simpa using wrong
  · exact le_of_lt (by simpa using wrong)

/-! ## One real run among many null ones -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : (ι → X) → ℝ}

/-- A block of independent samples, in which one at a uniform place is real and the others are null. -/
def withDecoys (sample : Bool → Law X) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Law (ι → X) :=
  (unif ι).bind fun place => Law.pi fun i => sample (i = place)

/-- The mean of `F` on independent samples from `μ` changes by this much if we put `x` at a uniform place. -/
def influenceOn (μ : Law X) (F : (ι → X) → ℝ) (x : X) : ℝ :=
  (unif ι).ex fun i => ((μ.iid ι).ex fun y => F (update y i x)) - (μ.iid ι).ex F

/-- A function tells a block from null samples only through the influence of the real sample. -/
theorem ex_withDecoys_sub (sample : Bool → Law X) (F : (ι → X) → ℝ) :
    (withDecoys sample ι).ex F - ((sample false).iid ι).ex F = (sample true).ex (influenceOn (sample false) F) := by
  have one_real (place : ι) : (Law.pi fun i => sample (i = place))
      = ((sample false).iid ι).bind fun y => (sample true).map (update y place) :=
    (congrArg Law.pi (funext fun i => by by_cases same : i = place <;> simp [same])).trans (Law.pi_update _ _ _)
  unfold influenceOn
  simp only [withDecoys, one_real, Law.ex_bind, Law.ex_map, Law.ex_sub, Law.ex_const, (sample true).ex_comm]

/-- A sample from `μ` itself has little influence on a bounded function, because its effects at the different places are
orthogonal. -/
theorem ex_influenceOn_sq_le (μ : Law X) (bounded : ∀ x, |F x| ≤ 1) :
    (μ.ex fun x => influenceOn μ F x ^ 2) ≤ 1 / Fintype.card ι := by
  -- At the place `i` its mean square is the variance that this input explains, and these variances sum to at most 1.
  have each (i : ι) : (μ.ex fun x => (((μ.iid ι).ex fun y => F (update y i x)) - (μ.iid ι).ex F) ^ 2)
      = (μ.iid ι).variance (EfronStein.condEx (fun _ => μ) F {i}) := by
    rw [Law.variance, Law.iid, EfronStein.ex_condEx, ← Law.ex_pi_apply (fun _ : ι => μ) i]
    simp only [EfronStein.condEx, piecewise_singleton]
  refine (μ.ex_mono fun x => Law.ex_sq_le _ _).trans ?_
  rw [Law.ex_comm, ex_unif]
  simp only [each]
  grw [EfronStein.sum_variance_condEx_le, Law.variance, Law.ex_sub_ex_sq_le _ bounded]

/-- Half the influence on a test is a test of the same size, with the other samples as its coins. -/
theorem tossable_influenceOn [Bits X] (μ : Law X) (test : Tossable S F) :
    Tossable S fun x => influenceOn μ F x / 2 := by
  have changed : Tossable S fun x => (unif ι).ex fun i => (μ.iid ι).ex fun y => F (update y i x) :=
    .mix (unif ι) fun i => .mix (μ.iid ι) fun y => test.rewire (.update i (.const y) .id)
  have unchanged : Tossable S fun _ : X => -(μ.iid ι).ex F :=
    (Tossable.const ((abs_neg _).trans_le (Law.abs_ex_le_const _ test.bounded))).mono S.zero_le
  exact (changed.midpoint unchanged).congr fun x => by
    simp only [influenceOn, Law.ex_sub, Law.ex_const, ← sub_eq_add_neg]

end

variable [Bits V] [Bits X]

/-- Circuits with coins distinguish no better than circuits without. The factor 2 is there because a test has values in
[-1, 1]. -/
theorem indist_iff_tests {μ ν : Law X} : μ ≈[S, ε] ν ↔ ∀ f, Tossable S f → |μ.ex f - ν.ex f| ≤ 2 * ε := by
  have signed (D : X → F2) : |(μ.ex fun x => sgn (F2.toBool (D x))) - ν.ex fun x => sgn (F2.toBool (D x))|
      = 2 * |μ.pr (D · = 1) - ν.pr (D · = 1)| := by
    simp only [sgn, F2.toBool_eq_true, Law.ex_ite]
    rw [← abs_two (α := ℝ), ← abs_mul]
    exact congrArg _ (by ring)
  refine ⟨fun h f test => ?_, fun h D small => by linarith [h _ (.sgn small.toBool.localCirc), signed D]⟩
  obtain ⟨circuits, small, rfl⟩ := exists_circuits_of_tossable test
  rw [μ.ex_comm, ν.ex_comm, ← Law.ex_sub]
  refine (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun g mem => ?_)
  simpa using (signed _).trans_le (mul_le_mul_of_nonneg_left (h _ (small g mem).ofBool) zero_le_two)

/-- **One real run hides among many null ones.** The influence of one run is an efficient statistic that is small on a
null run, so it is small on a real run too. -/
theorem StaysSmall.hides_among_decoys {sample : Bool → Law X} (h : StaysSmall S c δ (sample true) (sample false))
    (hc : 0 ≤ c) :
    withDecoys sample (Fin (decoys + 1)) ≈[S, c / √(decoys + 1) + δ] (sample false).iid (Fin (decoys + 1)) := by
  refine indist_iff_tests.2 fun F test => ?_
  let g (x : X) := influenceOn (sample false) F x / 2
  have on_null : ((sample false).ex fun x => g x ^ 2) ≤ (decoys + 1 : ℝ)⁻¹ :=
    calc _ ≤ (sample false).ex fun x => influenceOn (sample false) F x ^ 2 :=
          Law.ex_mono _ fun x => by simp only [g]; linarith [sq_nonneg (influenceOn (sample false) F x)]
      _ ≤ _ := by simpa using ex_influenceOn_sq_le (sample false) test.bounded
  rw [ex_withDecoys_sub]
  calc _ ≤ (sample true).ex fun x => |influenceOn (sample false) F x| := Law.abs_ex_le _ _
    _ = 2 * (sample true).ex fun x => |g x| := by simp only [g, abs_div, abs_two, Law.ex_div_const]; ring
    _ ≤ 2 * (c * √((sample false).ex fun x => g x ^ 2) + δ) := by grw [h g (tossable_influenceOn _ test)]
    _ ≤ 2 * (c * √(decoys + 1 : ℝ)⁻¹ + δ) := by gcongr
    _ = _ := by rw [Real.sqrt_inv, div_eq_mul_inv]

/-! ## The key bit is hidden -/

/-- If a sign is hidden, then the transcript with that sign looks like the transcript with its negation. -/
theorem SignIsHidden.indist {μ : Law (V × Bool)} (h : SignIsHidden S ε μ) :
    (μ.map fun r => (r.1, true == r.2)) ≈[S, ε] μ.map fun r => (r.1, false == r.2) := by
  refine indist_iff_tests.2 fun F test => ?_
  have fixed (b : Bool) := h _ (test.rewire (IsProj.id.prodMk (.const b)))
  calc _ = |(μ.ex fun r => sgn r.2 * F (r.1, true)) - μ.ex fun r => sgn r.2 * F (r.1, false)| := by
        simp only [Law.ex_map, ← Law.ex_sub]
        exact congrArg _ (μ.ex_congr fun ⟨x, b⟩ => by cases b <;> simp [neg_add_eq_sub])
    _ ≤ _ := (abs_sub _ _).trans (by linarith [fixed true, fixed false])

/-- **Proposition 12.2(b),** for any run with the two security properties. The key bit is hidden, because the
transcripts for its two values look alike. -/
theorem keyBit_hidden (real : StaysSmall (4 * S + 2) c δ (withBobsSign (run true)) (withBobsSign (run false)))
    (hc : 0 ≤ c) (null : SignIsHidden S ε (withBobsSign (run false))) :
    SignIsHidden S (blocks * (2 * (c / √(decoys + 1) + δ) + (decoys + 1) * ε))
      (withBobsSign (keyBit run blocks decoys)) := by
  -- What Eve sees of one run and of one block, if the key bit is β.
  let sent (β isReal : Bool) := (withBobsSign (run isReal)).map fun r => (r.1, β == r.2)
  let block (β : Bool) := withDecoys (sent β) (Fin (decoys + 1))
  -- Step 1. A block looks as if all of its runs were null.
  have all_null (β : Bool) : block β ≈[S, c / √(decoys + 1) + δ] (sent β false).iid (Fin (decoys + 1)) :=
    have mask : LocalCirc (fun r : V × Bool => (r.1, β == r.2)) 1 := IsProj.id.fst.localCirc.prodMk
      (localCirc_op (· == ·) (localCirc_wires (.const β)) (localCirc_wires IsProj.id.snd))
    StaysSmall.hides_among_decoys (sample := sent β) ((real.mono (by omega) le_rfl le_rfl).bind hc (.pure mask)) hc
  -- Step 2. A null run looks the same for both key bits.
  have negated : sent true false ≈[S, ε] sent false false := null.indist
  -- So, in one block after another, make all runs null, negate β in each of them, and make one run real again.
  have alike := (((all_null true).trans (negated.iid _)).trans (all_null false).symm).iid (Fin blocks)
  have transcript : withBobsSign (keyBit run blocks decoys)
      = (unif Bool).bind fun β => ((block β).iid (Fin blocks)).map (·, β) := by
    simp only [withBobsSign, keyBit, block, withDecoys, sent, Law.iid, Law.pi_bind, Law.map_map, Law.pi_map, ← unif_pi,
      Law.bind_map]
    exact Law.bind_comm _ _ _
  -- The correlation of a test with β is half the difference of its two means.
  intro F test
  have advantage := abs_le.1 (indist_iff_tests.1 alike F test)
  simp only [Fintype.card_fin, Nat.cast_succ] at advantage
  simp only [transcript, Law.ex_bind, Law.ex_map, ex_unif_bool, Law.ex_const_mul, sgn_true, sgn_false]
  exact abs_le.2 ⟨by linarith [advantage.1], by linarith [advantage.2]⟩

end PlantedClique
