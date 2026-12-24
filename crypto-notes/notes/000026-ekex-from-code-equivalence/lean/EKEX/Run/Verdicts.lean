import EKEX.Run.Stories
import EKEX.DirectProduct.Runs
import Shared.Probability.RandomLinear

/-! # What becomes of a run

If the coins agree, Bob decrypts pure noise. If they differ he decrypts uniform numbers, unless the two values that the parties
claim happen to be equal. -/

noncomputable section
namespace EKEX.Parameters
open Matrix Run Schedule
variable (P : Parameters)

variable {P} in
def Plan.verdict (x : P.Plan) : Verdict :=
  if x.keep then
    if x.alice.1 = x.bob.1 then (if P.Quiet x.noise x.bob.1 then .hidden else .exposed) else .disagreeing
  else .discarded

/-- The probability that the test rejects pure noise. -/
def missed : ℝ := (((noise 37 (P.n P.last) P.ℓ₁ P.ℓ₂).map fun e => lee ((∑ i, e i) / 2)).iid (Fin P.samples)).pr
  fun y => P.threshold < ∑ i, y i

/-- The probability that it accepts uniform numbers. -/
def falseAlarm : ℝ := ((law (lee (p := 37))).iid (Fin P.samples)).pr fun y => ∑ i, y i ≤ P.threshold

/-- The verdict when both coins are `a`. -/
def ifEqual (a : Bool) (d : P.Noise) : Verdict :=
  if P.Quiet d !a then (if P.Quiet d a then .hidden else .exposed) else .discarded

/-- The verdict when only Alice's coin is `a`. The two claims differ by a uniform `error`. -/
def ifDifferent (a : Bool) (d : P.Noise) : Law Verdict :=
  (unif (Fin 2 → F)).bind fun error => law fun μ : Fin P.samples → Fin 2 → F =>
    if P.Passes fun i => (d.2 i ⬝ᵥ fun k => sign (d.1 a k)) + μ i ⬝ᵥ error then .disagreeing else .discarded

def verdicts : Law Verdict :=
  (unif Bool).bind fun b => P.noiseLaw.bind fun d => if b then P.ifDifferent false d else .pure (P.ifEqual false d)

theorem decrypted_of_equal (pos : 0 < P.last) (a A B c i) :
    (P.realPlan (a, A) (a, B) c).decrypted i = fun j => c.1.2 i ⬝ᵥ fun k => sign (c.1.1 j k) := by
  have : (P.realPlan (a, A) (a, B) c).final a - claim (a, A) = 0 :=
    sub_eq_zero.2 ((congrFun (P.finalNumbers_eq a A B pos).1 a).trans (P.finalNumbers_eq a A B pos).2)
  refine (congrArg (plain a · _ _ _) this).trans (funext fun j => ?_)
  rw [plain, dotProduct_zero, ite_self, add_zero]; rfl

theorem verdict_of_equal (pos : 0 < P.last) (a d) : (P.planGiven a a d).map Plan.verdict = .pure (P.ifEqual a d) := by
  have this (A B c) : (P.realPlan (a, A) (a, B) (d, c)).verdict = P.ifEqual a d := by
    simp only [Plan.verdict, Plan.keep, P.decrypted_of_equal pos, decide_eq_true_eq]
    exact if_congr Iff.rfl (ite_eq_left rfl) rfl
  simp only [planGiven, Law.bind_map, law_map, this, law_const, Law.bind_const]

theorem claim_uniform (a : Bool) : (law fun A : Fin (P.last + 3) → Value => claim (a, A)) = unif _ := by
  refine law_of_surjective (.mk' (fun A => claim (a, A)) fun _ _ => ?_) fun c => ⟨fun _ => ![c 0, c 1, -(2 * c 0), -(2 * c 1)], ?_⟩ <;>
    ext i <;> cases a <;> fin_cases i <;> simp [claim_eq, Value.first, Value.second, mul_add, two_ne_zero, add_comm]

theorem verdict_of_different (a d) : (P.planGiven a (!a) d).map Plan.verdict = P.ifDifferent a d := by
  rw [planGiven, Law.bind_comm, Law.bind_map]
  refine (Law.bind_congr _ fun B => ?_).trans (Law.bind_const ..)
  rw [ifDifferent, ← law_bijective (Equiv.subLeft (finalNumbers (!a, B) 0 a)).bijective, law, ← P.claim_uniform a]
  simp only [Law.bind_map, law_map, law_bind]
  refine Law.bind_congr _ fun A => Eq.trans (law_congr fun c => ?_) (law_snd (Ξ := Bool → Fin 2 → F) _)
  cases a <;> simp [Plan.verdict, Plan.keep, Plan.decrypted, Plan.final, realPlan, plain, finalNumbers]

theorem ex_noise_swap (φ : P.Noise → ℝ) : (P.noiseLaw.ex fun d => φ (fun j => d.1 !j, d.2)) = P.noiseLaw.ex φ :=
  ex_unif_comp (e := fun (w : Bool → Fin (P.n P.last) → Bool) j => w !j)
    (law_bijective (Function.Involutive.bijective fun _ => by simp)) fun w => Law.ex _ fun e => φ (w, e)

/-- **The verdict is independent of Alice's coin.** -/
theorem planLaw_verdict (pos : 0 < P.last) (a : Bool) : (P.planLaw a).map Plan.verdict = P.verdicts := by
  refine Law.ext' fun φ => ?_
  simp only [planLaw_eq, Law.bind_map, verdicts]
  rw [Law.ex_bind, Law.ex_prod, ex_unif_bool, Law.ex_bind, ex_unif_bool]
  have different := P.verdict_of_different a
  cases a <;> simp only [Bool.not_false, Bool.not_true] at different <;> simp only [P.verdict_of_equal pos, different]
  · rfl
  · rw [add_comm, ← P.ex_noise_swap, ← P.ex_noise_swap fun d => (P.ifDifferent true d).ex φ]; rfl

/-- A run is hidden exactly if the coins agree and the noise is quiet under both cosets. -/
theorem planLaw_hidden (pos : 0 < P.last) (possible : 0 < P.noiseLaw.pr fun d => ∀ j, P.Quiet d j) (a : Bool) :
    ((P.planLaw a).cond fun x => x.verdict = .hidden) = P.quietLaw.bind (P.planGiven a a) := by
  have hidden {b d x} (mem : x ∈ (P.planGiven a b d).support) : x.verdict = .hidden ↔ b = a ∧ ∀ j, P.Quiet d j := by
    have h : x.verdict ∈ ((P.planGiven a b d).map Plan.verdict).support := Law.mem_support_map.2 ⟨x, mem, rfl⟩
    rcases b.eq_or_eq_not a with rfl | rfl
    · rw [P.verdict_of_equal pos, Law.support_pure, Finset.mem_singleton] at h
      rw [h, ifEqual, Bool.forall_bool' b]
      split_ifs <;> simp only [*, reduceCtorEq, and_self, and_false, false_and]
    · rw [verdict_of_different] at h
      obtain ⟨_, -, h⟩ := Law.mem_support_bind.1 h
      obtain ⟨_, h⟩ := mem_support_law.1 h
      rw [← h]
      split_ifs <;> simp
  have weight (φ : P.Plan → ℝ) : ((P.planLaw a).ex fun x => if x.verdict = .hidden then φ x else 0) =
      (P.noiseLaw.pr fun d => ∀ j, P.Quiet d j) * (P.quietLaw.bind (P.planGiven a a)).ex φ / 2 := by
    have this (b d) : ((P.planGiven a b d).ex fun x => if x.verdict = .hidden then φ x else 0) =
        if b = a ∧ ∀ j, P.Quiet d j then (P.planGiven a b d).ex φ else 0 := by
      rw [Law.ex_congr_support _ fun x mem => if_congr (hidden mem) rfl rfl]
      split_ifs <;> simp
    rw [Law.ex_bind, quietLaw, Law.pr_mul_ex_cond, planLaw_eq]
    simp only [Law.ex_bind, Law.ex_prod, this, ex_unif_bool]
    cases a <;> simp only [true_and, reduceCtorEq, false_and, ite_false, Law.ex_const, add_zero, zero_add]
  have mass := (Law.pr_eq _ _).trans (weight fun _ => 1)
  rw [Law.ex_const] at mass
  refine Law.ext' fun φ => ?_
  rw [Law.ex_cond (by rw [mass]; positivity), weight, mass]
  field_simp

/-- Under either coset, the noise fails the test with the same probability. -/
theorem pr_not_quiet (j : Bool) : (P.noiseLaw.pr fun d => ¬P.Quiet d j) = P.missed := by
  rw [noiseLaw, Law.pr_prod]
  refine (Law.ex_congr _ fun w => ?_).trans (Law.ex_const ..)
  have weight (x : F) (b) : lee (x * sign b) = lee x := by cases b <;> simp [lee, ZMod.natAbs_valMinAbs_neg]
  have twice (x : F) (b) : x * sign b * sign b = x := by cases b <;> simp
  have signs : ((noise 37 (P.n P.last) P.ℓ₁ P.ℓ₂).map fun e k => e k * sign (w j k)) = noise 37 _ P.ℓ₁ P.ℓ₂ := by
    have this (Q : (Fin (P.n P.last) → F) → Prop) (same : ∀ e, (Q fun k => e k * sign (w j k)) ↔ Q e) :
        ((uniformOn Q).map fun e k => e k * sign (w j k)) = uniformOn Q := by
      by_cases some : ∃ e, Q e
      · exact uniformOn_map some (fun e => ⟨fun h => ⟨_, (same e).2 h, by simp only [twice]⟩, by rintro ⟨e, h, rfl⟩; exact (same e).2 h⟩)
          fun e e' _ _ h => funext fun k => (twice _ (w j k)).symm.trans ((congrArg (· * (sign (w j k) : F)) (congrFun h k)).trans (twice _ _))
      · rw [uniformOn_of_not some]
        exact congrArg Law.pure (funext fun _ => zero_mul _)
    exact this _ fun e => by simp only [weight]
  rw [missed]
  conv_rhs => rw [← signs]
  simp only [Law.iid, Law.pi_map, Law.pr_map, not_le]; rfl

/-- The probability that the noise is quiet under both cosets. -/
theorem quiet_likely : 1 - 2 * P.missed ≤ P.noiseLaw.pr fun d => ∀ j, P.Quiet d j := by
  have this (j) := (Law.pr_not ..).symm.trans (P.pr_not_quiet j)
  simp only [Bool.forall_bool]
  linarith [this false, this true, P.noiseLaw.le_pr_and (P.Quiet · false) (P.Quiet · true)]

theorem mass_verdicts (v : Verdict) : P.verdicts.mass v =
    ((P.noiseLaw.pr fun d => P.ifEqual false d = v) + P.noiseLaw.ex fun d => (P.ifDifferent false d).pr (· = v)) / 2 :=
  ex_unif_bool _

theorem mass_agreeing {v : Verdict} (h : v = .hidden ∨ v = .exposed) :
    P.verdicts.mass v = (P.noiseLaw.pr fun d => P.ifEqual false d = v) / 2 := by
  have this (c : Prop) [Decidable c] : ¬(if c then Verdict.disagreeing else .discarded) = v := by split_ifs <;> rcases h with rfl | rfl <;> simp
  simp only [mass_verdicts, ifDifferent, Law.pr_bind, pr_law, this, Law.pr_false, Law.ex_const, add_zero]

theorem hidden_add_exposed : P.verdicts.mass .hidden + P.verdicts.mass .exposed = (1 - P.missed) / 2 := by
  rw [P.mass_agreeing (.inl rfl), P.mass_agreeing (.inr rfl), ← P.pr_not_quiet true, Law.pr_not, sub_sub_cancel, ← add_div,
    ← Law.pr_and_add_pr_and_not _ (P.Quiet · true) (P.Quiet · false)]
  congr 2 <;> refine Law.pr_congr _ fun d => ?_ <;> rw [ifEqual, Bool.not_false] <;> split_ifs <;>
    simp only [*, reduceCtorEq, and_self, and_false, false_and, not_true, not_false_iff]

theorem exposed_le : P.verdicts.mass .exposed ≤ P.missed / 2 := by
  rw [P.mass_agreeing (.inr rfl), ← P.pr_not_quiet false]
  refine div_le_div_of_nonneg_right (Law.pr_mono _ fun d h quiet => ?_) zero_le_two
  rw [ifEqual, ite_eq_left quiet] at h
  split_ifs at h

theorem disagreeing_le : P.verdicts.mass .disagreeing ≤ (1 / 37 ^ 2 + P.falseAlarm) / 2 := by
  rw [mass_verdicts, Law.pr_eq_zero _ fun d => by unfold ifEqual; split_ifs <;> simp, zero_add, add_comm]
  refine div_le_div_of_nonneg_right (Law.ex_le_const _ fun d => ?_) zero_le_two
  rw [ifDifferent, Law.pr_bind]
  refine (Law.ex_le_add_pr _ (bad := (· = 0)) (c := P.falseAlarm) (Law.pr_nonneg ..) (fun _ => Law.pr_le_one ..)
    fun error ne => le_of_eq ?_).trans_eq (by rw [pr_unif_eq]; norm_num)
  have uniform : (law fun (μ : Fin P.samples → Fin 2 → F) i => (d.2 i ⬝ᵥ fun k => sign (d.1 false k)) + μ i ⬝ᵥ error) = unif _ := by
    rw [law_pi_eq_pi fun i (μ : Fin 2 → F) => (d.2 i ⬝ᵥ fun k => sign (d.1 false k)) + μ ⬝ᵥ error, unif_pi]
    exact congrArg Law.pi (funext fun i => (law_comp (law_dotProduct_left ne) _).trans (law_add_left _))
  rw [falseAlarm, ← law_comp (law_bijective (e := fun x : F => x / 2)
    (Finite.injective_iff_bijective.1 fun _ _ => (div_left_inj' two_ne_zero).1)) lee,
    Law.iid, ← law_pi_eq_pi, pr_law, pr_law, ← pr_unif_comp uniform]
  exact Law.pr_congr _ fun μ => by simp [Passes]

end EKEX.Parameters
