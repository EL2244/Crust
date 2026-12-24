import CliqueToHypergraph.Prediction.Rows
import CliqueToHypergraph.Prediction.Pushing
import CliqueToHypergraph.Circuits.Predictor

/-!
# A test that notices the scores can predict them (Section 2.2, Lemma 5.4)

This is the hybrid argument of Nisan and Wigderson. Score the entries one after another. If the test notices the total
change, then on average it notices the step at a random entry `J`. So the score at `J` correlates with the test's
preference between the two signs there, which is a function of the other entries.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {U E Ω : Type} [Fintype U] [Fintype E]

open Pushing

open Classical in
/-- Half of the test's value if the entry `J` is -1, minus half of its value if that entry is +1. -/
def preference (test : (E → Bool) → ℝ) (J : E) (z : E → Bool) : ℝ :=
  (unif Bool).ex fun b => sgn (!b) * test (Function.update z J b)

theorem tossable_preference {s : ℕ} {test : (E → Bool) → ℝ} (h : Tossable s test) (J : E) :
    Tossable (2 * s + 2) (preference test J) := by
  unfold preference
  apply Tossable.mono
  · easy_rules [h.call]
  · omega

/-- What the test loses when one more entry is scored. -/
theorem ex_scoredAt_sub {φ : (U → Bool) → ℝ} (hφ : ∀ y, |φ y| ≤ 1) {keep : E → Prop} {J : E} (hJ : ¬ keep J)
    (target : E → U → ℝ) (test : (E → Bool) → ℝ) :
    (scoredAt φ keep target).ex test - (scoredAt φ (fun J' => keep J' ∨ J' = J) target).ex test
      = (signs (target J)).ex φ * (scoredAt φ keep target).ex (preference test J) := by
  classical
  have resample (keep' : E → Prop) (same : ∀ J' ≠ J, keep' J' ↔ keep J') :
      (scoredAt φ keep' target).ex test = (scoredAt φ keep target).ex fun z =>
        (randomSign (if keep' J then (signs (target J)).ex φ else 0)).ex fun b => test (Function.update z J b) := by
    refine congrArg (Law.ex · test) (Eq.trans (congrArg Law.pi (funext fun J' => ?_)) (Law.pi_update _ J _))
    by_cases h : J' = J
    · rw [h, Function.update_self]
    · simp only [Function.update_of_ne h, same J' h]
  rw [resample (fun J' => keep J' ∨ J' = J) fun _ h => or_iff_left h, resample keep fun _ _ => .rfl, ← Law.ex_sub,
    ← Law.ex_const_mul]
  refine Law.ex_congr _ fun z => ?_
  simp only [hJ, or_true, ite_true, ite_false, ex_randomSign, clip_zero, clip_of_abs_le (Law.abs_ex_le_const _ hφ),
    preference, ex_unif_bool, sgn_not, sgn_true, sgn_false]
  ring

omit [Fintype E] in
/-- To draw the rows, we may draw two versions of each and choose between them at random. -/
theorem ex_rows_eq {rows : U → Law (E → ℝ)} {π : U → Law ((E → ℝ) × (E → ℝ))}
    (coupling : ∀ u, (π u).IsCoupling (rows u) (rows u)) (g : (E → U → ℝ) → ℝ) :
    ((Law.pi rows).ex fun M => g fun J u => M u J)
      = (Law.pi π).ex fun P => (signs fun _ => 0).ex fun c => g (pick P c) := by
  have each : rows = fun u => (π u).bind fun M => (randomSign 0).map fun c => if c then M.1 else M.2 := by
    refine funext fun u => (Eq.trans (Law.bind_comm _ _ _) ?_).symm
    refine (Law.bind_congr _ fun c => ?_).trans (Law.bind_const _ (rows u))
    cases c
    exacts [(coupling u).2, (coupling u).1]
  rw [each, Law.pi_bind]
  simp only [Law.pi_map]
  rfl

omit [Fintype E] in
theorem ex_defect_le (π : U → Law ((E → ℝ) × (E → ℝ))) (J J' : E) :
    ((Law.pi π).ex fun P => defect P J J') ≤ Real.exp (2 * ∑ u, reflectionError (π u) J J') := by
  classical
  rw [mul_sum, Real.exp_sum]
  refine (Law.ex_pi_prod π fun _ M => 1 + 2 * (M.2 J' - if J' = J then -M.1 J' else M.1 J') ^ 2).trans_le <|
    prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => by positivity) fun u _ => ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, add_comm]
  exact Real.add_one_le_exp _

/-- The queries and the circuit of a predictor, once its coins are fixed. -/
private abbrev Guesser (U Q : Type) := (Q → U → Bool) × ((Q → Bool) × (U → Bool) → ℝ)

/-- The correlation of a predictor with the score. -/
private def advantage {Q : Type} [Fintype Q] (C : Law (Guesser U Q)) (φ : (U → Bool) → ℝ) : ℝ :=
  corr (fun y => C.ex fun c => (signs fun q => φ (c.1 q)).ex fun answers => c.2 (answers, y)) φ

private theorem advantage_bind {Q : Type} [Fintype Q] (μ : Law Ω) (C : Ω → Law (Guesser U Q)) (φ : (U → Bool) → ℝ) :
    advantage (μ.bind C) φ = μ.ex fun ω => advantage (C ω) φ := by
  simp only [advantage, corr, Law.ex_bind, ← μ.ex_mul_const]
  exact Law.ex_comm _ _ _

/-- **One step of the hybrid argument.** What the test loses at the entry `J` is, up to a factor `K` and a small error,
the advantage of a predictor. -/
private theorem hybrid_step {μ : Law Ω} {rows : Ω → U → Law (E → ℝ)} {keep : E → Prop} {J : E} {K s : ℕ} {L : ℝ}
    {test : (E → Bool) → ℝ} (hK : 0 < K) (hJ : ¬ keep J) (bounded : ∀ z, |preference test J z| ≤ 1)
    (moderate : ∀ ω u, ∀ M ∈ (rows ω u).support, ∀ J, |M J| ≤ 1 / 2) (reflect : Reflectable μ rows L J)
    (small : ∀ P : Versions U E, Moderate P → ∀ points,
      Tossable s (Function.uncurry (guess P J K keep (preference test J) points))) :
    ∃ C : Law (Guesser U (StoredPoint E (K ^ 2))), (∀ c ∈ C.support, Tossable s c.2) ∧
      ∀ φ : (U → Bool) → ℝ, (∀ y, |φ y| ≤ 1) →
        (μ.bind fun ω => scoredTable (rows ω) φ keep).ex test
            - (μ.bind fun ω => scoredTable (rows ω) φ fun J' => keep J' ∨ J' = J).ex test
          ≤ K * advantage C φ + (L / (4 * K) + Fintype.card E * (2 * L / (K ^ 2 : ℕ))) := by
  obtain ⟨π, coupling, errors⟩ := reflect
  let versions : Law (Versions U E) := μ.bind fun ω => Law.pi (π ω)
  have moderate (P) (hP : P ∈ versions.support) : Moderate P := fun u J => by
    obtain ⟨ω, -, hP⟩ := Law.mem_support_bind.1 hP
    have hP := Law.mem_support_pi.1 hP u
    exact ⟨moderate ω u _ ((coupling ω u).1 ▸ Law.mem_support_map.2 ⟨_, hP, rfl⟩) J,
      moderate ω u _ ((coupling ω u).2 ▸ Law.mem_support_map.2 ⟨_, hP, rfl⟩) J⟩
  have defects (J' : E) : (versions.ex fun P => defect P J J') ≤ L :=
    (μ.ex_mono fun ω => ex_defect_le (π ω) J J').trans (errors J')
  refine ⟨versions.bind fun P => (storedPoints (K ^ 2) (pick P fun _ => true)).map fun points =>
    (points, Function.uncurry (guess P J K keep (preference test J) points)), fun c hc => ?_, fun φ hφ => ?_⟩
  · obtain ⟨P, hP, hc⟩ := Law.mem_support_bind.1 hc
    obtain ⟨points, -, rfl⟩ := Law.mem_support_map.1 hc
    exact small P (moderate P hP) points
  calc _ = versions.ex fun P => (signs fun _ => 0).ex fun c =>
            (signs (pick P c J)).ex φ * (scoredAt φ keep (pick P c)).ex (preference test J) := by
        refine (μ.ex_sub _ _).symm.trans (μ.ex_congr fun ω => ?_)
        refine Eq.trans ?_ (ex_rows_eq (coupling ω) fun target =>
          (signs (target J)).ex φ * (scoredAt φ keep target).ex (preference test J))
        exact ((Law.pi (rows ω)).ex_sub _ _).symm.trans
          (Law.ex_congr _ fun M => ex_scoredAt_sub hφ hJ (fun J u => M u J) test)
    _ ≤ _ := versions.ex_mono_support fun P hP => le_corr_guess J (moderate P hP) hK hJ hφ bounded
    _ ≤ _ := by
        rw [advantage_bind, ← add_assoc, ← card_univ, ← nsmul_eq_mul univ.card, ← sum_const]
        simp only [versions.ex_add, versions.ex_sum, versions.ex_div_const, versions.ex_const_mul]
        exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (defects J) (by positivity))) <|
          sum_le_sum fun J' _ => div_le_div_of_nonneg_right (by linarith [defects J']) (Nat.cast_nonneg _)

/-- Let a small test notice when the scored entries outside `keep` are replaced by fair signs. Then one predictor, which
is built from the test and not from the score, correlates with the score. -/
theorem predictor_of_test : ∃ K : ℕ, ∀ (U E Ω : Type) [Fintype U] [Fintype E] (Q Z : ℕ),
    100 ≤ Q → Fintype.card E ≤ Q → Q ≤ Z → Fintype.card U ≤ Z →
    ∀ (μ : Law Ω) (rows : Ω → U → Law (E → ℝ)) (keep : E → Prop),
      (∀ ω u, ∀ M ∈ (rows ω u).support, ∀ J, |M J| ≤ 1 / 2) → (∀ J, ¬ keep J → Reflectable μ rows Q J) →
    ∀ test : (E → Bool) → ℝ, Tossable Z test →
    ∃ Φ : ((U → Bool) → ℝ) → (U → Bool) → ℝ, Predictor (Z ^ K) Φ ∧ ∀ φ : (U → Bool) → ℝ, (∀ y, |φ y| ≤ 1) →
      (μ.bind fun ω => scoredTable (rows ω) φ fun _ => True).ex test + 0.01
        ≤ (μ.bind fun ω => scoredTable (rows ω) φ keep).ex test → 1 / (Q : ℝ) ^ 6 ≤ corr (Φ φ) φ := by
  obtain ⟨k, small⟩ := tossable_guess
  refine ⟨3 * k + 25, fun U E Ω _ _ Q Z hQ hE hQZ hU μ rows keep moderate reflect test htest => ?_⟩
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have cube : 4 * Z ≤ Z ^ 3 := pow_succ Z 2 ▸ Nat.mul_le_mul_right Z (Nat.pow_le_pow_left (show 2 ≤ Z by omega) 2)
  have error : Q / (4 * (Q ^ 3 : ℕ)) + Fintype.card E * (2 * Q / ((Q ^ 3) ^ 2 : ℕ)) ≤ 0.005 / (Q : ℝ) :=
    calc _ ≤ Q / (4 * (Q : ℝ) ^ 3) + Q * (2 * Q / (8 * (Q : ℝ) ^ 4)) := by
          push_cast
          refine add_le_add le_rfl (mul_le_mul (Nat.cast_le.2 hE) ?_ (by positivity) Q.cast_nonneg)
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          linarith [mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ Q ^ 2 by nlinarith only [hQ'])
            (pow_nonneg Q.cast_nonneg 4)]
      _ = 0.005 / Q * (100 / Q) := by field_simp; norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hQ' Q.cast_nonneg)
  -- In the hybrid number `i`, the first `i` entries are scored as well.
  let rank (J : E) : ℕ := Fintype.equivFin E J
  let hybrid (φ : (U → Bool) → ℝ) (i : ℕ) : ℝ :=
    (μ.bind fun ω => scoredTable (rows ω) φ fun J => keep J ∨ rank J < i).ex test
  have step (i : ℕ) : ∃ C : Law (Guesser U (StoredPoint E ((Q ^ 3) ^ 2))),
      (∀ c ∈ C.support, Tossable ((Z ^ 3) ^ k) c.2) ∧ ∀ φ : (U → Bool) → ℝ, (∀ y, |φ y| ≤ 1) →
        hybrid φ i - hybrid φ (i + 1) ≤ (Q ^ 3 : ℕ) * advantage C φ + 0.005 / Q := by
    by_cases changes : ∃ J, rank J = i ∧ ¬ keep J
    · obtain ⟨J, rfl, hJ⟩ := changes
      have prefers := (tossable_preference htest J).mono (show 2 * Z + 2 ≤ Z ^ 3 by omega)
      obtain ⟨C, hC, loss⟩ := hybrid_step (keep := fun J' => keep J' ∨ rank J' < rank J) (K := Q ^ 3)
        (by positivity) (by simpa using hJ) prefers.bounded moderate (reflect J hJ) fun P hP points =>
        small U E _ (Z ^ 3) (by omega) (Nat.pow_le_pow_left hQZ 3) (by omega) (by omega) P hP J _ _ points prefers
      have next (J' : E) : keep J' ∨ rank J' < rank J + 1 ↔ (keep J' ∨ rank J' < rank J) ∨ J' = J := by
        rw [Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, Equiv.apply_eq_iff_eq, or_assoc]
      exact ⟨C, hC, fun φ hφ => by simpa only [hybrid, next] using (loss φ hφ).trans (add_le_add le_rfl error)⟩
    · have next (J : E) : keep J ∨ rank J < i + 1 ↔ keep J ∨ rank J < i := by
        have := not_exists.1 changes J
        rw [Nat.lt_succ_iff_lt_or_eq]; tauto
      refine ⟨Law.pure (fun _ _ => true, fun _ => 0), ?_, fun φ _ => ?_⟩
      · simp only [Law.support_pure, mem_singleton, forall_eq]
        exact ⟨by simp, (RandomCirc.const _).mono (Nat.zero_le _)⟩
      · simp only [hybrid, next, sub_self, advantage, corr, Law.ex_pure, Law.ex_const, zero_mul]
        positivity
  choose C hC loss using step
  have steps : (range Q).Nonempty := nonempty_range_iff.2 (by omega)
  refine ⟨_, ⟨_, inferInstance, (unifOn (range Q) steps).bind C, ?_, fun c hc => ?_, fun _ _ _ => rfl⟩,
    fun φ hφ notices => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, ← pow_mul, ← pow_mul]
    exact (Nat.mul_le_mul (hE.trans hQZ) (Nat.pow_le_pow_left hQZ _)).trans
      (pow_succ' Z _ ▸ Nat.pow_le_pow_right (by omega) (by omega))
  · obtain ⟨i, -, hc⟩ := Law.mem_support_bind.1 hc
    exact (hC i c hc).mono (pow_mul Z 3 k ▸ Nat.pow_le_pow_right (by omega) (by omega))
  have last (J : E) : rank J < Q := (Fintype.equivFin E J).2.trans_le hE
  have total := sum_le_sum fun i (_ : i ∈ range Q) => loss i φ hφ
  rw [sum_range_sub' (hybrid φ), sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity), Nat.cast_pow] at total
  simp only [hybrid, last, or_true, Nat.not_lt_zero, or_false] at total
  show _ ≤ advantage _ φ
  rw [advantage_bind, ex_unifOn, card_range]
  calc 1 / (Q : ℝ) ^ 6 = 1 / (Q : ℝ) ^ 2 / (Q : ℝ) ^ 3 / Q := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀' (by positivity)).2 ?_) Q.cast_nonneg
  linarith [one_div_le_one_div_of_le (show (0 : ℝ) < 200 by norm_num) (show (200 : ℝ) ≤ Q ^ 2 by nlinarith only [hQ'])]

end CliqueToHypergraph
