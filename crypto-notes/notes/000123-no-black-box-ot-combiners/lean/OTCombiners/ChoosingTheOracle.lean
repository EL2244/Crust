import OTCombiners.Attack
import Shared.LinearAlgebra.Growth
/-!
# Choosing one oracle (Section 7)

Theorem 6.1 holds on average over the oracle, at each security parameter. So by the reverse Fatou lemma, a set of
oracles that is not null is attacked at infinitely many. As in Remark 7.2, only the injections are fixed, and the
average over `H` remains.
-/
noncomputable section
namespace OTCombiners
open Filter MeasureTheory Shared

/-- A form of the reverse Fatou lemma. If random variables are bounded above and have means at least `b > a`, then with
positive probability infinitely many of them exceed `a`. -/
theorem reverse_fatou {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    {a b M : ℝ} (hX : ∀ n, Integrable (X n) μ) (bounded : ∀ n x, X n x ≤ M) (large : ∀ n, b ≤ ∫ x, X n x ∂μ)
    (lt : a < b) : ∃ᵐ x ∂μ, ∃ᶠ n in atTop, a < X n x := by
  intro small
  have limit : Tendsto (fun n => ∫ x, max (X n x) a ∂μ) atTop (nhds (∫ _, a ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => |M| + |a|) (fun n => ((hX n).sup (integrable_const a)).1)
      (integrable_const _) (fun n => .of_forall fun x => by rw [Real.norm_eq_abs]; grind)
      (small.mono fun x h => tendsto_nhds_of_eventually_eq (by simpa using h))
  have above (n : ℕ) : b ≤ ∫ x, max (X n x) a ∂μ :=
    (large n).trans (integral_mono (hX n) ((hX n).sup (integrable_const a)) fun _ => le_max_left _ _)
  exact lt.not_ge (by simpa using ge_of_tendsto' limit above)

theorem OT.insecurity_le_two {s : Shape} (P : OT s) (Z : Party → View → Bool) (κ : ℕ) : P.insecurity Z κ ≤ 2 := by
  have advantage (p : Party) : P.advantage p (Z p) κ ≤ 1 - 1 / 2 := sub_le_sub_right (Law.pr_le_one _ _) _
  have error : P.error κ ≤ 1 := Law.pr_le_one _ _
  rw [insecurity]
  linarith [advantage .alice, advantage .bob]

/-- Against a protocol with polynomially many queries there are two adversaries with polynomially many queries such
that, for a set of oracles that is not null, one of them has a constant advantage, or the protocol a constant error, at
infinitely many security parameters. -/
theorem attack_often_succeeds {m : ℕ} (owner : Fin m → Party) {s : Shape} {K : ℕ → Type} [∀ κ, Finite (K κ)]
    {P : ∀ κ, World (Prod.snd : Fin m × ℕ → ℕ) × (K κ → Bool) → OT s} {t : ℕ → ℕ} (poly : PolyBounded t)
    (few : ∀ κ, FewQueries (P κ) κ (t κ)) :
    ∃ (Z : ∀ κ, World (Prod.snd : Fin m × ℕ → ℕ) × (K κ → Bool) → Party → View → Bool) (q : ℕ → ℕ),
      PolyBounded q ∧ (∀ κ p v, Computes (withHash fun i => owner i.1 = p) (fun w => Z κ w p v) (q κ)) ∧
      ∃ᵐ π ∂randomWorld, ∃ p, ∃ᶠ κ in atTop, 1 / 5 ≤ (unif (K κ → Bool)).ex fun H =>
        (P κ (π, H)).advantage p (Z κ (π, H) p) κ + (P κ (π, H)).error κ := by
  replace few (κ : ℕ) : FewQueries (P κ) κ (t κ + 6000) :=
    have le := Nat.le_add_right (t κ) 6000
    ⟨(few κ).messages.trans le, fun v hv => ((few κ).next v hv).mono le, fun v hv => ((few κ).output v hv).mono le⟩
  choose Z queries onAverage using fun κ => attack owner (Nat.succ_pos _) (few κ)
  refine ⟨Z, fun κ => (m + 1) * (3 * (t κ + 6000)) ^ 51,
    .mul (.const _) (.pow (.mul (.const 3) (poly.add (.const 6000))) 51), queries, ?_⟩
  -- The sum `α + β + e` is at most 2 and has mean at least 9/20, so it often exceeds 2/5.
  have loss (κ : ℕ) : 1 / 2 - 300 / 6000 ≤ 1 / 2 - 300 / ((t κ + 6000 : ℕ) : ℝ) := by gcongr; simp
  refine (reverse_fatou (a := 2 / 5) (fun κ => ((few κ).isLocallyConstant_insecurity (queries κ)).integrable)
    (fun κ π => Law.ex_le_const _ fun H => OT.insecurity_le_two _ _ _) (fun κ => (loss κ).trans (onAverage κ))
    (by norm_num)).mono fun π often => ?_
  -- One of `α + e` and `β + e` is at least 1/5 infinitely often.
  refine Party.exists_iff.2 (frequently_or_distrib.1 (often.mono fun κ h => ?_))
  have : 0 ≤ (unif (K κ → Bool)).ex fun H => (P κ (π, H)).error κ := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  simp only [OT.insecurity, Law.ex_add] at h ⊢
  by_contra! small
  linarith [small.1, small.2]

end OTCombiners
