import LinearLength.Attacks.LowNoise.Algorithm
import LinearLength.Attacks.LowNoise.Soundness
import LinearLength.Attacks.Tests
import LinearLength.Statements.Sections
import Shared.Algebra.Fields.Subfields

/-!
# Low noise (Theorem 5.1)

If there are more multipliers than errors, then the multipliers alone tell noisy equations from random ones. The files
in `LowNoise/` define the test, and show that it accepts whenever there are few errors, that it rarely accepts random
equations, and that it takes polynomial time. Here we choose its field and its threshold.
-/

noncomputable section

namespace LinearLength
open Complexity Filter Finset Real LowNoise

/-- Some circuit of size `S` accepts all equations that can be solved with at most a fraction `η` of errors, but accepts
random equations with probability at most `exp (-M)`. -/
def HasRobustTest (H : Triples) (K : Type) [Field K] [Finite K] [Bits K] (η : ℝ) (S : ℕ) : Prop :=
  ∃ test : (H.Edge → Equation K) → F2, HasCirc test S ∧ (∀ x y, #(errors H x y) ≤ η * H.M → test y = 1) ∧
    (randomEquations H (nonzero K)).pr (test · = 1) ≤ exp (-H.M)

/-- A test that tolerates a fraction `η'` of errors succeeds at every smaller noise rate. -/
theorem separates_of_tolerates {η η' : ℝ} (nonneg : 0 ≤ η) (smaller : η < η') :
    ∃ a > 0, ∀ {K : Type} [Field K] [Finite K] {H : Triples} {accepts : (H.Edge → Equation K) → Prop},
      (∀ x y, #(errors H x y) ≤ η' * H.M → accepts y) → (randomEquations H (nonzero K)).pr accepts ≤ exp (-H.M) →
        Separates H (nonzero K) η accepts (exp (-(a * H.M))) := by
  have gap : 0 < η' - η := sub_pos.2 smaller
  refine ⟨min (2 * (η' - η) ^ 2) 1, by positivity, fun {_ _ _ H _} complete sound => ⟨fun x => ?_, sound.trans ?_⟩⟩
  · refine ((Law.pr_mono _ fun y rejects => ?_).trans (pr_many_errors H _ x nonneg gap.le)).trans ?_
    · rw [add_sub_cancel]
      exact le_of_not_ge (mt (complete x y) rejects)
    · exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ..) H.M.cast_nonneg))
  · exact exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_left H.M.cast_nonneg (min_le_right ..)))

variable (F : Type) [Field F] [Fintype F] [CharP F 2] {n : ℕ} {γ ρ η : ℝ}

namespace LowNoise

/-- Some finite field contains both `F` and the field with `2 ^ n` elements. -/
theorem exists_common_field (n : ℕ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Finite Ω) (_ : Algebra F Ω), Nonempty (Algebra (GF n) Ω) := by
  obtain ⟨k, -, small⟩ := FiniteField.card F 2
  obtain ⟨l, -, large⟩ := FiniteField.card (GF n) 2
  let Ω := FiniteField.ExtensionOfDegree F l
  obtain ⟨φ⟩ : Nonempty (GF n →+* Ω) := FiniteField.nonempty_ringHom_of_card_eq_pow (n := k)
    (by rw [FiniteField.card_extension F l.ne_zero, small, large, pow_right_comm])
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, ⟨φ.toAlgebra⟩⟩

/-- The condition under which the test with threshold `τ` rejects random equations. It says, roughly, that `n ε` exceeds
`log q`, where `ε = (1 - 3 ρ) τ / 2`. -/
def EnoughBits (n : ℕ) (ρ τ : ℝ) : Prop := logb 2 (Fintype.card F) + 4 ≤ (n - 1) * ((1 - 3 * ρ) * τ / 2)

omit [CharP F 2] in
/-- With any threshold between `0` and `γ - η`, the test errs with probability `exp (-Ω(M))` once `n` is large. -/
theorem eventually_separates (rate : ρ < 1 / 3) (nonneg : 0 ≤ η) (low : η < γ) :
    ∃ τ : ℚ, ∃ a > 0, ∀ᶠ n in atTop, ∀ (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra (GF n) Ω] {H : Triples}
      {T : LinearCode F H.Edge} {L}, H.HasLocalCodes T L γ ρ →
        Separates H (nonzero (GF n)) η (Accepts Ω H T L τ) (exp (-(a * H.M))) := by
  obtain ⟨τ, pos, room⟩ := exists_rat_btwn (sub_pos.2 low)
  obtain ⟨a, a_pos, separates⟩ := separates_of_tolerates nonneg (lt_sub_comm.1 room)
  have ε_pos : 0 < (1 - 3 * ρ) * τ / 2 := half_pos (mul_pos (by linarith) pos)
  have large : ∀ᶠ n in atTop, EnoughBits F n ρ τ := by
    simp only [EnoughBits, ← div_le_iff₀ ε_pos, le_sub_iff_add_le]
    exact tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  exact ⟨τ, a, a_pos, large.mono fun n bits Ω _ _ _ _ _ _ codes =>
    separates (fun _ _ => accepts_of_few_errors Ω codes) (pr_accepts_le_exp Ω codes rate pos bits)⟩

end LowNoise

/-- **Theorem 5.1.** -/
theorem low_noise_test : LowNoiseTest := by
  intro f ρ η γ rate nonneg low
  obtain ⟨τ, a, pos, separates⟩ := eventually_separates (GF f) rate nonneg low
  refine ⟨a, pos, separates.mono fun n separates => ?_⟩
  obtain ⟨Ω, _, _, _, ⟨_⟩⟩ := exists_common_field (GF f) n
  refine ⟨accepted (GF f) (GF n) Ω τ, polyDecidable_accepted τ, fun M N triple distinct T L codes => ?_⟩
  replace separates := separates Ω codes
  rw [Hypergraph.M, Fintype.card_fin] at separates
  simp only [accepted, Set.mem_ofPred_eq, exists_prop_of_true distinct]
  exact ⟨separates.le_pr_noisy, separates.random⟩

/-- Theorem 5.1 for circuits, which have the triples and the codes built in. -/
theorem eventually_hasTest_of_localCodes (rate : ρ < 1 / 3) (nonneg : 0 ≤ η) (low : η < γ) :
    ∃ a > 0, ∀ᶠ n in atTop, ∃ c : ℕ, ∀ (H : Triples) (T : LinearCode F H.Edge) L,
      Fintype.card H.Unknown ≤ H.M → H.HasLocalCodes T L γ ρ →
        HasTest H (nonzero (GF n)) η ((H.M + 2) ^ c) (exp (-(a * H.M))) := by
  obtain ⟨τ, a, pos, separates⟩ := eventually_separates F rate nonneg low
  refine ⟨a, pos, separates.mono fun n separates => ?_⟩
  obtain ⟨Ω, _, _, _, ⟨_⟩⟩ := exists_common_field F n
  refine (exists_circuit F Ω n τ).imp fun c circuits H T L few codes => ?_
  obtain ⟨test, circuit, computes⟩ := circuits ⟨H, T, L, few⟩
  exact ⟨test, circuit, computes ▸ separates Ω codes⟩

/-- The same, with the bound on `n` spelled out, and for errors that need not be random. -/
theorem exists_robustTest_of_localCodes {τ : ℚ} (rate : ρ < 1 / 3) (pos : (0 : ℝ) < τ) (bits : EnoughBits F n ρ τ)
    (room : η ≤ γ - τ) : ∃ c : ℕ, ∀ (H : Triples) (T : LinearCode F H.Edge) L,
      Fintype.card H.Unknown ≤ H.M → H.HasLocalCodes T L γ ρ → HasRobustTest H (GF n) η ((H.M + 2) ^ c) := by
  obtain ⟨Ω, _, _, _, ⟨_⟩⟩ := exists_common_field F n
  refine (exists_circuit F Ω n τ).imp fun c circuits H T L few codes => ?_
  obtain ⟨test, circuit, computes⟩ := circuits ⟨H, T, L, few⟩
  refine ⟨test, circuit, fun x y few_errors => (congrFun computes y).mpr ?_, ?_⟩
  · exact accepts_of_few_errors Ω codes (few_errors.trans (mul_le_mul_of_nonneg_right room H.M.cast_nonneg))
  · exact computes ▸ pr_accepts_le_exp Ω codes rate pos bits

end LinearLength
