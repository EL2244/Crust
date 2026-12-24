import Shared.Quantum.Entropy.Concavity
import Shared.Quantum.Mixed.Dilation
import Shared.Probability.Entropy.Fano

/-! # Classical information in a quantum state: the bounds of Holevo and Nayak -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder
variable {ι α β Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]

/-! ## Diagonal states are distributions -/

theorem vonNeumannEntropy_diagonal_mass [DecidableEq α] (μ : Law α) :
    vonNeumannEntropy (diagonal fun a => (μ.mass a : ℂ)) = μ.entropy := by rw [vonNeumannEntropy_diagonal, Law.entropy_eq_sum]

theorem mutualInformation_diagonal_mass [DecidableEq α] [DecidableEq β] (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInformation (diagonal fun p => ((μ.map fun ω => (X ω, Y ω)).mass p : ℂ)) = μ.mutualInfo X Y := by
  have first (ν : Law (α × β)) :
      traceRight (diagonal fun p => (ν.mass p : ℂ)) = diagonal fun a => ((ν.map Prod.fst).mass a : ℂ) := by
    ext a a'
    by_cases e : a = a' <;>
      simp [traceRight_apply, diagonal_apply, e, Law.mass_map, Law.pr, ν.ex_eq_sum_mass, Fintype.sum_prod_type_right]
  have second (ν : Law (α × β)) :
      traceLeft (diagonal fun p => (ν.mass p : ℂ)) = diagonal fun b => ((ν.map Prod.snd).mass b : ℂ) := by
    ext b b'
    by_cases e : b = b' <;> simp [traceLeft_apply, diagonal_apply, e, Law.mass_map, Law.pr, ν.ex_eq_sum_mass, Fintype.sum_prod_type]
  rw [mutualInformation, first, second, vonNeumannEntropy_diagonal_mass, vonNeumannEntropy_diagonal_mass,
    vonNeumannEntropy_diagonal_mass, Law.mutualInfo_eq]
  rfl

/-! ## Holevo's bound -/

section Holevo
variable {ρ : α → Op ι} {M : β → Op ι} (hρ : ∀ a, IsDensity (ρ a)) (hM : IsPOVM M) (μ : Law Ω) {X : Ω → α} {Y : Ω → β}
  (h : ∀ a b, (μ.pr fun ω => X ω = a ∧ Y ω = b) = μ.pr (X · = a) * expectation (M b) (ρ a))
include hρ hM h

/-- Holevo's bound, where `Y` is the outcome of the measurement `M` on the state `ρ X`. -/
theorem holevo : μ.mutualInfo X Y ≤
    vonNeumannEntropy (∑ a, μ.pr (X · = a) • ρ a) - ∑ a, μ.pr (X · = a) * vonNeumannEntropy (ρ a) := by
  classical
  have measured : onRight (fun σ => diagonal fun b => (M b * σ).trace) (controlled fun a => μ.pr (X · = a) • ρ a) =
      diagonal fun p => ((μ.map fun ω => (X ω, Y ω)).mass p : ℂ) := by
    rw [hM.isChannel.hasKraus.onRight_controlled]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [controlled_apply, diagonal_apply, Law.mass_map, Prod.mk.injEq, h, ite_and, Matrix.mul_smul, trace_smul,
      Complex.ofReal_mul, ofReal_expectation (hM.posSemidef b).1 (hρ a).isHermitian, Complex.real_smul]
  rw [← mutualInformation_controlled_smul _ hρ, ← mutualInformation_diagonal_mass, ← measured]
  exact hM.isChannel.mutualInformation_onRight_le (posSemidef_controlled fun a => (hρ a).posSemidef.smul ((μ.map X).mass_nonneg a))

/-- A measurement of a register of dimension `d` yields at most log₂ `d` bits. -/
theorem holevo_logb_card : μ.mutualInfo X Y ≤ Real.logb 2 (Fintype.card ι) :=
  (holevo hρ hM μ h).trans <|
    (sub_le_self _ (sum_nonneg fun a _ => mul_nonneg ((μ.map X).mass_nonneg a) (vonNeumannEntropy_nonneg (hρ a)))).trans
      (vonNeumannEntropy_le_logb_card (isDensity_sum (fun a _ => (μ.map X).mass_nonneg a) (μ.map X).sum_mass fun a _ => hρ a))

end Holevo

/-! ## Random access codes -/

/-- Mixing two states that can be told apart with error `ε` adds at least 1 − h(ε) bits of entropy. -/
theorem one_sub_binaryEntropy_le {ρ M : Bool → Op ι} (hρ : ∀ a, IsDensity (ρ a)) (hM : IsPOVM M) {ε : ℝ} (half : ε ≤ 1 / 2)
    (error : ∀ a, expectation (M (!a)) (ρ a) ≤ ε) :
    1 - binaryEntropy ε ≤ vonNeumannEntropy (∑ a, (2⁻¹ : ℝ) • ρ a) - ∑ a, 2⁻¹ * vonNeumannEntropy (ρ a) := by
  have total (a) : expectation (M true) (ρ a) + expectation (M false) (ρ a) = 1 := by
    rw [← (hρ a).re_trace, ← hM.sum_expectation, Fintype.sum_bool]
  obtain ⟨μ, hμ⟩ : ∃ μ : Law (Bool × Bool), ∀ φ, μ.ex φ = ∑ a, ∑ b, 2⁻¹ * expectation (M b) (ρ a) * φ (a, b) :=
    ⟨.ofFinset univ (fun p => 2⁻¹ * expectation (M p.2) (ρ p.1))
      (fun p _ => mul_nonneg (by norm_num) (expectation_nonneg (hM.posSemidef _) (hρ _).posSemidef))
      (by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; linarith [total true, total false]),
      fun φ => by rw [Law.ex_ofFinset, Fintype.sum_prod_type]⟩
  have fair (a : Bool) : μ.pr (·.1 = a) = 2⁻¹ := by
    rw [Law.pr, hμ]; cases a <;> simp <;> linarith [total true, total false]
  have bound := holevo hρ hM μ (X := Prod.fst) (Y := Prod.snd) fun a b => by
    rw [fair, Law.pr, hμ]; cases a <;> cases b <;> simp
  have one : (μ.map Prod.fst).entropy = 1 := by
    simp only [Law.entropy_eq_sum, Law.mass_map, fair, Fintype.sum_bool, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    norm_num
  have wrong : (μ.pr fun p => p.2 ≠ p.1) ≤ ε := by
    have h₁ : expectation (M false) (ρ true) ≤ ε := error true
    have h₀ : expectation (M true) (ρ false) ≤ ε := error false
    rw [Law.pr, hμ]; simp; linarith
  have fano := (μ.fano_bit Prod.fst Prod.snd Fintype.card_bool fun b => b).trans
    (binaryEntropy_le_binaryEntropy (μ.pr_nonneg _) wrong half)
  simp only [fair, Law.mutualInfo, one] at bound
  linarith

/-- Nayak's bound: if any one of the `n` bits of `x` can be read from `ρ x` with error at most `ε`, then the register has at least
n (1 − h(ε)) qubits. -/
theorem nayak {ρ : (α → Bool) → Op ι} {M : α → Bool → Op ι} (hρ : ∀ x, IsDensity (ρ x)) (hM : ∀ i, IsPOVM (M i)) {ε : ℝ}
    (half : ε ≤ 1 / 2) (error : ∀ x i, expectation (M i (!x i)) (ρ x) ≤ ε) :
    Fintype.card α * (1 - binaryEntropy ε) ≤ Real.logb 2 (Fintype.card ι) := by
  classical
  -- Average over the bits in `T`, one at a time. The other bits can still be read.
  have average (T : Finset α) : ∀ x : α → Bool, ∃ σ : Op ι, IsDensity σ ∧ (∀ i ∉ T, expectation (M i (!x i)) σ ≤ ε) ∧
      T.card * (1 - binaryEntropy ε) ≤ vonNeumannEntropy σ := by
    induction T using Finset.induction_on with
    | empty => exact fun x => ⟨ρ x, hρ x, fun i _ => error x i, by simpa using vonNeumannEntropy_nonneg (hρ x)⟩
    | insert j T hj ih =>
      intro x
      choose σ density readable entropy using fun b => ih (Function.update x j b)
      refine ⟨∑ b, (2⁻¹ : ℝ) • σ b, isDensity_sum (fun _ _ => by norm_num) (by norm_num) fun b _ => density b, fun i hi => ?_, ?_⟩
      · rw [mem_insert, not_or] at hi
        have each (b) : expectation (M i (!x i)) (σ b) ≤ ε := by simpa only [Function.update_of_ne hi.1] using readable b i hi.2
        simp only [Fintype.sum_bool, expectation_add_right, expectation_smul_right]
        linarith [each true, each false]
      · have gain := one_sub_binaryEntropy_le density (hM j) half fun b => by simpa using readable b j hj
        rw [Fintype.sum_bool fun b => 2⁻¹ * vonNeumannEntropy (σ b)] at gain
        rw [card_insert_of_notMem hj, Nat.cast_succ]
        linarith [entropy true, entropy false]
  obtain ⟨σ, density, -, entropy⟩ := average univ fun _ => false
  exact entropy.trans (vonNeumannEntropy_le_logb_card density)

end Shared.Quantum
