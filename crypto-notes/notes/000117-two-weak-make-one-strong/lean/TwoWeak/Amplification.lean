import TwoWeak.Cascade.Asymptotic
import TwoWeak.Circuits.Offsets
import TwoWeak.Circuits.UnitaryAccess
import TwoWeak.Concentration.Offsets
import TwoWeak.Models.UniformTests
import TwoWeak.Product.NonUniform
import TwoWeak.Product.Uniform
import TwoWeak.Programs.Constructions
import TwoWeak.Uniform.Offsets
import TwoWeak.Unitaries.Concentration

/-!
# Advantages multiply

Theorems 6.1 and 6.2 have the same two steps. A distinguisher accepts almost all elements with about the same probability: for
unitaries this is automatic, and for functions and ciphers it holds on average over the whitening keys. Against such a
distinguisher, advantages multiply.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Equiv Filter Programs Shared
variable {setting : Setting} {n ℓ m : ℕ → ℕ} {ε : ℕ → ℝ}

section AnyGroup
variable {Name : Type} {G : ℕ → Type} [∀ κ, Group (G κ)] [∀ κ, TopologicalSpace (G κ)] {A : ∀ κ, Access Name (G κ)}
  {F : Family G} {p : ∀ κ, G κ → ℝ}

/-- A deviation of at most `poly / N ^ γ` is negligible. -/
theorem IsConcentrated.of_le (lawful : ∀ κ, (A κ).IsLawful) (continuous : ∀ κ, Continuous (p κ)) (hn : IsBlockLength n) {c : ℕ → ℕ}
    (poly : PolyBounded c) {γ : ℝ} (pos : 0 < γ) (le : ∀ κ, 2 ≤ n κ → (A κ).deviation (p κ) ≤ c κ / (2 ^ n κ : ℝ) ^ γ) :
    IsConcentrated A p := by
  refine ((hn.negligible_rpow pos).poly_mul poly).of_le ((hn.eventually_ge 2).mono fun κ large => ?_)
  have nonneg : 0 ≤ (A κ).deviation (p κ) :=
    (lawful κ).mean.const_le (((continuous κ).sub continuous_const).max continuous_const) fun _ => le_max_right ..
  rw [abs_of_nonneg nonneg, mul_one_div]
  exact le κ large

/-- All that the reductions use of an access model. Its oracles are unitary and its mean is invariant, and the oracles of a
product can be built from those of the factors, both by a small circuit and by a uniform algorithm. -/
structure IsComposable (A : ∀ κ, Access Name (G κ)) : Prop where
  lawful : ∀ κ, (A κ).IsLawful
  wiring : ∀ κ, (A κ).AllowsWiring
  uniform : IsUniformAccess A
  products : SimulatesProducts A

/-- Proposition 8.10, for any such access model. -/
theorem IsComposable.advantage_product [Coded Name] [∀ κ, ContinuousMul (G κ)] (access : IsComposable A)
    (params : Parameters n m ε) (weak : F.IsPseudorandom A setting ε) (test : IsEfficientTest A setting p)
    (concentrated : IsConcentrated A p) : (F.product m).advantage A p ≲ fun κ => ε κ ^ m κ := by
  rw [show (F.product m).advantage A p = fun κ => (A κ).advantage (power (law (F.member κ)) (m κ)) (p κ) from
    funext fun κ => congrArg ((A κ).advantage · (p κ)) (law_prod_ofFn (F.member κ) (m κ))]
  cases setting with
  | uniform => exact advantage_power_uniform access.lawful access.uniform access.products params weak test concentrated
  | nonUniform =>
    have := access.uniform.finite
    have arity (a : Name) := polyBounded_of_pbound (access.uniform.arity a).ptime.pbound
    exact advantage_power_nonUniform access.lawful access.wiring arity params weak test concentrated

end AnyGroup

theorem isComposable_unitaries (S : Set UnitaryOracle) (hn : PolyTime n) : IsComposable (unitaries S n) :=
  ⟨fun _ => isLawful_unitaryAccess S _, fun _ => allowsWiring_unitaryAccess S _,
    isUniformAccess_unitary S hn, simulatesProducts_unitary S hn⟩

theorem isComposable_functions (hn : PolyTime n) (hℓ : PolyTime ℓ) : IsComposable fun κ => functionGroupAccess (n κ) (ℓ κ) :=
  ⟨fun _ => isLawful_functionGroupAccess _ _, fun _ => allowsWiring_functionGroupAccess _ _,
    isUniformAccess_functionGroup hn hℓ, simulatesProducts_functionGroup hn hℓ⟩

theorem isComposable_ciphers (sides : Sides) (hn : PolyTime n) : IsComposable (ciphers sides n) :=
  ⟨fun _ => isLawful_permutationAccess sides _, fun _ => allowsWiring_permutationAccess sides _,
    isUniformAccess_permutation sides hn, simulatesProducts_permutation sides hn⟩

/-! ## Unitaries -/

theorem isConcentrated_unitaries {S p} (hn : IsBlockLength n) (test : IsEfficientTest (unitaries S n) setting p) :
    IsConcentrated (unitaries S n) p := by
  obtain ⟨Q, poly, test⟩ := test.nonUniform
  refine .of_le (fun _ => isLawful_unitaryAccess ..) (fun κ => (test κ).continuous (isLawful_unitaryAccess ..)) hn
    (c := fun κ => 9 * Q κ) (by fun_prop) one_half_pos fun κ large =>
      (concentration_for_unitaries _ _ _ _ _ large (test κ)).trans ?_
  have four : (2 : ℝ) ^ 2 ≤ 2 ^ n κ := pow_le_pow_right₀ one_le_two large
  have root : √(2 ^ n κ) ≤ 2 * √(2 ^ n κ - 2) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith⟩
  rw [← Real.sqrt_eq_rpow, div_le_div_iff₀ (Real.sqrt_pos.2 (by linarith)) (by positivity), Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left root (Q κ).cast_nonneg, mul_nonneg (Q κ).cast_nonneg (Real.sqrt_nonneg (2 ^ n κ - 2))]

/-- **Theorem 6.1.** -/
theorem product_of_unitaries : ProductOfUnitaries := by
  intro setting S n m ε U params weak
  have access := isComposable_unitaries S params.blockLength.polyTime
  exact ⟨weak.efficient.product access.uniform access.products params.m_polyTime,
    fun p test => access.advantage_product params weak test (isConcentrated_unitaries params.blockLength test)⟩

/-- If `ε = 1 - 1/d`, then `d (κ + 1)` factors bring the advantage below `exp (-κ)`. -/
theorem weak_unitaries_suffice : WeakUnitariesSuffice := by
  intro setting S n c U hn weak
  have pos (κ : ℕ) : 1 ≤ κ ^ c + c := by cases c <;> simp [Nat.succ_le_iff]
  have one_le (κ : ℕ) : (1 : ℝ) ≤ κ ^ c + c := by exact_mod_cast pos κ
  have params : Parameters n (fun κ => (κ ^ c + c) * (κ + 1)) fun κ => 1 - 1 / (κ ^ c + c) :=
    ⟨hn, by polytime, fun κ => Nat.mul_pos (pos κ) κ.succ_pos, fun κ => sub_nonneg.2 (div_le_self zero_le_one (one_le κ)),
      fun κ => sub_le_self 1 (by positivity)⟩
  obtain ⟨efficient, secure⟩ := product_of_unitaries _ _ _ _ _ U params weak
  refine ⟨_, params.m_polyTime, efficient, fun p test => (secure p test).trans ⟨_, .exp_neg_rpow one_pos, fun κ => ?_⟩⟩
  refine (pow_le_pow_left₀ (params.ε_nonneg κ) (Real.one_sub_le_exp_neg _) _).trans ?_
  have nonzero := (one_pos.trans_le (one_le κ)).ne'
  rw [← Real.exp_nat_mul, Pi.zero_apply, zero_add, Real.rpow_one, Real.exp_le_exp]
  push_cast
  rw [mul_neg, mul_one_div, mul_div_cancel_left₀ _ nonzero]
  linarith

/-! ## Whitening keys

A distinguisher against a whitened construction becomes one against the plain product by drawing the whitening keys itself. That
does not change how often it accepts a uniform element. -/

/-- The paper's `p°` for functions. -/
def averageOverInput (p : ∀ κ, (Block (n κ) → Block (ℓ κ)) → ℝ) (κ : ℕ) (f : Block (n κ) → Block (ℓ κ)) : ℝ :=
  (unif (Block (n κ))).ex fun u => p κ (withOffset u f)

/-- The paper's `p°` for ciphers. -/
def averageOverEnds (p : ∀ κ, Perm (Block (n κ)) → ℝ) (κ : ℕ) (π : Perm (Block (n κ))) : ℝ :=
  (unif (Block (n κ) × Block (n κ))).ex fun u => p κ (withOffsets u.1 u.2 π)

theorem advantage_whitenInput (f : Family fun κ => Block (n κ) → Block (ℓ κ)) (p) :
    f.whitenInput.advantage (functions n ℓ) p = f.advantage (functions n ℓ) (averageOverInput p) := by
  refine funext fun κ => congrArg abs (congrArg₂ _ ((ex_unif_pair _).trans (Law.ex_comm ..)) (Eq.trans ?_ (Law.ex_comm ..)))
  exact (Law.ex_const ..).symm.trans <| Law.ex_congr _ fun u =>
    (ex_unif_equiv ((Equiv.addRight u).symm.arrowCongr (.refl (Block (ℓ κ)))) (p κ)).symm

theorem advantage_whitenEnds (π : Family fun κ => Perm (Block (n κ))) (sides p) :
    π.whitenEnds.advantage (ciphers sides n) p = π.advantage (ciphers sides n) (averageOverEnds p) := by
  refine funext fun κ => congrArg abs (congrArg₂ _ ((ex_unif_pair _).trans (Law.ex_comm ..)) ?_)
  rw [permutationAccess_mean]
  exact (Law.ex_const ..).symm.trans <| Eq.trans
    (Law.ex_congr _ fun u => (isInvariantMean_unif.invariant (f := p κ) continuous_of_discreteTopology _ _).symm) (Law.ex_comm ..)

theorem isConcentrated_averageOverInput {p} (hn : IsBlockLength n) (hℓ : PolyBounded ℓ)
    (test : IsEfficientTest (functions n ℓ) setting p) :
    IsConcentrated (fun κ => functionGroupAccess (n κ) (ℓ κ)) (averageOverInput p) := by
  obtain ⟨Q, poly, test⟩ := test.nonUniform
  exact .of_le (fun _ => isLawful_functionGroupAccess ..) (fun _ => continuous_of_discreteTopology) hn
    (c := fun κ => 28 * Q κ ^ 2 * ℓ κ ^ 2) (by fun_prop) (γ := 1 / 3) (by norm_num)
    fun κ _ => (concentration_for_functions _ _ _ _ _ (test κ)).trans_eq (by push_cast; rfl)

theorem isConcentrated_averageOverEnds {sides p} (hn : IsBlockLength n) (test : IsEfficientTest (ciphers sides n) setting p) :
    IsConcentrated (ciphers sides n) (averageOverEnds p) := by
  obtain ⟨Q, poly, test⟩ := test.nonUniform
  have length := polyBounded_of_pbound hn.polyTime.ptime.pbound
  exact .of_le (fun _ => isLawful_permutationAccess ..) (fun _ => continuous_of_discreteTopology) hn
    (c := fun κ => 60000 * Q κ ^ 2 * n κ ^ 4) (by fun_prop) (γ := 1 / 3) (by norm_num)
    fun κ large => (concentration_for_permutations _ _ _ _ _ large (test κ)).trans_eq (by push_cast; rfl)

/-- XOR is the product in the group of functions. -/
theorem advantage_xor (f : Family fun κ => Block (n κ) → Block (ℓ κ)) (p) : (f.xor m).advantage (functions n ℓ) p =
    (Family.product (G := fun κ => FunctionGroup (n κ) (ℓ κ)) f m).advantage (fun κ => functionGroupAccess (n κ) (ℓ κ)) p := by
  funext κ
  simp only [Family.advantage, ← List.sum_ofFn]
  rfl

/-- **Proposition 8.10.** -/
theorem advantages_multiply : AdvantagesMultiply := by
  intro setting n m ε params
  have hn := params.blockLength.polyTime
  refine ⟨fun ℓ f p hℓ weak test concentrated => ?_, fun sides π p => (isComposable_ciphers sides hn).advantage_product params,
    fun S U p => (isComposable_unitaries S hn).advantage_product params⟩
  rw [advantage_xor]
  exact (isComposable_functions hn hℓ).advantage_product params weak test concentrated

/-- **Theorem 6.2(a).** -/
theorem whitened_xor : WhitenedXor := by
  intro setting n ℓ m ε f params hℓ weak
  have hn := params.blockLength.polyTime
  refine ⟨(weak.efficient.xor hn hℓ params.m_polyTime).whitenInput hn hℓ, fun p test => ?_⟩
  have averaged : IsEfficientTest (functions n ℓ) setting (averageOverInput p) := by
    cases setting
    exacts [test.ex_withOffset_uniform hn hℓ, test.ex_withOffset_nonUniform (polyBounded_of_pbound hn.ptime.pbound)]
  rw [advantage_whitenInput, advantage_xor]
  exact (isComposable_functions hn hℓ).advantage_product params weak averaged
    (isConcentrated_averageOverInput params.blockLength (polyBounded_of_pbound hℓ.ptime.pbound) test)

/-- **Theorem 6.2(b).** -/
theorem whitened_cascade : WhitenedCascade := by
  intro setting sides n m ε π params weak
  have hn := params.blockLength.polyTime
  have access := isComposable_ciphers sides hn
  refine ⟨(weak.efficient.product access.uniform access.products params.m_polyTime).whitenEnds hn, fun p test => ?_⟩
  have averaged : IsEfficientTest (ciphers sides n) setting (averageOverEnds p) := by
    cases setting
    exacts [test.ex_withOffsets_uniform hn, test.ex_withOffsets_nonUniform (polyBounded_of_pbound hn.ptime.pbound)]
  rw [advantage_whitenEnds]
  exact access.advantage_product params weak averaged (isConcentrated_averageOverEnds params.blockLength test)

/-! ## No whitening keys -/

/-- **Theorem 6.3.** Its security is the subject of the folder `Cascade`. -/
theorem plain_cascade : PlainCascade := fun sides _ _ _ _ params weak =>
  have hn := params.blockLength.polyTime
  ⟨weak.efficient.product (isUniformAccess_permutation sides hn) (simulatesProducts_permutation sides hn) params.m_polyTime,
    plain_cascade_secure params weak⟩

end TwoWeak
