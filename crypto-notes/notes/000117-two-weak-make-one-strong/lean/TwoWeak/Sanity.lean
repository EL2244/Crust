import TwoWeak.Adaptive.Compact
import TwoWeak.Adaptive.Finite
import TwoWeak.Examples.Attacks
import TwoWeak.Models.DiamondNorm
import TwoWeak.Models.Unbounded
import TwoWeak.Models.UniformTests
import TwoWeak.Programs.ClassicalFamilies
import TwoWeak.Programs.Constructions
import TwoWeak.Shuffle.Simulation
import TwoWeak.Statements
import TwoWeak.Tightness.Unitaries
import TwoWeak.Tightness.Whitening
import TwoWeak.Uniform.ClassicalQueries
import Shared.Probability.Measure.Distance
import Shared.Quantum.Queries.Search

/-!
# Tests of the definitions

These theorems answer the questions that a reader of `Definitions` and `Statements` may have: whether the definitions mean what
they say, whether the hypotheses can be met, and whether broken objects fail them.
-/

noncomputable section
namespace TwoWeak.Sanity
open Complexity Cryptography Equiv Function Matrix MeasureTheory Shared Shared.Quantum

/-! ## Compact groups -/

section
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Fintype X] [DecidableEq X]

/-- `haar G` is a probability measure that is invariant on both sides. -/
theorem haar_is_uniform : IsProbabilityMeasure (haar G) ∧ (haar G).IsMulLeftInvariant ∧ (haar G).IsMulRightInvariant :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The integral in the conclusion of Theorem 4.2 exists, even if the group has no countable base. -/
theorem acceptance_is_integrable (ρ : UnitaryRep G X) (continuous : Continuous ρ) (μ₁ μ₂ : Measure G) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (D : QueryAlgorithm ((Unit ⊕ X ⊕ X) ⊕ Unit ⊕ X ⊕ X) Bool) :
    Integrable (fun (g₁, g₂) => D.acceptance (withInverse (withConjugate (ρ (g₁⁻¹ * g₂))))) (μ₁.prod μ₂) :=
  have ⟨_, first⟩ := exists_agreesWith continuous.matrix_elem μ₁ 0
  have ⟨_, second⟩ := exists_agreesWith continuous.matrix_elem μ₂ 0
  ((hasDegree_acceptance (hasDegree_withInverse (completed ρ)) D le_rfl).integrable (first.cascade second).measurable).re

/-- So does the integral in the conclusion of Corollary 4.6. -/
theorem acceptance_is_integrable_for_products (ρ : UnitaryRep G X) (continuous : Continuous ρ) (μ : Measure G)
    [IsProbabilityMeasure μ] (m : ℕ) (D : QueryAlgorithm ((Unit ⊕ X ⊕ X) ⊕ Unit ⊕ X ⊕ X) Bool) :
    Integrable (fun (g, h) => D.acceptance (withInverse (withConjugate (ρ ((List.ofFn g).prod⁻¹ * (List.ofFn h).prod)))))
      ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin m => μ)) :=
  have ⟨_, one⟩ := exists_agreesWith continuous.matrix_elem μ 0
  ((hasDegree_acceptance (hasDegree_withInverse (completed ρ)) D le_rfl).integrable
    ((one.power m).cascade (one.power m)).measurable).re

end

/-! ## Queries -/

/-- The sum of two blocks is their XOR. -/
theorem sum_is_xor {n : ℕ} (x y : Block n) (i : Fin n) : (x + y) i = (x i ^^ y i) := rfl

/-- `NonAdaptivityIsASymmetry` covers a choice, in superposition, among in-place and standard queries in both directions. -/
theorem every_query_has_degree_one (n : ℕ) : DegreeIn (fun π : Perm (Block n) => ⇑π) 1
    fun π => either (withInverse (inPlaceOracle π)) (standardOracle (Quantum.bothWays π)) :=
  have inPlace := degreeIn_inPlaceOracle fun π : Perm (Block n) => π
  (inPlace.either (inPlace.map conjTranspose conjTranspose_add)).either (degreeIn_bothWays fun π => π)

/-! ## Efficient families -/

/-- The error in `ImplementsWithin` is polynomially related to the error in diamond norm, which the paper uses. -/
theorem error_is_diamond_norm {a b : ℕ} {V : Op (Block (a + b))} {U : Op (Block a)} (hV : IsUnitary V) (hU : IsUnitary U) (δ : ℝ) :
    (ImplementsWithin δ V U → WithinDiamondDistance δ V U) ∧ (WithinDiamondDistance δ V U → ImplementsWithin (6 * √δ) V U) :=
  ⟨(·.withinDiamondDistance hV hU), (·.implementsWithin hV hU)⟩

variable {n ℓ : ℕ → ℕ}

/-- A keyed function that an ordinary machine evaluates in polynomial time is an efficient family. -/
theorem classical_functions_are_efficient (f : Family fun κ => Block (n κ) → Block (ℓ κ)) (hn : PolyTime n) (hℓ : PolyTime ℓ)
    (keys : Samplable fun κ => unif (f.Key κ)) (evaluate : Efficient fun κ => uncurry (f.member κ)) :
    f.IsEfficient (functions n ℓ) :=
  isEfficient_of_classical_function hn hℓ keys evaluate

/-- So is a cipher that an ordinary machine evaluates in both directions. Its permutation matrices are an efficient family of
unitaries, with all eight oracles. -/
theorem classical_ciphers_are_efficient (π : Family fun κ => Perm (Block (n κ))) (hn : PolyTime n)
    (keys : Samplable fun κ => unif (π.Key κ)) (encrypt : Efficient fun κ => uncurry fun K x => π.member κ K x)
    (decrypt : Efficient fun κ => uncurry fun K y => (π.member κ K).symm y) :
    (∀ sides, π.IsEfficient (ciphers sides n)) ∧ ∀ S, π.inPlace.IsEfficient (unitaries S n) :=
  have classical : π.IsClassicalCipher := ⟨hn, keys, encrypt, decrypt⟩
  ⟨classical.isEfficient, classical.isEfficient_inPlace⟩

/-- The paper's keys, which are all bit strings of some length, can be drawn in polynomial time. -/
theorem bit_strings_are_keys (hn : PolyTime n) : Samplable fun κ => unif (Block (n κ)) := Programs.samplable_block hn

/-! ## Efficient distinguishers -/

/-- A uniform distinguisher is a non-uniform one. -/
theorem uniform_tests_are_nonUniform {Name : Type} [Coded Name] {G : ℕ → Type} (A : ∀ κ, Access Name (G κ)) (p : ∀ κ, G κ → ℝ) :
    IsEfficientTest A .uniform p → IsEfficientTest A .nonUniform p :=
  IsEfficientTest.nonUniform

/-- A classical distinguisher is a uniform quantum one. -/
theorem classical_tests_are_uniform (hn : PolyTime n) (hℓ : PolyTime ℓ) :
    (∀ p, IsClassicalTest n ℓ p → IsEfficientTest (functions n ℓ) .uniform p) ∧
      ∀ p sides, IsClassicalTest n n p → IsEfficientTest (ciphers sides n) .uniform fun κ π => p κ π :=
  ⟨fun _ test => test.uniform_functions hn hℓ, fun _ sides test => test.uniform_ciphers hn sides⟩

open Programs Uniform in
/-- So is one whose queries are adaptive and, if the access is two-sided, go in both directions. -/
theorem adaptive_tests_are_uniform (hn : PolyTime n) (hℓ : PolyTime ℓ) :
    (∀ p, IsAdaptiveTest n ℓ p → IsEfficientTest (functions n ℓ) .uniform p) ∧
    (∀ p, IsAdaptiveTest n n p → IsEfficientTest (ciphers .forwardOnly n) .uniform fun κ π => p κ π) ∧
    ∀ p, IsAdaptiveTest (n · + 1) n p →
      IsEfficientTest (ciphers .twoSided n) .uniform fun κ π => p κ fun z => Quantum.bothWays π (z 0, Fin.tail z) :=
  have length {G : ℕ → Type} {m : ℕ → ℕ} (h : PolyTime m) : PTime (view G) fun game => m game.1 := h.ptime.pull Sigma.fst ptime_view
  ⟨fun _ test => (test.accepts ptime_view ((runs_standardOracle_iff (length hn) (length hℓ)).1
      (simulates_oracles (isUniformAccess_function hn hℓ) 0 ()))).isEfficientTest,
    fun _ test => (test.accepts ptime_view ((runs_standardOracle_iff (length hn) (length hn)).1
      (simulates_oracles (isUniformAccess_permutation .forwardOnly hn) 0 ()))).isEfficientTest,
    fun _ test => (test.accepts ptime_view ((runs_standardOracle_iff (length hn).succ (length hn)).1
      (simulates_oracles (isUniformAccess_permutation .twoSided hn) 0 ()))).isEfficientTest⟩

/-- Two-qubit gates implement every unitary. So against circuits of every size, the security of Part II is that of Part I. -/
theorem unbounded_circuits_are_query_algorithms (n ℓ Q : ℕ) (ε : ℝ) :
    (∀ μ, (∀ s, (functionAccess n ℓ).Pseudorandom s Q ε μ) ↔ Secure ((functionAccess n ℓ).oracle · ()) Q ε μ) ∧
      ∀ sides μ, (∀ s, (permutationAccess sides n).Pseudorandom s Q ε μ) ↔ Secure ((permutationAccess sides n).oracle · ()) Q ε μ :=
  ⟨Models.pseudorandom_iff_secure (hasUnitaryOracles_functionAccess n ℓ) rfl Q ε, fun sides =>
    Models.pseudorandom_iff_secure (hasUnitaryOracles_permutationAccess sides n) (permutationAccess_mean sides n) Q ε⟩

/-! ## The hypotheses can be met

For Theorem 1.1(a), `OneFactorIsNotEnough` gives a weak factor that is not already strong. -/

/-- For Theorem 1.1(b), take a function whose value at one point is the address of a zero. -/
theorem weak_function_exists (n : ℕ) : ∃ μ : Law (Option (Block n) → Block n),
    (∀ Q : ℕ, SecureNonAdaptively standardOracle Q (2 * √(Q / 2 ^ n)) μ) ∧ Distinguishable standardOracle 2 (1 - 1 / 2 ^ n) μ := by
  let plant (f : Option (Block n) → Block n) := update f (some (f none)) 0
  have unitary (f : Option (Block n) → Block n) := isUnitary_standardOracle f
  refine ⟨law plant, fun Q D once => ?_, ?_⟩
  · let hits (f : Option (Block n) → Block n) (q : Fin Q → Option (Block n) × Block n) := ∃ j, (q j).1 = some (f none)
    have rarely (q) : (unif _).pr (hits · q) ≤ Q / 2 ^ n := by
      refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ n) fun j => ?_).trans_eq (by simp [div_eq_mul_inv])
      rw [← Examples.card_block, ← pr_eq_of_unif (law_apply (K := fun _ : Option (Block n) => Block n) none) ((q j).1.getD 0)]
      exact Law.pr_mono _ fun f same => by simp [same]
    have inAdvance (f) : D.queryWeight (parallel Q (standardOracle f)) (hits f) ≤ outcomeProb D.start fun z => hits f z.1 := by
      obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 once <;> simp [QueryAlgorithm.queryWeight, h, outcomeProb_nonneg]
    have weight := (Law.ex_mono (unif _) inAdvance).trans (D.start_isState.ex_outcomeProb_le _ fun z => rarely z.1)
    rw [advantage, abs_sub_comm]
    refine (abs_ex_prob_sub_le (unif _) (fun _ => D) (fun _ => once) (fun f => (unitary f).parallel Q)
      (fun f => (unitary (plant f)).parallel Q) (fun f => (agreeOff_standardOracle (B := (· = some (f none)))
        fun x elsewhere => (update_of_ne elsewhere ..).symm).parallel Q) fun _ => (· = true)).trans ?_
    rw [Nat.cast_one, one_mul]
    gcongr
  · have attack : HasQueryAlgorithm standardOracle (fun f : Option (Block n) → Block n => .pure (f (some (f none)))) 2 :=
      (HasQueryAlgorithm.read (fun f => f) none).bind unitary fun y => .read (fun f => f) (some y)
    refine Examples.distinguishable_of_attack attack (· = 0) (fun f member => ?_) ?_
    · obtain ⟨f, rfl⟩ := mem_support_law.1 member
      simp [plant, Law.pr_pure]
    · simp only [Law.pr_pure, ← Law.pr_eq]
      refine (Law.pr_mono _ (E' := fun f => ∃ y, ∀ b : Bool, f (bif b then some y else none) = bif b then 0 else y)
        fun f zero => ⟨f none, by simp [zero]⟩).trans ((Law.pr_exists_le_card_mul_const _ fun y =>
          (pr_fun_forall_eq (by rintro (_ | _) (_ | _) <;> simp) _).le).trans_eq ?_)
      rw [Examples.card_block, Fintype.card_bool]
      field_simp

/-- Blocks of `κ` bits, `κ + 1` factors and `ε = 1/2` are allowed parameters. -/
theorem parameters_exist :
    Parameters (fun κ => κ) (· + 1) (fun _ => 1 / 2) ∧ HasComputableDigits (fun κ => κ) fun _ => 1 / 2 := by
  have digits (κ : ℕ) : ⌊(1 / 2 : ℝ) * 2 ^ κ⌋₊ = 2 ^ κ / 2 := by
    rw [← Nat.floor_div_eq_div (K := ℝ), one_div_mul_eq_div]
    simp
  have large : Superpolynomial fun κ => 2 ^ κ := fun c =>
    ((tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).eventually (gt_mem_nhds one_pos)).mono fun κ small => by
      exact_mod_cast ((div_lt_one (by positivity)).1 small).le
  refine ⟨⟨⟨by polytime, large⟩, by polytime, Nat.succ_pos, by norm_num, by norm_num⟩,
    fun κ => .mk (2 ^ κ / 2), by polytime, fun κ => ?_⟩
  simp only [← digits]
  exact Nat.abs_sub_floor_le (by positivity)

/-- Some family of ciphers with small circuits meets the hypotheses of Theorems 8.6 and 10.1, whatever the size `s`. -/
theorem concrete_families_exist : ∃ C : ℕ, ∀ n Q t : ℕ, 2 ≤ n → 1 ≤ Q → 1 ≤ t → ∃ μ, ∀ sides s,
    (permutationAccess sides n).HasCircuitSize (Q * (n * t) ^ C) μ ∧ (permutationAccess sides n).Pseudorandom s Q (1 / 2 ^ t) μ :=
  exists_foolsDegree.imp fun _ shuffle n Q t hn hQ ht => (shuffle n Q t hn hQ ht).imp fun _ ⟨small, fools⟩ sides _ =>
    ⟨small sides, fun p test => by
      rw [Access.advantage, permutationAccess_mean]
      exact fools p test.degreeIn_permutation (test.mem_Icc (hasUnitaryOracles_permutationAccess sides n))⟩

/-- So does a family of functions, with no error at all. -/
theorem concrete_functions_exist (n ℓ Q : ℕ) (pos : 0 < n) : ∃ μ, ∀ s,
    (functionAccess n ℓ).HasCircuitSize (152 * (ℓ * (2 * Q * ℓ * Shuffle.hornerStep (ℓ + n))) + 19 * ℓ + n) μ ∧
      (functionAccess n ℓ).Pseudorandom s Q 0 μ := by
  have : Nonempty (Fin ℓ ⊕ Fin n) := ⟨.inr ⟨0, pos⟩⟩
  obtain ⟨coins, independent, small⟩ := Shuffle.exists_kWiseUniform_hasCirc (Fin ℓ ⊕ Fin n) (2 * Q * ℓ)
  simp only [Fintype.card_sum, Fintype.card_fin] at small
  obtain ⟨name⟩ := Shuffle.nonempty_names (R := ℓ) Nat.lt_two_pow_self.le
  let table (c : (Fin ℓ ⊕ Fin n → Bool) → Bool) (x : Block n) (j : Fin ℓ) : Bool := c (Shuffle.coinName name j x)
  refine ⟨coins.map table, fun s => ⟨fun f member _ => ⟨show n + ℓ ≤ _ by omega, ?_⟩, fun p test => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 member
    have circuit : HasCirc (table c) _ := .pi_const fun j => (small c hc).comp_proj (Shuffle.isProj_coinName name j)
    have reversible := (implementable_xorOracle (G := standardGates) Set.subset_union_left circuit).translate
      expresses_standardGates_gatesOn_two
    simp only [Fintype.card_fin] at reversible
    obtain ⟨C, length, -, implements⟩ := (reversible.onWires finSumFinEquiv.toEmbedding).mono
      (s' := 152 * (ℓ * (2 * Q * ℓ * Shuffle.hornerStep (ℓ + n))) + 19 * ℓ + n)
      (a' := 152 * (ℓ * (2 * Q * ℓ * Shuffle.hornerStep (ℓ + n))) + 19 * ℓ + n) (by omega) (by omega) le_rfl
    exact ⟨C, length, by rwa [← onQubits_standardOracle] at implements⟩
  · let arranged : (Fin ℓ × Block n → Bool) ≃ (Block n → Block ℓ) :=
      ⟨fun c x j => c (j, x), fun f i => f i.2 i.1, fun _ => rfl, fun _ => rfl⟩
    have uniform : law table = unif _ :=
      (law_comp (law_restrict (Shuffle.coinName_injective name)) arranged).trans (law_bijective arranged.bijective)
    have degree : DegreeIn (fun c => c) (2 * Q * ℓ) fun c => p (table c) := test.degreeIn_function.comp fun x =>
      ⟨Finset.univ.image (Shuffle.coinName name · x), Finset.card_image_le.trans (by simp),
        fun _ _ same => funext fun j => same _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
    rw [Access.advantage, Law.ex_map, degree.ex_eq fun S few => (independent S few).trans (Law.kWiseUniform_unif _ S few).symm]
    exact (abs_eq_zero.2 (sub_eq_zero.2 (congrArg (·.ex p) uniform))).le

/-- After `Q` queries, the acceptance probability has degree `2 Q` in the entries of the unitary and their conjugates. -/
theorem hasDegree_test {S : Set UnitaryOracle} {n s Q : ℕ} {p : Unitary n → ℝ} (test : (unitaryAccess S n).IsTest s Q p) :
    HasDegree (completed (defining (Block n))) (2 * Q) fun U => p U := by
  let σ := completed (defining (Block n))
  have entry (x y : Block n) : HasDegree σ 1 fun U => U.1 x y := .entry σ (.inr (.inl x)) (.inr (.inl y))
  have oracle (a : S) (y x) : HasDegree σ 1 fun U => (unitaryAccess S n).oracle U a y x := by
    simp only [onQubits, submatrix_apply, controlled_apply]
    split_ifs
    · cases a.1.form
      exacts [entry _ _, (entry _ _).conj, (entry _ _).conj, entry _ _]
    exacts [.const _ _, .const _ _]
  refine test.induction (P := fun p => HasDegree σ (2 * Q) fun U => p U) (fun ι _ _ C ψ i _ _ few => ?_) fun _ μ f each => ?_
  · have entries (C : (unitaryAccess S n).Circuit ι) :
        ∀ y x, HasDegree σ C.queries fun U => C.op ((unitaryAccess S n).oracle U) y x := by
      induction C with
      | nil => exact fun _ _ => .const _ _
      | cons gate C ih =>
        rcases gate with gate | ⟨a, w⟩
        · exact fun y x => .sum .univ fun z => ((ih y z).mul_const _).mono (by simp)
        · refine fun y x => .sum .univ fun z => ((ih y z).mul (e := 1) ?_).mono (by simp; omega)
          simp only [onWires, of_apply]
          split_ifs
          exacts [oracle a _ _, .const _ _]
    exact StateHasDegree.outcomeProb (fun y => .sum .univ fun x => ((entries C y x).mul_const _).mono few) _
  · exact (HasDegree.sum μ.support.attach fun a => (each a.1 a.2).const_mul (μ.mass a.1)).congr fun U => by
      simp [μ.ex_eq_sum_support, ← Finset.sum_attach μ.support fun a => (μ.mass a : ℂ) * f a U]

/-- So does a family of unitaries, on any number of qubits and with any of the eight oracles. -/
theorem concrete_unitaries_exist (S : Set UnitaryOracle) (n Q : ℕ) : ∃ μ c, 0 < c ∧
    (unitaryAccess S n).HasCircuitSize c μ ∧ ∀ s, (unitaryAccess S n).Pseudorandom s Q 0 μ := by
  obtain ⟨μ, -, agrees⟩ := exists_design (σ := defining (Block n)) continuous_subtype_val.matrix_elem (2 * Q)
  obtain ⟨c, pos, circuits⟩ := Models.exists_hasCircuitSize (hasUnitaryOracles_unitaryAccess S n) μ.support
  exact ⟨μ, c, pos, circuits μ subset_rfl, fun s p test =>
    (abs_eq_zero.2 (sub_eq_zero.2 (agrees.integral_eq p (hasDegree_test test)).symm)).le⟩

/-- For Theorem 1.1(c), a random unitary with finitely many values is perfectly secure against `Q` non-adaptive queries. -/
theorem unitary_designs_exist (n Q : ℕ) :
    ∃ μ : Law (Unitary n), Compact.SecureNonAdaptively (fun U => withConjugate U.1) Q 0 μ.toMeasure := by
  have continuous := (continuous_subtype_val : Continuous (defining (Block n))).matrix_elem
  obtain ⟨μ, -, agrees⟩ := exists_design (σ := defining (Block n)) continuous (2 * Q)
  refine ⟨μ, fun D few => ?_⟩
  have degree := hasDegree_acceptance (hasDegree_parallel (completed (defining (Block n))) Q) D
    ((Nat.mul_le_mul_left Q few).trans_eq (Nat.mul_one Q))
  have measurable := (Complex.continuous_re.comp (degree.continuous (continuous_completed continuous))).measurable
  exact (abs_eq_zero.2 (sub_eq_zero.2 ((μ.integral_toMeasure measurable).trans (agrees.integral_eq _ degree).symm))).le

/-- There are circuits with advice and keyed families, and the uniform law has the common register of Lemma 4.4. -/
theorem structures_exist : Nonempty (AdvisedCircuit (forwardAccess 1).arity) ∧ Nonempty (Family fun κ => Perm (Block κ)) ∧
    Nonempty (CommonRegister (inPlace (Block 1)) 1 √(2 * 0) (unif _) (unif _)) :=
  ⟨let ⟨choice, _⟩ := Access.isTest_zero (A := forwardAccess 1) (Q := 0) one_pos; choice.support_nonempty.elim fun D _ => ⟨D⟩,
    ⟨⟨fun _ => Unit, fun _ _ => 1⟩⟩,
    exists_commonRegister (isSelfContained_of_basisMap fun _ => ⟨_, rfl⟩) fun _ _ => by simp⟩

/-! ## Broken objects fail -/

/-- A distinguisher may apply its oracle to a basis state, and accept if it gets that state back. -/
theorem exists_return_test {X : Type} [Fintype X] [DecidableEq X] (x : X) :
    ∃ D : QueryAlgorithm X Bool, D.queries = 1 ∧ ∀ O, D.acceptance O = ‖O x x‖ ^ 2 := by
  let D : QueryAlgorithm X Bool :=
    ⟨Unit, 1, ket (x, ()), isState_ket _, fun _ => 1, fun _ => isUnitary_one, fun z => decide (z = (x, ()))⟩
  refine ⟨D, rfl, fun O => ?_⟩
  rw [QueryAlgorithm.acceptance, QueryAlgorithm.prob, show D.queries = 0 + 1 from rfl, D.state_succ, D.state_zero]
  simp [D, outcomeProb_single]

/-- One query detects the identity among all unitaries. -/
theorem identity_is_not_secure (n : ℕ) {ε : ℝ} (small : ε < 1 - 1 / 2 ^ n) :
    ¬ Compact.SecureNonAdaptively (fun U : Unitary n => withConjugate U.1) 1 ε (Measure.dirac 1) := fun secure => by
  obtain ⟨D, one, returns⟩ := exists_return_test fun _ : Fin 1 => (.inr (.inl 0) : Unit ⊕ Block n ⊕ Block n)
  have accepts (U : Unitary n) : D.acceptance (parallel 1 (withConjugate U.1)) = ‖U.1 0 0‖ ^ 2 := by
    simp [returns, parallel, tensorPi_apply, withConjugate, either]
  have bound := secure D one.le
  simp only [accepts, id, Tightness.integral_returnsZero, integral_dirac] at bound
  exact small.not_ge ((le_abs_self _).trans' (by simp) |>.trans bound)

/-- A family is not `0.99`-pseudorandom if an efficient distinguisher accepts every member and almost no uniform element. -/
theorem not_isPseudorandom {Name : Type} [Coded Name] {G : ℕ → Type} {A : ∀ κ, Access Name (G κ)} {F : Family G} {setting p}
    (test : IsEfficientTest A setting p) (accepts : ∀ κ K, p κ (F.member κ K) = 1) (rejects : (fun κ => (A κ).mean (p κ)) ≲ 0) :
    ¬ F.IsPseudorandom A setting fun _ => 0.99 := fun secure => by
  obtain ⟨κ, real, ideal⟩ := ((atMostUpToNegligible_iff.1 (secure.secure p test) (fun _ => 400) (.const _) (by simp)).and
    (atMostUpToNegligible_iff.1 rejects (fun _ => 400) (.const _) (by simp))).exists
  have always : (law (F.member κ)).ex (p κ) = 1 := ((unif _).ex_congr (accepts κ)).trans (Law.ex_const ..)
  have gap : _ ≤ F.advantage A p κ := le_abs_self _
  rw [always] at gap
  norm_num at real ideal
  linarith

/-- The families of the zero function, of the identity permutation and of the identity matrix are efficient, and in both settings
they are not even `0.99`-pseudorandom. -/
theorem trivial_families_fail (hn : IsBlockLength n) (setting : Setting) :
    let zero : Family fun κ => Block (n κ) → Block (n κ) := ⟨fun κ => Block (n κ), fun _ _ _ _ => false⟩
    let identity : Family fun κ => Perm (Block (n κ)) := ⟨fun κ => Block (n κ), fun _ _ => 1⟩
    (zero.IsEfficient (functions n n) ∧ ¬ zero.IsPseudorandom (functions n n) setting fun _ => 0.99) ∧
    (∀ sides, identity.IsEfficient (ciphers sides n) ∧ ¬ identity.IsPseudorandom (ciphers sides n) setting fun _ => 0.99) ∧
    ∀ S, S.Nonempty → identity.inPlace.IsEfficient (unitaries S n) ∧
      ¬ identity.inPlace.IsPseudorandom (unitaries S n) setting fun _ => 0.99 := by
  intro zero identity
  have time := hn.polyTime
  have keys := bit_strings_are_keys time
  have same : Efficient fun κ => uncurry fun (_ x : Block (n κ)) => x := efficient_iff.2 (by polytime)
  have efficient := classical_ciphers_are_efficient identity time keys same same
  have nothing : Efficient fun κ => uncurry fun (_ _ : Block (n κ)) (_ : Fin (n κ)) => false := efficient_iff.2 (by polytime)
  refine ⟨⟨classical_functions_are_efficient zero time time keys nothing, ?_⟩,
    fun sides => ⟨efficient.1 sides, ?_⟩, fun S ⟨a, allowed⟩ => ⟨efficient.2 S, ?_⟩⟩
  · refine not_isPseudorandom (((Tightness.isClassicalTest_looksZero time time).uniform_functions time time).of_uniform setting)
      (fun _ _ => ite_eq_left fun _ => rfl) (.of_eventually_le_add hn.negligible ?_)
    filter_upwards [hn.eventually_ge 1] with κ pos using (Tightness.ex_looksZero_le pos).trans (zero_add _).ge
  · refine not_isPseudorandom (((Tightness.isClassicalTest_keepsDifference time).uniform_ciphers time sides).of_uniform setting)
      (fun _ _ => ite_eq_left rfl) (.of_eventually_le_add (hn.negligible.poly_mul (.const 2)) ?_)
    filter_upwards [hn.eventually_ge 1] with κ pos
    simpa [permutationAccess_mean] using Tightness.ex_keepsDifference_le pos
  · exact not_isPseudorandom ((Tightness.isEfficientTest_returnsZero ⟨a, allowed⟩ time).of_uniform setting)
      (fun _ _ => by simp [inPlaceOracle, basisMap_apply, identity])
      ⟨_, hn.negligible, fun κ => (Tightness.integral_returnsZero (n κ)).trans_le (zero_add _).ge⟩

end TwoWeak.Sanity
