import Shared.Probability.Birthday
import QuantumEvenMansour.Grover

/-! # Tests of the definitions

Outputs have probability distributions, attackers can use all their oracles in the way that each model allows, and the
hypotheses on the key schedule can be met. One round, an ignored key, or a repeated key in place of independent ones is not
secure. The most demanding tests are `GroverSearch` and `GroverBreaks`. -/

namespace QuantumEvenMansour
open Equiv Matrix Shared.Quantum Grover
open scoped BigOperators Kronecker
variable {n r q : ℕ} {model : Model}

theorem cipher_two_rounds (k : Fin 3 → Block n) (P : Fin 2 → Perm (Block n)) (x : Block n) :
    cipher k P x = P 1 (P 0 (x + k 0) + k 1) + k 2 := rfl

/-- The paper's formula, from the last round inward. -/
theorem cipher_last_round (k : Fin (r + 2) → Block n) (P : Fin (r + 1) → Perm (Block n)) (x : Block n) :
    cipher k P x = P (Fin.last r) (cipher (Fin.init k) (Fin.init P) x) + k (Fin.last _) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => exact ih (Fin.tail k) (Fin.tail P) _

/-- In each model, the probabilities of the outputs are nonnegative and add up to 1. -/
theorem output_has_distribution {Hint Out : Type} [Fintype Out] (A : Attacker n r q Hint Out model)
    (P : Fin r → Perm (Block n)) (E : Perm (Block n)) (hint : Hint) :
    (∀ out, 0 ≤ A.prob P E hint out) ∧ ∑ out, A.prob P E hint out = 1 :=
  ⟨Reduction.prob_nonneg A P E hint, Reduction.sum_prob A P E hint⟩

/-- The security games of the theorems are not empty: each model has attackers, for every hint and output. -/
theorem attackers_exist (hr : 1 ≤ r) (hq : 1 ≤ q) (model : Model) (Hint Out : Type) [Fintype Out] [Nonempty Out] :
    Nonempty (Attacker n r q Hint Out model) := by
  classical
  obtain ⟨A, -⟩ := exists_attacker (n := n) (U := fun _ _ => 1) (fun _ => QueryImplements.const isUnitary_one)
    (isState_uniformKet (ι := Out)) hr hq model (false, 0)
  exact ⟨(Reduction.exists_processed A (fun _ => ()) fun _ => id).choose⟩

/-- In each model, one query finds any value of the cipher or of its inverse. -/
theorem one_query_reads_cipher (hr : 1 ≤ r) (model : Model) (x : Bool × Block n) :
    ∃ A : Attacker n r 1 Unit (Block n) model, ∀ P E, A.prob P E () (bothWays E x) = 1 := by
  obtain ⟨A, prob⟩ := exists_attacker (fun y : Block n => QueryImplements.const (isIsometry_basisMap (add_left_injective y)))
    (isState_ket 0) hr le_rfl model x
  exact ⟨A, fun P E => by rw [prob, basisMap_mulVec_ket]; simp⟩

/-- In each model, a cipher whose round keys are known is told from random with 2r + 1 queries. -/
theorem known_key_distinguished (hr : 1 ≤ r) (model : Model) (k : Fin (r + 1) → Block n) :
    ∃ A : Attacker n r (2 * r + 1) Unit Bool model,
      realAcceptance (fun _ => k) A = 1 ∧ idealAcceptance A = 1 / 2 ^ n := by
  have compare (y z : Block n) : IsUnitary (basisMap (Equiv.swap false (decide (y = z)))) :=
    isIsometry_basisMap (Equiv.injective _)
  obtain ⟨A, prob⟩ :=
    exists_attacker (fun y => implements_on_ciphertext k id 0 (compare y)) (isState_ket false) hr le_rfl model (false, 0)
  have accepts (P) (E : Perm (Block n)) (hint : Unit) : A.prob P E hint true = if E 0 = cipher k P 0 then 1 else 0 := by
    rw [prob, basisMap_mulVec_ket]
    by_cases same : E 0 = cipher k P 0 <;> simp [bothWays, ket_apply, same]
  have chance (y : Block n) : 𝔼 E : Perm (Block n), (if E 0 = y then 1 else 0 : ℝ) = 1 / 2 ^ n := by
    rw [← pr_eq_expect, pr_unif_comp (law_perm_apply (0 : Block n)) (· = y), pr_unif_eq]
    simp
  refine ⟨A, ?_, ?_⟩
  · simp only [realAcceptance, accepts, ite_true, Fintype.expect_const]
  · simp only [idealAcceptance, accepts, chance, Fintype.expect_const]

/-- So `SingleKey` fails if the round keys ignore the key, however many keys there are. -/
theorem ignored_key_fails (hn : 1 ≤ n) (hr : 1 ≤ r) (model : Model) (Key : Type) [Fintype Key] [Nonempty Key]
    (k : Fin (r + 1) → Block n) : ¬AdvantageAtMost model (fun _ : Key => k) (2 * r + 1) (1 / 3) := fun secure => by
  obtain ⟨A, real, ideal⟩ := known_key_distinguished hr model k
  obtain ⟨B, same⟩ := Reduction.exists_processed A (fun _ : Key => ()) fun _ => id
  have small : (1 / 2 ^ n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))
  have := (abs_le.1 (secure B)).2
  simp only [realAcceptance, idealAcceptance, same, id, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.sum_singleton,
    Fintype.expect_const, Finset.univ_unique, Finset.expect_singleton] at this real ideal
  linarith

/-- In each model, a classical question to the cipher can depend on the answer to a superposition query, and on the answer to
an earlier classical question. -/
theorem questions_adapt (hr : 1 ≤ r) (model : Model) (i : Fin r) (x : Block n) :
    ∃ A : Attacker n r 3 Unit (Block n) model, ∀ P E, A.prob P E () (E (E (P i x))) = 1 := by
  -- The response register holds the next question. A flag is raised after the superposition query.
  let move : Option (Block n) → QueryRegister n r × Bool × Block n × Block n → QueryRegister n r × Bool × Block n × Block n
    | none, (query, flag, rest) => (query, !flag, rest)
    | some y, ((point, question), flag, fresh, next) => ((point, fresh + y), flag, next, question)
  have injective (y) : Function.Injective (move y) := by
    cases y <;> rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨⟨_, _⟩, _, _, _⟩ same <;> simp only [move, Prod.mk.injEq, Bool.not_inj_iff,
      add_left_inj] at same ⊢ <;> tauto
  let A : Q1Algorithm (QueryRegister n r) (Bool × Block n) (Block n) :=
    { Work := Bool × Block n × Block n
      queries := 3
      start := ket (((i, false, x), 0), false, 0, 0)
      start_isState := isState_ket _
      ask p := if p.2.1 then some (false, p.1.2) else none
      step _ y := basisMap (move y)
      step_isUnitary _ y := isIsometry_basisMap (injective y) }
  obtain ⟨B, same⟩ := q1_le hr model (.q1 A le_rfl (readOut fun p => p.1.2))
  refine ⟨B, fun P E => ?_⟩
  -- The run is classical: the state is always a basis vector.
  let turn (s : QueryRegister n r × A.Work) : QueryRegister n r × A.Work := move ((A.ask s).map (bothWays E))
    ((A.ask s).elim ((s.1.1, s.1.2 + bothWays (P s.1.1.1) s.1.1.2), s.2) fun _ => s)
  have run (t) (F : Ket (QueryRegister n r × A.Work) → ℝ) (zero : F 0 = 0) :
      Reduction.mixture A (oracle P) (bothWays E) t F = F (ket (turn^[t] (((i, false, x), 0), false, 0, 0))) := by
    induction t generalizing F with
    | zero => exact Reduction.mixture_zero A _ _ F
    | succ t ih =>
      rw [Reduction.mixture_succ, ih _ (by simp [zero]), Function.iterate_succ_apply']
      generalize turn^[t] _ = s
      rw [sum_next_of_certain A _ _ t zero _ (A.ask s) fun p other => ket_of_ne (by rintro rfl; exact other rfl)]
      have query : (oracle P ⊗ₖ (1 : Op A.Work)) *ᵥ ket s = ket ((s.1.1, s.1.2 + bothWays (P s.1.1.1) s.1.1.2), s.2) := by
        rw [← tensor_ket s.1 s.2, kronecker_mulVec_tensor, one_mulVec, oracle, standardOracle, basisMap_mulVec_ket,
          tensor_ket]
      refine congrArg F (Eq.trans (congrArg _ ?_) (basisMap_mulVec_ket _ _))
      cases A.ask s
      exacts [query, rfl]
  rw [same]
  refine (run 3 ((readOut fun p : QueryRegister n r × A.Work => p.1.2).prob · () (E (E (P i x))))
    (Reduction.measured_zero _ _ _)).trans ?_
  rw [prob_readOut, outcomeProb_ket]
  simp [turn, A, move, bothWays]

/-- In the Q2 model, one query tells whether two values of the cipher agree in a given bit, as in Deutsch's algorithm. -/
theorem deutsch_on_cipher (x : Bool → Block n) (i : Fin n) :
    ∃ A : Attacker n r 1 Unit Bool .Q2, ∀ P E, A.prob P E () true = if E (x false) i = E (x true) i then 1 else 0 := by
  let φ : Ket (Bool × ZMod 2) := fun p => if p.2 = 0 then 1 / 2 else -1 / 2
  have all {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ y, f y = f 0 + f 1 := Fin.sum_univ_two f
  have state : IsState φ := by
    simp only [IsState, normSq, Fintype.sum_prod_type, Fintype.sum_bool, all, φ]
    norm_num
  have effect := (isDensity_ketbra_iff.2 state).isEffect
  let M : FinalMeasurement (Bool × ZMod 2) Unit Bool :=
    ⟨fun _ b => if b then ketbra φ φ else 1 - ketbra φ φ,
      fun _ => ⟨fun b => by cases b; exacts [effect.le_one, effect.posSemidef], by simp⟩⟩
  have bit := QueryImplements.affine (fun (w : Hierarchy.World n r) (p : Fin (r + 1) × Bool × Block n) =>
    bothWays ((Fin.cons w.2 w.1 : Fin (r + 1) → Perm (Block n)) p.1) p.2) (fun b : Bool => (0, false, x b))
    (fun _ y => y i) (fun _ _ _ => rfl) fun _ => 0
  obtain ⟨A, M', queries, same⟩ := Hierarchy.exists_algorithm (bit.converts fun _ => φ) state M
  refine ⟨.q2 A queries.le M', fun P E => (same (P, E) () true).trans ?_⟩
  simp only [FinalMeasurement.prob, M, ite_true, expectation_ketbra, ketbra_mulVec, braket_smul_right, braket_def,
    standardOracle_mulVec, Fintype.sum_prod_type, Fintype.sum_bool, all, Fin.cons_zero, bothWays, Bool.false_eq_true,
    ite_false, add_zero, φ, Pi.smul_apply]
  generalize E (x false) i = a, E (x true) i = b
  have cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  have minus : (0 : ZMod 2) - 1 ≠ 0 := by decide
  obtain rfl | rfl := cases a <;> obtain rfl | rfl := cases b <;> norm_num [minus]

/-- One round is not enough for `ElevenRounds`: two superposition queries give an advantage above 1/3. As Kuwakado and Morii
observed, the key is a period of x ↦ E x + P x. The attacker computes this function on all blocks at once, and tests the
period when it is told the key. -/
theorem one_round_fails (hn : 3 ≤ n) : ¬AdvantageAtMost .Q2 (r := 1) (fun (K : Block n) _ => K) 2 (1 / 3) := by
  intro secure
  have twice (x : Block n) : x + x = 0 := funext fun i => CharTwo.add_self_eq_zero (x i)
  let shift (K : Block n) : Op (Block n × Block n) := basisMap (Equiv.addRight (K, 0))
  have hermitian (K) : (shift K)ᴴ = shift K := by
    rw [conjTranspose_basisMap, Equiv.addRight_symm, neg_eq_of_add_eq_zero_left (a := (K, 0)) (b := (K, 0)) (by simp [twice])]
  have square (K) : shift K * shift K = 1 := by
    rw [basisMap_mul_basisMap, ← basisMap_id]
    exact congrArg basisMap (funext fun p => by simp [add_assoc, twice])
  have effect (K) : IsEffect ((1 / 2 : ℂ) • (1 + shift K)) := isEffect_of_isProjection
    ⟨by simp only [IsIdempotentElem, smul_mul_smul_comm, add_mul, mul_add, square, mul_one, one_mul]; module,
      by simp [IsSelfAdjoint, star_eq_conjTranspose, hermitian]⟩
  let M : FinalMeasurement (Block n × Block n) (Block n) Bool :=
    ⟨fun K b => if b then (1 / 2 : ℂ) • (1 + shift K) else 1 - (1 / 2 : ℂ) • (1 + shift K),
      fun K => ⟨fun b => by cases b; exacts [(effect K).le_one, (effect K).posSemidef], by simp⟩⟩
  have value (i : Fin 2) := QueryImplements.restrict (fun (w : Hierarchy.World n 1) (p : Fin 2 × Bool × Block n) =>
    bothWays ((Fin.cons w.2 w.1 : Fin 2 → Perm (Block n)) p.1) p.2) fun x : Block n => (i, false, x)
  have state : IsState (tensor (uniformKet (Block n)) (ket (0 : Block n))) := isState_uniformKet.tensor (isState_ket _)
  obtain ⟨A, M', queries, same⟩ := Hierarchy.exists_algorithm (((value 1).mul (value 0)).converts fun _ => _) state M
  have accepts (P : Fin 1 → Perm (Block n)) (E : Perm (Block n)) (K) : (Attacker.q2 A queries.le M').prob P E K true =
      1 / 2 + 1 / 2 * 𝔼 x : Block n, if E (x + K) + P 0 (x + K) = E x + P 0 x then (1 : ℝ) else 0 := by
    refine (same (P, E) K true).trans ?_
    simp only [FinalMeasurement.prob, M, ite_true, expectation_ketbra, standardOracle_mul, smul_mulVec, add_mulVec, one_mulVec,
      braket_smul_right, braket_add_right, ((isUnitary_standardOracle _).isState_mulVec state).braket_self]
    have overlap (f : Block n → Block n) : braket (standardOracle f *ᵥ tensor (uniformKet _) (ket 0))
        (shift K *ᵥ standardOracle f *ᵥ tensor (uniformKet _) (ket 0)) =
          (𝔼 x : Block n, if f (x + K) = f x then (1 : ℝ) else 0 : ℝ) := by
      rw [← hermitian, conjTranspose_basisMap, basisMap_equiv_mulVec, Fintype.expect_eq_sum_div_card, Finset.sum_div,
        Complex.ofReal_sum, braket_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [standardOracle_mulVec, ket_apply, sub_eq_zero, uniformKet, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        apply_ite (starRingEnd ℂ), apply_ite Complex.ofReal, ite_div, eq_comm]
    rw [overlap]
    simp [mul_add, bothWays]
  have real : realAcceptance (fun (K : Block n) (_ : Fin 2) => K) (.q2 A queries.le M') = 1 := by
    have period (K x : Block n) (P : Fin 1 → Perm (Block n)) :
        cipher (fun _ => K) P (x + K) + P 0 (x + K) = cipher (fun _ => K) P x + P 0 x := by
      change P 0 (x + K + K) + K + _ = P 0 (x + K) + K + _
      rw [add_assoc x, twice, add_zero]
      abel
    simp only [realAcceptance, accepts, period, ite_true, Fintype.expect_const]
    norm_num
  have ideal : idealAcceptance (.q2 A queries.le M') ≤ 1 / 2 + 1 / 2 * (1 / 8 + 1 / 7) := by
    have size : 8 ≤ Fintype.card (Block n) := by simpa using Nat.pow_le_pow_right two_pos hn
    have each (K : Block n) (P : Fin 1 → Perm (Block n)) : 𝔼 E : Perm (Block n), 𝔼 x : Block n,
        (if E (x + K) + P 0 (x + K) = E x + P 0 x then (1 : ℝ) else 0) ≤ (if K = 0 then 1 else 0) + 1 / 7 := by
      rw [Finset.expect_comm]
      refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
      rw [← pr_eq_expect]
      split_ifs with zero
      · linarith [Law.pr_le_one (unif (Perm (Block n))) fun E => E (x + K) + P 0 (x + K) = E x + P 0 x]
      · refine (pr_lastRound_le _ _ ((P 0).injective.ne (by simpa using zero))).trans ?_
        rw [zero_add]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_sub_one_of_lt size)
    have rare : 𝔼 K : Block n, (if K = 0 then (1 : ℝ) else 0) ≤ 1 / 8 := by
      rw [← pr_eq_expect, pr_unif_eq]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast size)
    simp only [idealAcceptance, accepts, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    have := Finset.expect_le_expect (s := Finset.univ) fun (K : Block n) _ =>
      Finset.expect_le Finset.univ_nonempty fun P _ => each K P
    rw [Finset.expect_add_distrib, Fintype.expect_const] at this
    linarith
  linarith [(abs_le.1 (secure (.q2 A queries.le M'))).2]

/-- With the full codebook, the whole cipher is known without a query. -/
theorem codebook_is_free (hr : 1 ≤ r) :
    ∃ A : Attacker n r 0 Unit (Perm (Block n)) .fullCodebook, ∀ P E, A.prob P E () E = 1 := by
  refine ⟨.fullCodebook (fun _ => ⟨Unit, 0, ket (((⟨0, hr⟩, false, 0), 0), ()), isState_ket _, fun _ => 1,
    fun _ => isUnitary_one, fun _ => ()⟩) (fun _ => le_rfl) fun E => readOut fun _ => E, fun P E => ?_⟩
  rw [Attacker.prob, prob_readOut, QueryAlgorithm.state_zero, outcomeProb_ket, ite_eq_left rfl]

/-- A key of 107 bits on blocks of 128 bits meets the hypotheses of `ShortKeys`. -/
theorem short_key_exists : ∃ k : Block 107 → Fin (r + 1) → Block 128,
    (∀ i, Function.Injective (k · i)) ∧ 128 ^ 3 * Fintype.card (Block 107) ≤ 2 ^ 128 := by
  have size (m : ℕ) : Fintype.card (Block m) = 2 ^ m := by simp
  have pad (m n : ℕ) (le : m ≤ n) : Nonempty (Block m ↪ Block n) :=
    Function.Embedding.nonempty_of_card_le (by rw [size, size]; exact Nat.pow_le_pow_right two_pos le)
  obtain ⟨pad⟩ := pad 107 128 (by norm_num)
  exact ⟨fun K _ => pad K, fun _ => pad.injective, (congrArg (128 ^ 3 * ·) (size 107)).trans_le (by norm_num)⟩

/-- `IndependentKeys128` fails for a repeated key. -/
theorem repeated_key_fails : ¬AdvantageAtMost .Q2 (r := 11) (fun (K : Block 128) _ => K) (2 ^ 72) (1 / 3) := by
  have size : Fintype.card (Block 128) = (2 ^ 64) ^ 2 := by simp
  refine (grover_breaks .Q2 128 11 _ _ _ (by norm_num) (fun _ _ _ same => same) (size.ge.trans' (by norm_num)) ?_).2
  rw [size, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  norm_num

/-- A repeated key fails the hypothesis of `AdjacentKeys`. -/
theorem repeated_not_adjacent (hn : 1 ≤ n) : ¬IsUniform fun K : Block n => (K, K) := fun h => by
  have mem := PMF.mem_support_uniformOfFintype ((0, 1) : Block n × Block n)
  rw [← h, PMF.mem_support_map_iff] at mem
  obtain ⟨K, -, same⟩ := mem
  exact zero_ne_one (congrFun ((Prod.mk.inj same).1.symm.trans (Prod.mk.inj same).2) ⟨0, hn⟩)

/-- Two independent keys, used in turn. -/
def alternating (r : ℕ) (K : Block n × Block n) (i : Fin (r + 1)) : Block n := if (i : ℕ) % 2 = 0 then K.1 else K.2

/-- They meet the first hypothesis of `AdjacentKeys`, and for an odd number of rounds also the second. -/
theorem alternating_adjacent :
    (∀ i : Fin r, IsUniform fun K : Block n × Block n => (alternating r K i.castSucc, alternating r K i.succ)) ∧
      (r % 2 = 1 → IsUniform fun K : Block n × Block n => (alternating r K (Fin.last r), alternating r K 0)) := by
  have opposite (i j : Fin (r + 1)) (h : ((i : ℕ) + j) % 2 = 1) :
      IsUniform fun K : Block n × Block n => (alternating r K i, alternating r K j) := by
    rw [isUniform_iff]
    by_cases even : (i : ℕ) % 2 = 0
    · simp only [alternating, ite_eq_left even, ite_eq_right (show ¬(j : ℕ) % 2 = 0 by omega)]
      exact law_bijective Function.bijective_id
    · simp only [alternating, ite_eq_right even, ite_eq_left (show (j : ℕ) % 2 = 0 by omega)]
      exact law_bijective (Equiv.prodComm _ _).bijective
  exact ⟨fun i => opposite _ _ (show ((i : ℕ) + (i + 1)) % 2 = 1 by omega), fun odd => opposite _ _ odd⟩

end QuantumEvenMansour
