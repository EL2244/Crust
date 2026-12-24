import QuantumIdealCipher.Background.Feistel
import QuantumIdealCipher.Composition
import QuantumIdealCipher.Equivalence.PlainModels
import QuantumIdealCipher.Gates.Calls
import QuantumIdealCipher.SymbolicExecution
import QuantumIdealCipher.TestCircuits.Operators
import Shared.Probability.Uniform

/-! # Tests of the definitions

Nothing else depends on this file. It shows that the ciphers are ciphers, that the probabilities add up, that each
notion of security can fail, that a simulator needs its queries and must keep no trace of its caller's, and that a
symbolically trivial circuit need not do nothing. -/

noncomputable section
namespace QuantumIdealCipher.Sanity
open Matrix Shared Shared.Quantum Cryptography IdealModel
open UniversalSimulator (Generated)
open scoped Kronecker
set_option synthInstance.maxSize 2048

/-! ## The constructions -/

section
variable {r : ℕ} {K G : Type} [AddCommGroup G]

theorem feistel_two_rounds (F : Fin 2 × K × G → G) (k : K) (x₀ x₁ : G) :
    feistel F (false, k, x₀, x₁) = let x₂ := x₀ + F (0, k, x₁); (x₂, x₁ + F (1, k, x₂)) := rfl

theorem feistel_decrypts (F : Fin r × K × G → G) (k : K) (x : G × G) :
    feistel F (true, k, feistel F (false, k, x)) = x := Equiv.symm_apply_apply ..

theorem evenMansour_two_rounds (P : Bool × Fin 2 × G → G) (k x : G) :
    evenMansour P (false, k, x) = P (false, 1, P (false, 0, x + k) + k) + k := rfl

theorem evenMansour_decrypts (P : Bool × Fin r × G → G) (inverse : ∀ i x, P (true, i, P (false, i, x)) = x) (k x : G) :
    evenMansour P (true, k, evenMansour P (false, k, x)) = x := by
  simp only [evenMansour, add_sub_cancel_right]
  induction List.finRange r generalizing x with
  | nil => rfl
  | cons i l ih => simp [ih, inverse]

end

variable {Q R X Y : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

/-! ## Measurements and games -/

/-- The composition theorem applies to all four models. -/
theorem models_onStrings (k : ℕ) (κ ℓ : Polynomial ℕ) : (oracleModel ℓ).OnStrings ∧ (roundsModel k κ).OnStrings ∧
    (cipherModel κ).OnStrings ∧ permutationModel.OnStrings :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Measuring the interface loses no probability. -/
theorem measuredAcceptance_always {D : QueryAlgorithm (Q ⊕ R) Bool} (always : ∀ z, D.output z = true)
    {S : StatefulOracle Q} (valid : S.IsValid) {O : Op R} (unitary : IsUnitary O) : measuredAcceptance D S O = 1 := by
  simp only [measuredAcceptance, always, outcomeProb_true, sum_normSq_measuredState D valid unitary]

/-- Suppose that no efficient attacker's success differs noticeably from `threshold`, which is typically 0 or 1/2. Then
this stays true with the construction. -/
theorem stays_secure {A B : IdealModel} {build : A.Map B} (preserves : A.PreservesSecurity B build) (game : B.Game)
    (threshold : ℝ)
    (secure : ∀ attacker, Generated attacker → Negligible fun n => game.success B (fun _ E => E) attacker n - threshold)
    (attacker) (efficient : Generated attacker) : Negligible fun n => game.success A build attacker n - threshold := by
  obtain ⟨attacker', efficient', close⟩ := preserves game attacker efficient
  simpa only [sub_add_sub_cancel] using close.add (secure attacker' efficient')

/-! ## The attacker and the game share the ideal object -/

section
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (e : X × Y ≃ Q) (x : X)

/-- Turns a message to the attacker into a query, and back. -/
def turn : Equiv.Perm (Q ⊕ X × Y) := (Equiv.sumComm ..).trans (e.sumCongr e.symm)

/-- Asks the attacker for the answer at `x`, adds the true answer to hers, and accepts if the sum is zero. -/
@[reducible] def quiz : QueryAlgorithm (Q ⊕ X × Y) Bool where
  Work := Unit
  queries := 2
  start := ket (.inl (e (x, 0)), ())
  start_isState := isState_ket _
  step _ := basisMap (turn e) ⊗ₖ 1
  step_isUnitary _ := (isIsometry_basisMap (turn e).injective).kronecker isUnitary_one
  output z := z.1 = .inl (e (x, 0))

theorem quiz_acceptance {Z : StatefulOracle Q} {m : Z.Memory} {y : Y} (start : Z.start = ket m)
    (answers : Z.call 0 *ᵥ ket (e (x, 0), m) = ket (e (x, y), m)) (E : X → Y) :
    measuredAcceptance (quiz e x) Z (standardOracle E) = if y + E x = 0 then 1 else 0 := by
  have called : onOuter ((Z.beside (standardOracle E)).call 0) *ᵥ ket ((.inl (e (x, 0)), ()), m) =
      ket ((.inl (e (x, y)), ()), m) := by
    ext ⟨⟨u | u, _⟩, m'⟩
    · rw [beside_inl]
      simpa [ket_apply, mulVec, dotProduct, Prod.ext_iff] using congrFun answers (u, m')
    · rw [beside_inr]
      simp [ket_apply, mulVec, dotProduct]
  have asked : onOuter ((Z.beside (standardOracle E)).call 1) *ᵥ ket ((.inr (x, y), ()), m) =
      ket ((.inr (x, y + E x), ()), m) := by
    ext ⟨⟨u | u, _⟩, m'⟩
    · rw [beside_inl]
      simp [ket_apply, mulVec, dotProduct]
    · rw [beside_inr]
      by_cases same : u.1 = x <;> simp [standardOracle_mulVec, ket_apply, Prod.ext_iff, same, sub_eq_iff_eq_add]
  have turned (u) : (basisMap (turn e) ⊗ₖ (1 : Op Unit)) ⊗ₖ (1 : Op Z.Memory) *ᵥ ket ((u, ()), m) =
      ket ((turn e u, ()), m) := by
    rw [basisMap_beside, basisMap_beside, basisMap_mulVec_ket]
  have query : turn e (.inl (e (x, y))) = .inr (x, y) := congrArg Sum.inr (e.symm_apply_apply _)
  rw [measuredAcceptance_eq_measuredFrom _ (fun _ => basisMap (turn e) ⊗ₖ 1) fun _ _ _ => rfl, start]
  dsimp only
  rw [tensor_ket, measuredFrom_succ_of_certain (b := true) (by rintro ⟨⟨_ | _, _⟩, _⟩ <;> simp [ket_apply]), called,
    turned, query, measuredFrom_succ_of_certain (b := false) (by rintro ⟨⟨_ | _, _⟩, _⟩ <;> simp [ket_apply])]
  rw [show 0 + true.toNat = 1 from rfl, asked, turned, measuredFrom, outcomeProb_ket]
  simp [turn]

end

/-- The game in which the attacker must find the random oracle's answer at zero. -/
@[reducible] def quizGame (ℓ : Polynomial ℕ) : (oracleModel ℓ).Game where
  length n := width ((oracleModel ℓ).Query n)
  polyTime_length := (oracleModel ℓ).polyTime_width
  play n := quiz (X := Word (ℓ.eval n)) (Y := Word n) (.ofBijective _ ((oracleModel ℓ).full n)) 0
  polyBounded_queries := .const 2

/-- The attacker who passes each message on to her oracle. -/
def passOn (k : ℕ) : UniversalSimulator := ⟨fun _ => [(none, List.range k)]⟩

theorem passOn_answers [Layout X] [Layout Y] [AddCommGroup Y] (full : FullLayout (X × Y)) (f : X → Y) (x : X)
    {m : ℕ} (μ : Fin m → Bool) :
    ((passOn (width (X × Y))).call 0).op f *ᵥ ket (Layout.bits (x, (0 : Y)), μ) = ket (Layout.bits (x, f x), μ) := by
  let first := Fin.castAddEmb (n := width (X × Y)) m
  have wires : List.range (width (X × Y)) = List.ofFn fun i => (first i).val :=
    List.ext_getElem (by simp) (by simp [first])
  have read (u) : Fin.append u μ ∘ first = u := funext (Fin.append_left u μ)
  have write (u v) : overwrite first v (Fin.append u μ) = Fin.append v μ :=
    ((eq_overwrite_iff ..).2 ⟨Fin.addCases (fun i outside => (outside ⟨i, rfl⟩).elim) (by simp), read v⟩).symm
  have gate := (gateAt_ofFn (queryGate f) first).trans (onWires_basisMap first _)
  ext ⟨u, ν⟩
  rw [mulVec_ket]
  simp only [passOn, Code.op, submatrix_apply, codeOp, Matrix.one_mul, wires]
  refine (congrFun₂ gate (Fin.append u ν) (Fin.append (Layout.bits (x, (0 : Y))) μ)).trans ?_
  simp only [basisMap_apply, read, write, full.1.extend_apply, zero_add, ket_apply, append_inj_iff, Prod.mk.injEq]

/-- One query wins that game. -/
theorem one_query_wins (ℓ : Polynomial ℕ) (n : ℕ) :
    (quizGame ℓ).success (oracleModel ℓ) (fun _ H => H) (fun n => passOn (width ((oracleModel ℓ).Query n))) n = 1 := by
  refine (Law.ex_congr _ fun H => ?_).trans (Law.ex_const _ 1)
  exact (quiz_acceptance (X := Word (ℓ.eval n)) (Y := Word n) (.ofBijective _ ((oracleModel ℓ).full n)) 0
    (Z := (passOn (width ((oracleModel ℓ).Query n))).withOracle 2 H) rfl
    (passOn_answers ((oracleModel ℓ).full n) H 0 _) H).trans (ite_eq_left (ZModModule.add_self _))

/-! ## One round is not enough, whatever the simulator does -/

section
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (x : X) (test : Y → Bool)
  {Z : StatefulOracle Q} (E : X → Y)

/-- Makes one query to the second interface, and tests the answer. -/
@[reducible] def probe : QueryAlgorithm (Q ⊕ X × Y) Bool where
  Work := Unit
  queries := 1
  start := ket (.inr (x, 0), ())
  start_isState := isState_ket _
  step _ := 1
  step_isUnitary _ := isUnitary_one
  output z := z.1.elim (fun _ => false) (test ·.2)

theorem probe_answered (state : IsState Z.start) :
    outcomeProb (onOuter ((Z.beside (standardOracle E)).call 0) *ᵥ tensor (ket (.inr (x, 0), ())) Z.start)
      ((probe x test).output ·.1 = true) = if test (E x) then 1 else 0 := by
  have answered : onOuter ((Z.beside (standardOracle E)).call 0) *ᵥ tensor (ket (.inr (x, 0), ())) Z.start =
      tensor (ket (.inr (x, E x), ())) Z.start := by
    ext ⟨⟨y | y, _⟩, m⟩
    · rw [beside_inl]
      simp [tensor, ket_def, mulVec, dotProduct]
    · rw [beside_inr]
      by_cases asked : y.1 = x <;> simp [standardOracle_mulVec, tensor, ket_def, Prod.ext_iff, asked, sub_eq_zero]
  rw [answered, outcomeProb, Fintype.sum_prod_type,
    Fintype.sum_eq_single (.inr (x, E x), ()) fun z other => by simp [tensor, ket_def, other]]
  by_cases passes : test (E x)
  · simpa [tensor, ket_def, passes, IsState, normSq] using state
  · simp [passes]

theorem probe_probAgainst (state : IsState Z.start) :
    (probe x test).probAgainst (Z.beside (standardOracle E)) (· = true) = if test (E x) then 1 else 0 := by
  rw [← probe_answered x test E state, QueryAlgorithm.probAgainst, (probe x test).jointState_succ _ 0,
    QueryAlgorithm.jointState_zero]
  simp only [one_kronecker_one, one_mulVec]

theorem probe_measuredAcceptance (state : IsState Z.start) :
    measuredAcceptance (probe x test) Z (standardOracle E) = if test (E x) then 1 else 0 := by
  rw [← probe_answered x test E state, measuredAcceptance_eq_measuredFrom _ (fun _ => 1) fun _ _ _ => rfl]
  refine (measuredFrom_succ_of_certain (b := false) ?_).trans (by simp only [one_kronecker_one, one_mulVec]; rfl)
  rintro ⟨⟨_ | _, _⟩, _⟩ <;> simp [tensor, ket_def]

end

/-- One round leaves half of the plaintext in the ciphertext. An ideal cipher does so at most half of the time. -/
theorem ideal_rarely_zero (n κ : ℕ) : (idealCipher (Word κ) (Word (n + 1) × Word (n + 1))).ex
    (fun E => if decide ((E (false, 0, 0)).1 = 0) then 1 else 0) ≤ 1 / 2 := by
  simp only [idealCipher, Law.ex_map, decide_eq_true_eq]
  -- Flipping the first word of every ciphertext pairs each cipher that passes with one that does not.
  let passes (E : Word κ → Equiv.Perm (Word (n + 1) × Word (n + 1))) : ℝ := if (E 0 0).1 = 0 then 1 else 0
  let flip := Equiv.mulLeft fun _ : Word κ => Equiv.addRight ((1, 0) : Word (n + 1) × Word (n + 1))
  have notBoth (E) : passes (flip E) + passes E ≤ 1 := by
    have flipped : (flip E 0 0).1 = (E 0 0).1 + 1 := rfl
    have one : (1 : Word (n + 1)) ≠ 0 := fun same => one_ne_zero (α := F2) (congrFun same 0)
    by_cases zero : (E 0 0).1 = 0
    · simp [passes, flipped, zero, one]
    · simp only [passes, ite_eq_right zero]
      split_ifs <;> norm_num
  have half := (unif _).ex_mono notBoth
  rw [Law.ex_add, ex_unif_equiv, Law.ex_const] at half
  change (unif _).ex passes ≤ _
  linarith

theorem one_round_differentiable (n κ perCall : ℕ) {ε : ℝ}
    (h : (feistelNetwork 1 (n + 1) κ).Indifferentiable 1 perCall ε) : 1 / 2 ≤ ε := by
  obtain ⟨S, -, secure⟩ := h
  have real (F : Fin 1 × Word κ × Word (n + 1) → Word (n + 1)) : (feistel F (false, 0, 0)).1 = 0 := rfl
  have gap := (le_abs_self _).trans (secure (probe (false, 0, 0) (·.1 = 0)) le_rfl)
  simp only [feistelNetwork, acceptance_either_eq_probAgainst,
    probe_probAgainst (Z := memoryless _) _ _ _ (isState_ket ()),
    probe_probAgainst (Z := S.withOracle _) _ _ _ S.start_isState, real, decide_true, ite_true, Law.ex_const] at gap
  linarith [ideal_rarely_zero n κ]

section
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (x x' : X) (y : Y)

/-- Makes two queries to the second interface, and compares the sum of the answers with `y`. -/
@[reducible] def probeTwice : QueryAlgorithm (Q ⊕ X × Y) Bool where
  Work := Unit
  queries := 2
  start := ket (.inr (x, 0), ())
  start_isState := isState_ket _
  step _ := basisMap (Equiv.sumCongr (.refl Q) ((Equiv.swap x x').prodCongr (.refl Y))) ⊗ₖ 1
  step_isUnitary _ := (isIsometry_basisMap (Equiv.injective _)).kronecker isUnitary_one
  output z := z.1 = .inr (x, y)

theorem probeTwice_probAgainst {Z : StatefulOracle Q} (state : IsState Z.start) (E : X → Y) :
    (probeTwice x x' y).probAgainst (Z.beside (standardOracle E)) (· = true) = if E x + E x' = y then 1 else 0 := by
  have answered (t u v) : onOuter ((Z.beside (standardOracle E)).call t) *ᵥ tensor (ket (.inr (u, v), ())) Z.start =
      tensor (ket (.inr (u, v + E u), ())) Z.start := by
    ext ⟨⟨w | w, _⟩, m⟩
    · rw [beside_inl]
      simp [tensor, ket_def, mulVec, dotProduct]
    · rw [beside_inr]
      by_cases asked : w.1 = u <;>
        simp [standardOracle_mulVec, tensor, ket_def, Prod.ext_iff, asked, sub_eq_iff_eq_add]
  rw [QueryAlgorithm.probAgainst, (probeTwice x x' y).jointState_succ _ 1, (probeTwice x x' y).jointState_succ _ 0,
    QueryAlgorithm.jointState_zero]
  have turned (u v) : (probeTwice x x' y).step 0 ⊗ₖ (1 : Op Z.Memory) *ᵥ tensor (ket (.inr (u, v), ())) Z.start =
      tensor (ket ((.inr (Equiv.swap x x' u, v) : Q ⊕ X × Y), ())) Z.start := by
    rw [kronecker_mulVec_tensor, one_mulVec]
    dsimp only
    rw [basisMap_beside, basisMap_mulVec_ket]
    rfl
  rw [answered, turned, answered, turned, Equiv.swap_apply_self, Equiv.swap_apply_left, zero_add]
  have split :=
    outcomeProb_tensor (ket ((.inr (x, E x + E x') : Q ⊕ X × Y), ())) Z.start (·.1 = .inr (x, y)) fun _ => True
  rw [outcomeProb_ket, outcomeProb_true, state, mul_one] at split
  simpa using split

end

/-- One Even–Mansour round fails, since two keys can lead to the same input of the permutation. -/
theorem evenMansour_one_round_differentiable (n perCall : ℕ) {ε : ℝ}
    (h : (evenMansourCipher 1 (n + 1)).Indifferentiable 2 perCall ε) : 1 / 2 ≤ ε := by
  obtain ⟨S, -, secure⟩ := h
  have one : (1 : Word (n + 1)) ≠ 0 := fun same => one_ne_zero (α := F2) (congrFun same 0)
  have real (P : Bool × Fin 1 × Word (n + 1) → Word (n + 1)) :
      evenMansour P (false, 0, 0) + evenMansour P (false, 1, 1) = 1 := by
    simp [evenMansour, List.finRange_succ, ZModModule.add_self, ← add_assoc]
  have gap := (le_abs_self _).trans (secure (probeTwice (false, 0, 0) (false, 1, 1) 1) le_rfl)
  simp only [evenMansourCipher, acceptance_either_eq_probAgainst,
    probeTwice_probAgainst (Z := memoryless _) _ _ _ (isState_ket ()),
    probeTwice_probAgainst (Z := S.withOracle _) _ _ _ S.start_isState, real, ite_true, Law.ex_const] at gap
  let passes (E : Word (n + 1) → Equiv.Perm (Word (n + 1))) : ℝ := if E 0 0 + E 1 1 = 1 then 1 else 0
  let shift := Equiv.mulLeft fun k : Word (n + 1) => if k = 0 then 1 else Equiv.addRight (1 : Word (n + 1))
  have notBoth (E) : passes (shift E) + passes E ≤ 1 := by
    have shifted : shift E 0 0 + shift E 1 1 = E 0 0 + E 1 1 + 1 := by simp [shift, one, add_assoc]
    by_cases sum : E 0 0 + E 1 1 = 1
    · simp [passes, shifted, sum, one]
    · simp only [passes, ite_eq_right sum]
      split_ifs <;> norm_num
  have half := (unif _).ex_mono notBoth
  rw [Law.ex_add, ex_unif_equiv, Law.ex_const] at half
  simp only [idealCipher, Law.ex_map] at gap
  change 1 - (unif _).ex passes ≤ ε at gap
  linarith

/-- So the two theorems, with their bounds as stated, are false for one round, whatever the constant. -/
theorem one_round_fails (C : ℕ) :
    (¬ ∀ n κ q : ℕ, (feistelNetwork 1 n κ).Indifferentiable q (C * q ^ 2) (C * q ^ (7 / 2 : ℝ) / 2 ^ (n / 4 : ℝ))) ∧
    ¬ ∀ n q : ℕ, (evenMansourCipher 1 n).Indifferentiable q (C * q ^ 6) (C * q ^ (17 / 2 : ℝ) / 2 ^ (n / 4 : ℝ)) := by
  have small (a : ℝ) : ∃ n : ℕ, a / 2 ^ ((n + 1 : ℕ) / 4 : ℝ) < 1 / 2 := by
    obtain ⟨m, large⟩ := pow_unbounded_of_one_lt (2 * a) one_lt_two
    refine ⟨4 * m + 3, ?_⟩
    rw [show ((4 * m + 3 + 1 : ℕ) / 4 : ℝ) = (m + 1 : ℕ) by push_cast; ring, Real.rpow_natCast,
      div_lt_iff₀ (by positivity), pow_succ]
    linarith [pow_pos (two_pos (α := ℝ)) m]
  constructor <;> intro h
  · obtain ⟨n, lt⟩ := small _
    exact lt.not_ge (one_round_differentiable n 0 _ (h (n + 1) 0 1))
  · obtain ⟨n, lt⟩ := small _
    exact lt.not_ge (evenMansour_one_round_differentiable n _ (h (n + 1) 2))

/-- The game that is won if the encryption of zero begins with a zero word. -/
@[reducible] def zeroGame (κ : Polynomial ℕ) : (cipherModel κ).Game where
  length _ := 0
  polyTime_length := by polytime
  play n := probe (Y := Word n × Word n) (false, 0, 0) (·.1 = 0)
  polyBounded_queries := .const 1

theorem success_zeroGame (κ : Polynomial ℕ) (A : IdealModel) (build attacker n) :
    (zeroGame κ).success A build attacker n =
      (A.law n).ex fun f => if decide ((build n f (false, 0, 0)).1 = 0) then 1 else 0 :=
  Law.ex_congr _ fun f => probe_measuredAcceptance (Q := Fin 0 → Bool) (X := Bool × Word (κ.eval n) × Word n × Word n)
    (Y := Word n × Word n) (Z := (attacker n).withOracle 1 f) (false, 0, 0) (·.1 = 0) (build n f) (isState_ket _)

theorem one_round_loses_security {k : ℕ} (name : Fin 1 → Word k) (κ : Polynomial ℕ) :
    ¬ (roundsModel k κ).PreservesSecurity (cipherModel κ) (namedFeistel κ name) := by
  intro preserves
  have idle : Generated fun _ : ℕ => ⟨fun _ => []⟩ := show Complexity.PolyTime fun _ : ℕ × ℕ => ([] : Code) by polytime
  obtain ⟨attacker, -, close⟩ := preserves (zeroGame κ) _ idle
  obtain ⟨n, close⟩ := Filter.eventually_atTop.1 (close.abs_le_inv_pow 1)
  have real (H) : (namedFeistel κ name (n + 3) H (false, 0, 0)).1 = 0 := rfl
  have gap := (le_abs_self _).trans (close (n + 3) (by omega))
  simp only [success_zeroGame, real, decide_true, ite_true, Law.ex_const] at gap
  have small : 1 / ((n + 3 : ℕ) : ℝ) ^ 1 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by simp)
  linarith [ideal_rarely_zero (n + 2) (κ.eval (n + 3))]

theorem one_round_strongly_differentiable {k : ℕ} (name : Fin 1 → Word k) (κ : Polynomial ℕ) :
    ¬ (roundsModel k κ).StronglyIndifferentiable (cipherModel κ) (namedFeistel κ name) :=
  fun secure => one_round_loses_security name κ secure.preservesSecurity

/-! ## An oracle with too few inputs gives no cipher -/

/-- An answer of an ideal cipher falls into a set in proportion to its size. -/
theorem ideal_mem {K G : Type} [Finite K] [Fintype G] [DecidableEq G] [AddCommGroup G] (k : K) (S : Finset G) :
    Fintype.card G * (idealCipher K G).ex (fun E => if E (false, k, 0) ∈ S then 1 else 0) = S.card := by
  simp only [idealCipher, Law.ex_map]
  let hit (E : K → Equiv.Perm G) : ℝ := if E k 0 ∈ S then 1 else 0
  have total (E : K → Equiv.Perm G) : ∑ δ : G, hit (Equiv.mulLeft (fun _ : K => Equiv.addRight δ) E) = S.card := by
    refine (Equiv.sum_comp (Equiv.addLeft (E k 0)) fun y => if y ∈ S then (1 : ℝ) else 0).trans ?_
    simp
  have mean := (unif _).ex_congr total
  simp only [Law.ex_sum, ex_unif_equiv _ hit, Law.ex_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at mean
  exact mean

/-- No construction from an oracle with a single input preserves security, so the bound on `ℓ` cannot be dropped. -/
theorem short_oracle_fails (κ : Polynomial ℕ) (build : (oracleModel 0).Map (cipherModel κ)) :
    ¬ (oracleModel 0).PreservesSecurity (cipherModel κ) build := by
  classical
  intro preserves
  let reached (n) : Finset (Word n × Word n) := Finset.univ.image fun f => build n f (false, 0, 0)
  let game : (cipherModel κ).Game :=
    ⟨fun _ => 0, by polytime, fun n => probe (Y := Word n × Word n) (false, 0, 0) (· ∈ reached n), .const 1⟩
  have success (A : IdealModel) (build attacker n) : game.success A build attacker n =
      (A.law n).ex fun f => if build n f (false, 0, 0) ∈ reached n then 1 else 0 :=
    Law.ex_congr _ fun f => (probe_measuredAcceptance (Q := Fin 0 → Bool)
      (X := Bool × Word (κ.eval n) × Word n × Word n) (Y := Word n × Word n) (Z := (attacker n).withOracle 1 f)
      (false, 0, 0) (· ∈ reached n) (build n f) (isState_ket _)).trans (by simp)
  have idle : Generated fun _ : ℕ => ⟨fun _ => []⟩ := show Complexity.PolyTime fun _ : ℕ × ℕ => ([] : Code) by polytime
  obtain ⟨attacker, -, close⟩ := preserves game _ idle
  obtain ⟨n, close⟩ := Filter.eventually_atTop.1 (close.abs_le_inv_pow 1)
  have gap := (le_abs_self _).trans (close (n + 3) (by omega))
  have real (f) : build (n + 3) f (false, 0, 0) ∈ reached (n + 3) := Finset.mem_image_of_mem _ (Finset.mem_univ f)
  simp only [success, real, ite_true, Law.ex_const] at gap
  have small : 1 / ((n + 3 : ℕ) : ℝ) ^ 1 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by simp)
  have few : ((reached (n + 3)).card : ℝ) ≤ 2 ^ (n + 3) := by
    exact_mod_cast Finset.card_image_le.trans_eq (by simp)
  have ideal := ideal_mem (0 : Word (κ.eval (n + 3))) (reached (n + 3))
  have many : (Fintype.card (Word (n + 3) × Word (n + 3)) : ℝ) = 2 ^ (n + 3) * 2 ^ (n + 3) := by simp
  have large : (2 : ℝ) ≤ 2 ^ (n + 3) := le_self_pow₀ one_le_two (by omega)
  rw [many] at ideal
  generalize Law.ex _ _ = p at gap ideal
  generalize (2 : ℝ) ^ (n + 3) = N at few ideal large
  nlinarith [mul_le_mul_of_nonneg_left large (zero_le_two.trans large)]

theorem short_oracle_yields_no_cipher (κ : Polynomial ℕ) : ¬ (oracleModel 0).Yields (cipherModel κ) :=
  fun ⟨build, _, secure⟩ => short_oracle_fails κ build secure.preservesSecurity

/-! ## The lap: a simulator has to query the cipher -/

section
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  (t : ℕ) (first : Q) (move : Equiv.Perm Q) (cross : Equiv.Perm (Q ⊕ X × Y)) (x : X)

/-- Makes `t + 1` queries to the first interface, with `move` between them. Then carries the result across, adds the
answer of the second interface at `x`, and accepts if the sum is zero. -/
@[reducible] def lap : QueryAlgorithm (Q ⊕ X × Y) Bool where
  Work := Unit
  queries := t + 2
  start := ket (.inl first, ())
  start_isState := isState_ket _
  step s := basisMap (if s = t then cross else move.sumCongr (.refl _) : Equiv.Perm (Q ⊕ X × Y)) ⊗ₖ 1
  step_isUnitary s :=
    (isIsometry_basisMap (if s = t then cross else move.sumCongr (.refl _) : Equiv.Perm _).injective).kronecker
      isUnitary_one
  output z := z.1 = .inr (x, 0)

theorem lap_real (f : Q → Q) (E : X → Y) (closes : cross (.inl (f ((move ∘ f)^[t] first))) = .inr (x, -E x)) :
    (lap t first move cross x).acceptance (either (basisMap f) (standardOracle E)) = 1 := by
  have oracle : either (basisMap f) (standardOracle E) = basisMap (Sum.map f fun p => (p.1, p.2 + E p.1)) := by
    ext (_ | _) (_ | _) <;> simp [either, standardOracle, basisMap_apply]
  rw [oracle]
  have early (s) (hs : s ≤ t) : (lap t first move cross x).state
      (basisMap (Sum.map f fun p => (p.1, p.2 + E p.1))) s = ket (.inl ((move ∘ f)^[s] first), ()) := by
    induction s with
    | zero => exact QueryAlgorithm.state_zero ..
    | succ s ih =>
      rw [QueryAlgorithm.state_succ, ih (by omega), Function.iterate_succ_apply']
      simp only [ite_eq_right (show s ≠ t by omega), basisMap_beside, basisMap_mulVec_ket]
      rfl
  rw [QueryAlgorithm.acceptance, QueryAlgorithm.prob, QueryAlgorithm.state_succ, QueryAlgorithm.state_succ,
    early t le_rfl]
  simp only [ite_eq_right (Nat.succ_ne_self t), ite_true, basisMap_beside, basisMap_mulVec_ket, Sum.map_inl, closes]
  rw [outcomeProb_ket]
  simp

/-- If `Z` does not depend on `E`, the lap is passed only as often as `Z` guesses `E x`. -/
theorem lap_ideal {Z : StatefulOracle Q} (valid : Z.IsValid) : ∃ w : Y → ℝ, (∀ y y', y ≠ y' → w y + w y' ≤ 1) ∧
    ∀ E, (lap t first move cross x).probAgainst (Z.beside (standardOracle E)) (· = true) = w (E x) := by
  let state (O : Op (X × Y)) (s : ℕ) : Ket (((Q ⊕ X × Y) × Unit) × Z.Memory) :=
    (lap t first move cross x).jointState (Z.beside O) s
  have called (O s) {ψ : Ket (((Q ⊕ X × Y) × Unit) × Z.Memory)} (left : ∀ u m, ψ ((.inr u, ()), m) = 0) :
      onOuter ((Z.beside O).call s) *ᵥ ψ = onOuter ((Z.beside 1).call s) *ᵥ ψ ∧
        ∀ u m, (onOuter ((Z.beside 1).call s) *ᵥ ψ) ((.inr u, ()), m) = 0 := by
    refine ⟨funext fun ⟨⟨u, ()⟩, m⟩ => ?_, fun u m => ?_⟩
    · cases u
      · rw [beside_inl, beside_inl]
      · rw [beside_inr, beside_inr]
        simp [left, mulVec, dotProduct]
    · rw [beside_inr]
      simp [left]
  have stepped (σ : Equiv.Perm (Q ⊕ X × Y)) (ψ : Ket (((Q ⊕ X × Y) × Unit) × Z.Memory)) (u m) :
      ((basisMap σ ⊗ₖ (1 : Op Unit)) ⊗ₖ (1 : Op Z.Memory) *ᵥ ψ) ((σ u, ()), m) = ψ ((u, ()), m) := by
    rw [basisMap_beside, basisMap_beside]
    exact basisMap_mulVec_image ((σ.injective.prodMap Function.injective_id).prodMap Function.injective_id) ψ
      ((u, ()), m)
  have early (O s) (hs : s ≤ t) : state O s = state 1 s ∧ ∀ u m, state 1 s ((.inr u, ()), m) = 0 := by
    induction s with
    | zero => exact ⟨rfl, fun u m => by simp [state, tensor, ket_apply]⟩
    | succ s ih =>
      obtain ⟨same, left⟩ := ih (by omega)
      simp only [state, QueryAlgorithm.jointState_succ, ite_eq_right (show s ≠ t by omega)] at same left ⊢
      exact ⟨by rw [same, (called O s left).1], fun u m => (stepped _ _ (.inr u) m).trans ((called O s left).2 u m)⟩
  have crossed (O) : state O (t + 1) = state 1 (t + 1) := by
    obtain ⟨same, left⟩ := early O t le_rfl
    simp only [state, QueryAlgorithm.jointState_succ] at same left ⊢
    rw [same, (called O t left).1]
  have normalized : IsState (state 1 (t + 1)) :=
    (lap t first move cross x).jointState_isState (valid.beside isUnitary_one) _
  refine ⟨fun y => outcomeProb (state 1 (t + 1)) (·.1.1 = .inr (x, -y)), fun y y' ne => ?_, fun E => ?_⟩
  · have exclusive := outcomeProb_mono (state 1 (t + 1)) (E := (·.1.1 = .inr (x, -y'))) (F := (¬ ·.1.1 = .inr (x, -y)))
      fun z h h' => ne (neg_injective (Prod.mk.inj (Sum.inr.inj (h'.symm.trans h))).2)
    linarith [normalized.outcomeProb_not (·.1.1 = .inr (x, -y))]
  · have single (ψ : Ket (((Q ⊕ X × Y) × Unit) × Z.Memory)) (u) :
        outcomeProb ψ (·.1.1 = u) = ∑ m, ‖ψ ((u, ()), m)‖ ^ 2 := by
      rw [outcomeProb_eq_sum_snd]
      exact Finset.sum_congr rfl fun m _ => (outcomeProb_congr _ fun z _ => by simp [Prod.ext_iff]).trans
        (outcomeProb_single (fun z => ψ (z, m)) (u, ()))
    rw [← crossed (standardOracle E), QueryAlgorithm.probAgainst, QueryAlgorithm.jointState_succ]
    simp only [ite_eq_right (Nat.succ_ne_self t), decide_eq_true_eq, single]
    refine Finset.sum_congr rfl fun m _ => congrArg (‖·‖ ^ 2) ((stepped _ _ (.inr (x, 0)) m).trans ?_)
    rw [beside_inr, standardOracle_mulVec, zero_sub]

end

/-- After a query to a round function, the answer has been added to the older half, which is the next round's input. -/
def nextRound {r : ℕ} {K G : Type} : Equiv.Perm ((Fin r × K × G) × G) where
  toFun p := ((finRotate r p.1.1, p.1.2.1, p.2), p.1.2.2)
  invFun p := (((finRotate r).symm p.1.1, p.1.2.1, p.2), p.1.2.2)
  left_inv _ := by simp only [Equiv.symm_apply_apply]
  right_inv _ := by simp only [Equiv.apply_symm_apply]

/-- One answer of an ideal cipher is guessed at most half of the time. -/
theorem ideal_rarely_guessed {K G : Type} [Finite K] [Finite G] [AddCommGroup G] [Nontrivial G] (k : K) {w : G → ℝ}
    (apart : ∀ y y', y ≠ y' → w y + w y' ≤ 1) : (idealCipher K G).ex (fun E => w (E (false, k, 0))) ≤ 1 / 2 := by
  obtain ⟨δ, ne⟩ := exists_ne (0 : G)
  simp only [idealCipher, Law.ex_map]
  let shift := Equiv.mulLeft fun _ : K => Equiv.addRight δ
  have notBoth (E : K → Equiv.Perm G) : w (shift E k 0) + w (E k 0) ≤ 1 :=
    apart (E k 0 + δ) _ fun same => ne (add_eq_left.1 same)
  have half := (unif _).ex_mono notBoth
  rw [Law.ex_add, ex_unif_equiv shift fun E => w (E k 0), Law.ex_const] at half
  change (unif _).ex (fun E : K → Equiv.Perm G => w (E k 0)) ≤ _
  linarith

/-- The lap of Section 2, from the plaintext zero and without the idle branch. For any number of rounds, it defeats
every oracle `Z` that does not depend on the cipher. -/
theorem lap_advantage (t n κ : ℕ) : ∃ D, D.queries = t + 2 ∧ ∀ Z : StatefulOracle _, Z.IsValid →
    1 / 2 ≤ (feistelNetwork (t + 1) (n + 1) κ).advantage (fun _ => Z) D := by
  obtain ⟨cross, crosses⟩ := Equiv.Perm.exists_extending_pair
    (f := fun p : Word (n + 1) × Word (n + 1) => Sum.inl ((Fin.last t, (0 : Word κ), p.1), p.2))
    (g := fun p => Sum.inr ((false, (0 : Word κ), (0 : Word (n + 1) × Word (n + 1))), -p))
    (fun _ _ same => by simpa [Prod.ext_iff] using same) fun _ _ same => by simpa using same
  refine ⟨lap t ((0, 0, 0), 0) nextRound cross (false, 0, 0), rfl, fun Z valid => le_trans ?_ (le_abs_self _)⟩
  have real (F : Fin (t + 1) × Word κ × Word (n + 1) → Word (n + 1)) :
      (lap t ((0, 0, 0), 0) nextRound cross (false, 0, 0)).acceptance
        (either (standardOracle F) (standardOracle (feistel F))) = 1 := by
    let block (s : ℕ) : Word (n + 1) × Word (n + 1) :=
      ((List.finRange (t + 1)).take s).foldl (fun x i => (x.2, x.1 + F (i, 0, x.2))) 0
    have step (s) (hs : s < t + 1) : block (s + 1) = ((block s).2, (block s).1 + F (⟨s, hs⟩, 0, (block s).2)) := by
      simp only [block]
      rw [List.take_succ_eq_append_getElem (by rwa [List.length_finRange]), List.foldl_append]
      simp
    have rounds (s) (hs : s < t + 1) : (nextRound ∘ fun p => (p.1, p.2 + F p.1))^[s] ((0, 0, 0), 0) =
        ((⟨s, hs⟩, 0, (block s).2), (block s).1) := by
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [Function.iterate_succ_apply', ih (by omega), step s (by omega)]
        exact Prod.ext (Prod.ext (finRotate_of_lt (by omega)) rfl) rfl
    refine lap_real _ _ _ _ _ _ _ ?_
    rw [rounds t t.lt_succ_self, feistel_encrypt, ← List.take_length (l := List.finRange _), List.length_finRange]
    exact (crosses _).trans (congrArg (fun p => Sum.inr (_, -p)) (step t t.lt_succ_self).symm)
  obtain ⟨w, apart, ideal⟩ := lap_ideal t ((0, 0, 0), 0) nextRound cross (false, 0, 0) valid
  simp only [feistelNetwork, real, ideal, Law.ex_const]
  linarith [ideal_rarely_guessed (0 : Word κ) apart]

/-- A forward query to a permutation is followed by the backward query that erases its input. -/
def eraseOrAdvance {r : ℕ} {G : Type} : Equiv.Perm ((Bool × Fin r × G) × G) where
  toFun
    | ((false, i, u), a) => ((true, i, a), u)
    | ((true, i, v), a) => ((false, finRotate r i, v), a)
  invFun
    | ((true, i, a), u) => ((false, i, u), a)
    | ((false, i, v), a) => ((true, (finRotate r).symm i, v), a)
  left_inv := by rintro ⟨⟨_ | _, _⟩, _⟩ <;> simp only [Equiv.symm_apply_apply]
  right_inv := by rintro ⟨⟨_ | _, _⟩, _⟩ <;> simp only [Equiv.apply_symm_apply]

/-- The same for Even–Mansour, with two queries in each round. -/
theorem evenMansour_lap_advantage (t n : ℕ) : ∃ D, D.queries = 2 * t + 3 ∧ ∀ Z : StatefulOracle _, Z.IsValid →
    1 / 2 ≤ (evenMansourCipher (t + 1) (n + 1)).advantage (fun _ => Z) D := by
  obtain ⟨cross, crosses⟩ := Equiv.Perm.exists_extending_pair
    (f := fun v : Word (n + 1) => Sum.inl ((true, Fin.last t, v), (0 : Word (n + 1))))
    (g := fun v => Sum.inr ((false, (0 : Word (n + 1)), (0 : Word (n + 1))), -v))
    (fun _ _ same => by simpa using same) fun _ _ same => by simpa using same
  refine ⟨lap (2 * t + 1) ((false, 0, 0), 0) eraseOrAdvance cross (false, 0, 0), rfl,
    fun Z valid => le_trans ?_ (le_abs_self _)⟩
  have real (P : Fin (t + 1) → Equiv.Perm (Word (n + 1))) :
      (lap (2 * t + 1) ((false, 0, 0), 0) eraseOrAdvance cross (false, 0, 0)).acceptance
        (either (standardOracle (cipherOf P)) (standardOracle (evenMansour (cipherOf P)))) = 1 := by
    let word (s : ℕ) : Word (n + 1) := ((List.finRange (t + 1)).take s).foldl (fun x i => P i (x + 0)) 0
    have step (s) (hs : s < t + 1) : word (s + 1) = P ⟨s, hs⟩ (word s) := by
      simp only [word]
      rw [List.take_succ_eq_append_getElem (by rwa [List.length_finRange]), List.foldl_append]
      simp
    have erased (s) (hs : s < t + 1) : word s + cipherOf P (true, ⟨s, hs⟩, word (s + 1)) = 0 := by
      simp [step s hs, cipherOf, bothWays, ZModModule.add_self]
    have rounds (s) (hs : s < t + 1) :
        (eraseOrAdvance ∘ fun p => (p.1, p.2 + cipherOf P p.1))^[2 * s + 1] ((false, 0, 0), 0) =
          ((true, ⟨s, hs⟩, word (s + 1)), word s) := by
      induction s with
      | zero => exact Prod.ext (Prod.ext rfl (Prod.ext rfl ((zero_add _).trans (step 0 hs).symm))) rfl
      | succ s ih =>
        rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), step (s + 1) hs]
        simp only [Function.comp_apply, erased s (by omega), eraseOrAdvance, Equiv.coe_fn_mk,
          finRotate_of_lt (show s < t by omega), zero_add]
        rfl
    refine lap_real _ _ _ _ _ _ _ ?_
    rw [rounds t t.lt_succ_self, erased]
    refine (crosses _).trans (congrArg (fun v => Sum.inr (_, -v)) ?_)
    simp only [word, evenMansour, add_zero, List.take_of_length_le List.length_finRange.le]
    rfl
  obtain ⟨w, apart, ideal⟩ := lap_ideal (2 * t + 1) ((false, 0, 0), 0) eraseOrAdvance cross (false, 0, 0) valid
  have guessed := ideal_rarely_guessed (0 : Word (n + 1)) apart
  simp only [evenMansourCipher, ideal, idealCipher, Law.ex_map, real, Law.ex_const] at guessed ⊢
  linarith

theorem withOracle_of_no_queries {S : Simulator Q R} (none : S.queries ≤ 0) (O : Op R) :
    S.withOracle O = S.withOracle 1 := by
  unfold Simulator.withOracle
  rw [Nat.le_zero.1 none]
  rfl

/-- So a simulator has to query the cipher, however many rounds there are. -/
theorem simulator_must_query (t n κ : ℕ) {ε : ℝ} :
    ((feistelNetwork (t + 1) (n + 1) κ).Indifferentiable (t + 2) 0 ε → 1 / 2 ≤ ε) ∧
    ((evenMansourCipher (t + 1) (n + 1)).Indifferentiable (2 * t + 3) 0 ε → 1 / 2 ≤ ε) := by
  obtain ⟨D, queries, wins⟩ := lap_advantage t n κ
  obtain ⟨D', queries', wins'⟩ := evenMansour_lap_advantage t n
  constructor <;> rintro ⟨S, none, secure⟩ <;> simp only [withOracle_of_no_queries none] at secure
  exacts [(wins _ (S.isValid_withOracle isUnitary_one)).trans (secure D queries.le),
    (wins' _ (S.isValid_withOracle isUnitary_one)).trans (secure D' queries'.le)]

section
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- The simulator that passes each call on to its oracle. -/
@[reducible] def relay (blank : Q) : Simulator Q Q where
  Memory := Unit
  start := ket (blank, ())
  start_isState := isState_ket _
  queries := 1
  step _ := basisMap fun p => (p.2.1, p.1, p.2.2)
  step_isUnitary _ := isIsometry_basisMap fun _ _ same => by simp_all [Prod.ext_iff]

/-- With one query in each call, an ideal object passes for itself without error. -/
theorem relay_perfect (μ : Law (X → Y)) (x : X) (q : ℕ) : (Construction.mk μ μ id).Indifferentiable q 1 0 := by
  refine ⟨relay (x, 0), le_rfl, fun D _ => le_of_eq (abs_eq_zero.2 (sub_eq_zero.2 (Law.ex_congr _ fun E => ?_)))⟩
  have call (t) : ((relay (x, (0 : Y))).withOracle (standardOracle E)).call t = standardOracle E ⊗ₖ 1 := by
    simp only [evolve, Matrix.mul_one, standardOracle, basisMap_beside, beside_basisMap, basisMap_mul_basisMap]
    rfl
  refine (D.probAgainst_of_stateless (S := ((relay (x, (0 : Y))).withOracle (standardOracle E)).beside _)
    (isState_ket _) (fun t => ?_) _).symm
  refine (congrArg (fun U => (either U _).submatrix _ _) (call t)).trans ?_
  ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp [either]

end

/-! ## Interference: a simulator must keep no trace -/

/-- A Hadamard gate on the input bit and on the response bit. -/
def hadamards : Op (Bool × F2) :=
  of fun a b => (if a.1 ∧ b.1 then -1 else 1) * (if a.2 = 1 ∧ b.2 = 1 then -1 else 1) / 2

/-- Queries the first interface on the uniform superposition, which a function leaves as it is, and tests for it. -/
@[reducible] def interfere : QueryAlgorithm ((Bool × F2) ⊕ R) Bool where
  Work := Unit
  queries := 1
  start z := z.1.elim (fun _ => 1 / 2) 0
  start_isState := by
    simp [IsState, normSq, Fintype.sum_prod_type, Fintype.sum_sum_type]
    norm_num
  step _ := either hadamards 1 ⊗ₖ 1
  step_isUnitary _ := by
    refine (IsIsometry.either ?_ isUnitary_one).kronecker isUnitary_one
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [show (Finset.univ : Finset F2) = {0, 1} from rfl]
    cases a <;> cases c <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one d with rfl | rfl <;>
      simp [hadamards, Matrix.one_apply] <;> norm_num
  output z := z.1 = .inl (false, 0)

theorem interfere_answered (Z : StatefulOracle (Bool × F2)) (O : Op R) :
    outcomeProb ((either hadamards 1 ⊗ₖ (1 : Op Unit)) ⊗ₖ (1 : Op Z.Memory) *ᵥ onOuter ((Z.beside O).call 0) *ᵥ
      tensor (interfere (R := R)).start Z.start) ((interfere (R := R)).output ·.1 = true) =
      ∑ m, ‖∑ u, (Z.call 0 *ᵥ fun p => Z.start p.2) (u, m) / 4‖ ^ 2 := by
  have called (u m) : (onOuter ((Z.beside O).call 0) *ᵥ tensor (interfere (R := R)).start Z.start) ((.inl u, ()), m) =
      (Z.call 0 *ᵥ fun p => Z.start p.2) (u, m) / 2 := by
    rw [beside_inl]
    simp only [mulVec, dotProduct, tensor, Sum.elim_inl, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  generalize onOuter ((Z.beside O).call 0) *ᵥ tensor (interfere (R := R)).start Z.start = ψ at called
  rw [outcomeProb_eq_sum_snd]
  refine Finset.sum_congr rfl fun m _ => ((outcomeProb_congr _ fun z _ => by simp [Prod.ext_iff]).trans
    (outcomeProb_single _ (.inl (false, 0), ()))).trans (congrArg (‖·‖ ^ 2) ?_)
  simp only [mulVec, dotProduct] at called ⊢
  simp [Fintype.sum_prod_type (α₂ := Z.Memory), Fintype.sum_prod_type (α₂ := Unit), Fintype.sum_sum_type, either,
    Matrix.one_apply, hadamards, called]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Gives the answer of `E` to every query, and adds the input bit to its memory. -/
@[reducible] def recorder (E : Bool → F2) : StatefulOracle (Bool × F2) where
  Memory := Bool
  start := ket false
  call _ := basisMap fun p => ((p.1.1, p.1.2 + E p.1.1), xor p.2 p.1.1)

/-- One query catches it half of the time, whether or not the choice of the interface is measured. -/
theorem recorder_caught (μ : Law (Bool → F2)) :
    (Construction.mk μ μ id).advantage recorder interfere = 1 / 2 ∧
      (Construction.mk μ μ id).measuredAdvantage recorder interfere = 1 / 2 := by
  have coherent (Z : StatefulOracle (Bool × F2)) (O : Op (Bool × F2)) : interfere.probAgainst (Z.beside O) (· = true) =
      ∑ m, ‖∑ u, (Z.call 0 *ᵥ fun p => Z.start p.2) (u, m) / 4‖ ^ 2 := by
    rw [← interfere_answered Z O, QueryAlgorithm.probAgainst, interfere.jointState_succ _ 0,
      QueryAlgorithm.jointState_zero]
  have measured (Z : StatefulOracle (Bool × F2)) (O : Op (Bool × F2)) : measuredAcceptance interfere Z O =
      ∑ m, ‖∑ u, (Z.call 0 *ᵥ fun p => Z.start p.2) (u, m) / 4‖ ^ 2 := by
    rw [← interfere_answered Z O,
      measuredAcceptance_eq_measuredFrom _ (fun _ => either hadamards 1 ⊗ₖ 1) fun _ _ _ => rfl]
    refine (measuredFrom_succ_of_certain (b := true) ?_).trans rfl
    rintro ⟨⟨_ | _, _⟩, _⟩ <;> simp [tensor]
  have real (E : Bool → F2) : ∑ m, ‖∑ u, ((memoryless (standardOracle E)).call 0 *ᵥ
      fun p => (memoryless (standardOracle E)).start p.2) (u, m) / 4‖ ^ 2 = 1 := by
    dsimp only
    rw [standardOracle, basisMap_beside,
      basisMap_mulVec_of_involutive fun ⟨⟨x, y⟩, _⟩ => by simp [add_assoc, ZModModule.add_self]]
    simp [ket_apply]
  have ideal (E : Bool → F2) : ∑ m, ‖∑ u, ((recorder E).call 0 *ᵥ fun p => (recorder E).start p.2) (u, m) / 4‖ ^ 2 =
      1 / 2 := by
    dsimp only
    rw [basisMap_mulVec_of_involutive fun ⟨⟨x, y⟩, _⟩ => by simp [add_assoc, ZModModule.add_self]]
    simp [ket_apply, Fintype.sum_prod_type]
    norm_num
  simp only [Construction.advantage, Construction.measuredAdvantage, acceptance_either_eq_probAgainst, coherent,
    measured, real, ideal, Law.ex_const]
  norm_num [abs_of_pos]

/-- Queries both interfaces in superposition, with a uniform response register, and tests for that state. -/
@[reducible] def interfereAcross : QueryAlgorithm ((Unit × F2) ⊕ (Unit × F2)) Bool where
  Work := Unit
  queries := 1
  start _ := 1 / 2
  start_isState := by
    simp [IsState, normSq]
    norm_num
  step _ := of fun a b => hadamards (a.1.isLeft, a.1.elim (·.2) (·.2)) (b.1.isLeft, b.1.elim (·.2) (·.2))
  step_isUnitary _ := by
    ext ⟨⟨_, b⟩ | ⟨_, b⟩, _⟩ ⟨⟨_, d⟩ | ⟨_, d⟩, _⟩ <;> rcases F2.eq_zero_or_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_one d with rfl | rfl <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, show (Finset.univ : Finset F2) = {0, 1} from rfl, hadamards,
        Matrix.one_apply] <;> norm_num
  output z := z.1 = .inr ((), 0)

/-- Gives the answer of `E` to every query, and notes that it has been called. -/
@[reducible] def caller (E : Unit → F2) : StatefulOracle (Unit × F2) where
  Memory := Bool
  start := ket false
  call _ := basisMap fun p => ((p.1.1, p.1.2 + E p.1.1), !p.2)

/-- It is caught if the choice of the interface is in superposition. So a simulator that counts its calls needs
Definition 7.8. -/
theorem caller_caught (μ : Law (Unit → F2)) : (Construction.mk μ μ id).advantage caller interfereAcross = 1 / 2 := by
  have accepts (Z : StatefulOracle (Unit × F2)) (E : Unit → F2) :
      interfereAcross.probAgainst (Z.beside (standardOracle E)) (· = true) =
        ∑ m, ‖∑ u, ((Z.call 0 *ᵥ fun p => Z.start p.2) (u, m) + Z.start m) / 4‖ ^ 2 := by
    rw [QueryAlgorithm.probAgainst, interfereAcross.jointState_succ _ 0, QueryAlgorithm.jointState_zero]
    have left (u m) : (onOuter ((Z.beside (standardOracle E)).call 0) *ᵥ tensor interfereAcross.start Z.start)
        ((.inl u, ()), m) = (Z.call 0 *ᵥ fun p => Z.start p.2) (u, m) / 2 := by
      rw [beside_inl]
      simp only [mulVec, dotProduct, tensor, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have right (u m) : (onOuter ((Z.beside (standardOracle E)).call 0) *ᵥ tensor interfereAcross.start Z.start)
        ((.inr u, ()), m) = Z.start m / 2 := by
      rw [beside_inr, standardOracle_mulVec]
      exact one_div_mul_eq_div ..
    generalize onOuter ((Z.beside (standardOracle E)).call 0) *ᵥ tensor interfereAcross.start Z.start = ψ at left right
    rw [outcomeProb_eq_sum_snd]
    refine Finset.sum_congr rfl fun m _ => ((outcomeProb_congr _ fun z _ => by simp [Prod.ext_iff]).trans
      (outcomeProb_single _ (.inr ((), 0), ()))).trans (congrArg (‖·‖ ^ 2) ?_)
    generalize (Z.call 0 *ᵥ fun p => Z.start p.2) = χ at left
    simp [mulVec, dotProduct, Fintype.sum_prod_type (α₂ := Z.Memory), Fintype.sum_prod_type (α₂ := Unit),
      Fintype.sum_sum_type, Matrix.one_apply, hadamards, left, right, Fintype.sum_prod_type (α₂ := F2),
      show (Finset.univ : Finset F2) = {0, 1} from rfl]
    ring
  have real (E : Unit → F2) : ∑ m, ‖∑ u, (((memoryless (standardOracle E)).call 0 *ᵥ
      fun p => (memoryless (standardOracle E)).start p.2) (u, m) + (memoryless (standardOracle E)).start m) / 4‖ ^ 2 =
      1 := by
    dsimp only
    rw [standardOracle, basisMap_beside,
      basisMap_mulVec_of_involutive fun ⟨⟨x, y⟩, _⟩ => by simp [add_assoc, ZModModule.add_self]]
    simp [ket_apply]
    norm_num
  have ideal (E : Unit → F2) :
      ∑ m, ‖∑ u, (((caller E).call 0 *ᵥ fun p => (caller E).start p.2) (u, m) + (caller E).start m) / 4‖ ^ 2 =
        1 / 2 := by
    dsimp only
    rw [basisMap_mulVec_of_involutive fun ⟨⟨x, y⟩, _⟩ => by simp [add_assoc, ZModModule.add_self]]
    simp [ket_apply]
    norm_num
  simp only [Construction.advantage, acceptance_either_eq_probAgainst, id, accepts, real, ideal, Law.ex_const]
  norm_num [abs_of_pos]

/-! ## Circuits -/

/-- A circuit reaches its oracle only through the gates that are counted as queries. -/
theorem op_of_no_queries [Layout Q] [Layout X] [Layout Y] [AddCommGroup Y] {code : Code} (none : code.queries = 0)
    (f g : X → Y) : code.op (Q := Q) f = code.op g := by
  unfold Code.op
  congr 1
  induction code with
  | nil => rfl
  | cons c code ih =>
    obtain ⟨_ | k, l⟩ := c
    · simp [Code.queries] at none
    · rw [codeOp, codeOp, ih (by simpa [Code.queries] using none)]
      rfl

/-- An attacker has the T gate, which the simulators do without. -/
theorem t_gate [Layout X] [Layout Y] [AddCommGroup Y] (f : X → Y) :
    Code.op (Q := Fin 1 → Bool) [(some 5, [0])] f = (QGate.phase (Real.pi / 4)).matrix ∧
      ¬ Code.Uses [(some 5, [0])] 4 := by
  refine ⟨?_, by simp [Code.Uses]⟩
  have placed := gateAt_ofFn (QGate.phase ((1 : ℕ) * Real.pi / 4)) (Function.Embedding.refl (Fin 1))
  refine ((Matrix.one_mul _).trans placed).trans ?_
  ext y x
  simp [onWires]
  rfl

/-! ## Formal variables do not see everything -/

/-- Makes a test on the only word, and applies `π` if it passes. -/
def testOne (kind : TestKind) (π : Equiv.Perm (Bool × Bool)) : Step (Bool × Bool) Unit :=
  .test kind (fun _ => .query 1 fun passed => .leaf (if passed then π else 1)) fun _ _ => rfl

theorem testOne_inv (kind : TestKind) {π : Equiv.Perm (Bool × Bool)} (h : π.symm = π) :
    (testOne kind π).inv = testOne kind π := by
  simp [testOne, Step.inv, Complexity.DecisionTree.relabel, apply_ite Equiv.symm, h, Equiv.Perm.one_def]

def flipIfZero := testOne .equality ((Equiv.swap false true).prodCongr 1)

def flipIfUniform := testOne .uniformity (Equiv.prodCongr 1 (Equiv.swap false true))

/-- On formal variables the two tests commute, so making each twice does nothing. -/
theorem twice_trivial :
    TestCircuit.SymbolicallyTrivial [flipIfZero, flipIfUniform, flipIfZero, flipIfUniform] .univ {1} := by
  classical
  refine fun K _ ⟨a, b⟩ _ x => ⟨1, rfl, .refl _ _, fun _ _ => rfl, Prod.ext ?_ rfl⟩
  by_cases zero : Passes K .equality x 1 <;> by_cases uniform : Passes K .uniformity x 1 <;>
    simp [TestCircuit.run, flipIfZero, flipIfUniform, testOne, Step.run, leafAt_query, Symmetry.apply, zero, uniform]

/-- Making one of the tests once is not trivial: the zero word passes the first, and a fresh variable the second. -/
theorem once_not_trivial : ¬ TestCircuit.SymbolicallyTrivial [flipIfZero] .univ {1} ∧
    ¬ TestCircuit.SymbolicallyTrivial [flipIfUniform] .univ {1} := by
  classical
  constructor <;> intro h
  · obtain ⟨_, rfl, φ, -, run⟩ := h ⊥ Submodule.fg_bot (false, false) trivial 0
    have zero : Passes (⊥ : Submodule F2 FormalSum) .equality (0 : Unit → FormalSum) 1 := by
      simp [Passes, combine_eq_sum]
    simpa [TestCircuit.run, flipIfZero, testOne, Step.run, leafAt_query, Symmetry.apply, zero]
      using congrArg Prod.fst run
  · obtain ⟨_, rfl, φ, -, run⟩ := h ⊥ Submodule.fg_bot (false, false) trivial fun _ => Finsupp.single 0 1
    have fresh : Passes (⊥ : Submodule F2 FormalSum) .uniformity (fun _ : Unit => Finsupp.single 0 1) 1 :=
      ⟨Finsupp.lapply 0, by simp, by simp⟩
    simpa [TestCircuit.run, flipIfUniform, testOne, Step.run, leafAt_query, Symmetry.apply, fresh]
      using congrArg Prod.fst run

/-- Exchanges two words. -/
def exchange : Step Unit (Fin 2) := .linear 1 fun _ => ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

/-- This is trivial up to the symmetry that exchanges them, and not otherwise, since one of the words may be known. -/
theorem exchange_trivial : TestCircuit.SymbolicallyTrivial [exchange] .univ {(1, Equiv.swap 0 1)} ∧
    ¬ TestCircuit.SymbolicallyTrivial [exchange] .univ {1} := by
  have run (K : Submodule F2 FormalSum) (x : Fin 2 → FormalSum) :
      TestCircuit.run [exchange] K ((), x) = ((), x ∘ Equiv.swap 0 1) :=
    Prod.ext rfl (funext fun i => by fin_cases i <;> simp [TestCircuit.run, exchange, Step.run, combine_eq_sum])
  refine ⟨fun K _ _ _ x => ⟨_, rfl, .refl _ _, fun _ _ => rfl, run K x⟩, fun h => ?_⟩
  obtain ⟨_, rfl, φ, fixes, same⟩ :=
    h (.span F2 {.single 0 1}) (Submodule.fg_span_singleton _) () trivial ![.single 0 1, 0]
  have first := congrFun (congrArg Prod.snd ((run _ _).symm.trans same)) 0
  simp [Symmetry.apply, fixes _ (Submodule.mem_span_singleton_self _), eq_comm] at first

/-- The circuit of `twice_trivial` makes two tests of each kind, and its costs are 2. -/
theorem twice_cost (kind : TestKind) (cost : ℝ) :
    TestCircuit.CostAtMost [flipIfZero, flipIfUniform, flipIfZero, flipIfUniform] .univ kind cost ↔ 2 ≤ cost := by
  classical
  constructor
  · rintro ⟨d, total, deep⟩
    have lower (j) := deep ⊥ Submodule.fg_bot (false, false) trivial 0 j
    have first := lower ⟨0, by simp⟩
    have second := lower ⟨1, by simp⟩
    have third := lower ⟨2, by simp⟩
    have fourth := lower ⟨3, by simp⟩
    have root {k : ℕ} (pos : 1 ≤ k) : (1 : ℝ) ≤ √k := Real.one_le_sqrt.2 (Nat.one_le_cast.2 pos)
    change ∑ j : Fin 4, √(d j) ≤ cost at total
    rw [Fin.sum_univ_four] at total
    cases kind
    · linarith [root (k := d 0) first, root (k := d 2) third, Real.sqrt_nonneg (d 1), Real.sqrt_nonneg (d 3)]
    · linarith [root (k := d 1) second, root (k := d 3) fourth, Real.sqrt_nonneg (d 0), Real.sqrt_nonneg (d 2)]
  · intro large
    have total (d : Fin 4 → ℕ) (root : ∀ j, √(d j) = d j) (sum : (d 0 + d 1 + d 2 + d 3 : ℝ) = 2) :
        ∑ j, √(d j) ≤ cost := by
      simpa only [root, Fin.sum_univ_four, sum]
    cases kind
    · exact ⟨![1, 0, 1, 0], total _ (by simp [Fin.forall_fin_succ]) (by simp [one_add_one_eq_two]),
        fun _ _ _ _ _ j => by fin_cases j <;> rfl⟩
    · exact ⟨![0, 1, 0, 1], total _ (by simp [Fin.forall_fin_succ]) (by simp [one_add_one_eq_two]),
        fun _ _ _ _ _ j => by fin_cases j <;> rfl⟩

/-- So it meets the hypotheses of the theorem on symbolic execution, and does little. -/
theorem twice_close (n : ℕ) (ψ : Ket ((Bool × Bool) × (Unit → Word n))) :
    ‖TestCircuit.op n [flipIfZero, flipIfUniform, flipIfZero, flipIfUniform] *ᵥ ψ - ψ‖₂ ≤
      46 / 2 ^ (n / 4 : ℝ) * ‖ψ‖₂ := by
  have bound := symbolic_execution _ _ _ _ _ 2 2 twice_trivial one_le_two ((twice_cost ..).2 le_rfl) one_le_two
    ((twice_cost ..).2 le_rfl) n ψ (by simp) (by rintro _ rfl z; rfl)
  rwa [Real.sqrt_mul_self zero_le_two, show (23 * 2 : ℝ) = 46 by norm_num] at bound

section
variable {n : ℕ}

private theorem tested (x : Unit → Word n) : combine x 1 = 0 ↔ x = 0 := by
  simp [combine_eq_sum, funext_iff (f := x), Unique.forall_iff]

private theorem flipIfZero_op : flipIfZero.op n =
    basisMap fun z => ((if z.2 = 0 then Equiv.swap false true z.1.1 else z.1.1, z.1.2), z.2) := by
  refine congrArg basisMap (funext fun ⟨c, x⟩ => ?_)
  by_cases zero : x = 0 <;> simp [flipIfZero, testOne, Step.run, leafAt_query, tested, zero, Prod.map]

private theorem flipIfUniform_op (c' c x' x) : flipIfUniform.op n (c', x') (c, x) = ∑ χ,
    if c' = (c.1, if χ = 0 then Equiv.swap false true c.2 else c.2) then fourier n x' χ * fourier n χ x else 0 := by
  simp only [flipIfUniform, testOne, Step.op, mul_basisMap]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single c fun d other => by simp [other]]
  refine Finset.sum_congr rfl fun χ _ => ?_
  by_cases zero : χ = 0 <;> simp [Step.run, leafAt_query, tested, zero, Matrix.one_apply, Prod.map]

end

/-- On quantum states they do not commute. -/
theorem tests_disturb (n : ℕ) :
    flipIfUniform.op (n + 1) * flipIfZero.op (n + 1) ≠ flipIfZero.op (n + 1) * flipIfUniform.op (n + 1) := by
  have one : (1 : Unit → Word (n + 1)) ≠ 0 := fun same => one_ne_zero (α := F2) (congrFun₂ same () 0)
  intro commute
  have entry := congrFun (congrArg (· *ᵥ ket ((false, false), 0)) commute) ((true, true), 1)
  simp only [← mulVec_mulVec, flipIfZero_op, basisMap_mulVec_ket] at entry
  rw [basisMap_mulVec_of_involutive fun ⟨c, x⟩ => by by_cases zero : x = 0 <;> simp [zero]] at entry
  simp [flipIfUniform_op, one, fourier_apply] at entry

/-- So the circuit of `twice_trivial` does something, and the theorem on symbolic execution needs its error term. -/
theorem twice_not_identity (n : ℕ) :
    TestCircuit.op (n + 1) [flipIfZero, flipIfUniform, flipIfZero, flipIfUniform] ≠ 1 := by
  have involution (S : Step (Bool × Bool) Unit) (same : S.inv = S) : S.op (n + 1) * S.op (n + 1) = 1 := by
    simpa only [IsUnitary, IsIsometry, ← Step.op_inv, same] using S.isUnitary_op (n := n + 1)
  have zero := involution flipIfZero (testOne_inv _ rfl)
  have uniform := involution flipIfUniform (testOne_inv _ rfl)
  intro identity
  have conjugated := congrArg (flipIfUniform.op (n + 1) * · * flipIfZero.op (n + 1)) identity
  simp only [TestCircuit.op, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc, uniform] at conjugated
  rw [Matrix.mul_assoc, zero, Matrix.mul_one] at conjugated
  exact tests_disturb n conjugated.symm

end QuantumIdealCipher.Sanity
