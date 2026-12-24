import NoQuantumKEM.Attack
import NoQuantumKEM.Sanity.BasisStates
import Shared.Probability.Birthday
import Shared.Probability.Part
import Shared.Quantum.Algorithms.Collision
import Shared.Quantum.Queries.Inversion

/-!
# Eavesdropping is not free

Theorem 1.1 would say nothing if the definition of `success` showed Eve the oracle, the secret key or Bob's key. Here
are two schemes against which she provably fails.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Matrix Shared.Quantum
open Cryptography (QueryAlg)
open Fintype (card)
open scoped Kronecker

variable {X : Register} (Y : Register) [AddCommGroup Y]

/-! ## Eve needs her queries -/

/-- The silly scheme of Section 4.1. The secret key and the encapsulated key are both `H x`, and nothing is sent. -/
abbrev silly (x : X) : KEM X Y where
  PublicKey := ⟨Unit⟩
  SecretKey := Y
  Key := Y
  Ciphertext := ⟨Unit⟩
  gen := askOnce (fun _ => (x, 0)) fun (_, y) => ((), y)
  enc _ := askOnce (fun _ => (x, 0)) fun (_, y) => (y, ())
  dec _ := compute Prod.fst

/-- It meets the hypotheses of Theorem 1.1. -/
theorem silly_hasSize (x : X) {S : ℕ} (short : card Y ≤ 2 ^ S) : (silly Y x).HasSize S 1 :=
  ⟨fun _ => le_rfl, .inl ⟨Nat.one_le_two_pow, short⟩⟩

/-- So it is an example of the objects with which Section 10 works. -/
theorem silly_exchange (x : X) {S : ℕ} (short : card Y ≤ 2 ^ S) :
    ∃ (p : Parameters) (key : (silly Y x).ShortKey () S), Nonempty (Exchange X Y key.Witness Y ⟨Unit⟩ p.n) :=
  let ⟨key⟩ := (silly_hasSize Y x short).shortKey ()
  ⟨⟨1, 1, 1, le_rfl, le_rfl, one_pos, le_rfl⟩, key, ⟨KEM.exchange (silly_hasSize Y x short) key⟩⟩

theorem silly_completeness (x : X) : (silly Y x).completeness = 1 := by
  simp only [KEM.completeness, stateWith, one_eq_basisState, standardOracle, run_askOnce, branch_basisState,
    smul_kronecker, kronecker_smul, prob_smul, basisState_kronecker, prob_compute]
  simp [Law.ex_const]

/-- Without queries, Eve can only guess. -/
theorem silly_success (x : X) (eve : (silly Y x).Eavesdropper) (idle : (eve ()).queries = 0) :
    (silly Y x).success eve = 1 / card Y := by
  have blind (O) : (eve ()).prob O = (eve ()).prob 1 := by
    unfold QueryChannel.prob QueryChannel.run QueryChannel.isometry
    rw [idle, evolve_zero, evolve_zero]
  calc _ = (unif (X → Y)).ex fun H => (eve ()).prob 1 (basisState ()) (· = H x) := by
        simp only [KEM.success, recovery, ← trace_stateWith, stateWith, one_eq_basisState, standardOracle, run_askOnce,
          branch_basisState, prob_smul, blind (basisMap _)]
        simp [trace_basisState]
    _ = (∑ y, (eve ()).prob 1 (basisState ()) (· = y)) / card Y := by
        rw [← ex_unif, ← ex_unif_comp (law_apply (K := fun _ => Y) x)]
    _ = _ := congrArg (· / _) <| ((isPOVM_proj fun y : Y => y).sum_expectation _).trans
        (((eve ()).isChannel_run isUnitary_one).isDensity (isState_ket ()).isDensity).re_trace

/-! ## The same in the other experiments -/

/-- The silly scheme in the setting of Section 12. -/
abbrev sillyKeys (x : X) : ClassicalKeyKEM X Y where
  PublicKey := ⟨Unit⟩
  SecretKey := Y
  Key := Y
  Ciphertext := ⟨Unit⟩
  keys H := .pure ((), H x)
  enc := (silly Y x).enc
  dec y := compute fun _ => y

theorem sillyKeys_completeness (x : X) : (sillyKeys Y x).completeness = 1 := by
  simp only [ClassicalKeyKEM.completeness, Law.ex_pure, recovery, stateWith, one_eq_basisState, standardOracle,
    run_askOnce, branch_basisState, prob_smul, prob_compute]
  simp [Law.ex_const]

theorem sillyKeys_success (x : X) (eve : Unit → TwoPhase X Y ⟨Unit⟩ Y) (idle : (eve ()).QueriesAtMost 0 0) :
    (sillyKeys Y x).success eve = 1 / card Y := by
  obtain ⟨B, few, same⟩ := (eve ()).exists_queryChannel idle le_rfl le_rfl
  rw [← silly_success Y x (fun _ => B) (by simpa using few)]
  refine Law.ex_congr _ fun H => ?_
  have certain : probOf (silly Y x).gen (standardOracle H) () = 1 := by
    simpa using sum_probOf (silly Y x).gen (isUnitary_standardOracle H)
  simp only [Law.ex_pure, Fintype.sum_unique, certain, one_mul, recovery, QueryChannel.prob, same]

theorem silly_hasClassicalCiphertexts (x : X) : (silly Y x).HasClassicalCiphertexts :=
  fun _ _ _ => isDiag_of_subsingleton _

/-- With values of one bit, it meets all the hypotheses of `ClassicalEavesdropper`. -/
theorem silly_bit (x : X) :
    let M := silly ⟨Bool⟩ x
    M.HasSize 1 1 ∧ M.Key = ⟨Bool⟩ ∧ M.HasClassicalCiphertexts ∧ card (M.PublicKey × M.Ciphertext) ≤ 2 ^ 1 :=
  ⟨silly_hasSize _ x le_rfl, rfl, silly_hasClassicalCiphertexts _ x, one_le_two⟩

theorem silly_classicalSuccess_eq (x : X) (eve : Unit → Unit → QueryAlg X Y Y) :
    (silly Y x).classicalSuccess eve = (unif (X → Y)).pr fun H => (eve () ()).run H = H x := by
  rw [Law.pr_eq]
  refine Law.ex_congr _ fun H => ?_
  simp only [Fintype.sum_unique, probOf, QueryChannel.prob, one_eq_basisState, standardOracle, run_askOnce,
    expectation_basisState, zero_add, ite_true, one_mul]

/-- A classical Eve wins with one query, and can only guess without it. -/
theorem silly_classicalSuccess (x : X) (y : Y) :
    (silly Y x).classicalSuccess (fun _ _ => .query x) = 1 ∧
    (silly Y x).classicalSuccess (fun _ _ => .ret y) = 1 / card Y := by
  simp only [silly_classicalSuccess_eq]
  exact ⟨Law.pr_eq_one _ fun _ => rfl,
    (Law.pr_congr _ fun _ => eq_comm).trans (pr_eq_of_unif (law_apply (K := fun _ => Y) x) y)⟩

/-- All three agree only if the eavesdropper who passes the ciphertext on has the key. -/
theorem silly_allAgree (x : X) (tap : Unit → QueryChannel (X × Y) Unit (Y × Unit)) (idle : (tap ()).queries = 0) :
    (silly Y x).allAgree tap = 1 / card Y := by
  obtain ⟨eve, few, run⟩ := (costs_run (tap ())).map isChannel_traceRight
  rw [← silly_success Y x (fun _ => eve) (Nat.le_zero.1 (few.trans idle.le))]
  refine Law.ex_congr _ fun H => ?_
  have key : stateWith (silly Y x).gen (standardOracle H) () = basisState (H x) := by
    simp [stateWith, one_eq_basisState, standardOracle, run_askOnce, branch_basisState]
  have sent (K) : stateWith ((silly Y x).enc ()) (standardOracle H) K =
      (if H x = K then 1 else 0 : ℝ) • basisState () := by
    simp only [stateWith, one_eq_basisState, standardOracle, run_askOnce, branch_basisState, zero_add]
  simp only [Fintype.sum_unique, recovery, ← trace_stateWith, key, sent, trace_basisState, Complex.one_re, one_mul]
  refine Finset.sum_congr rfl fun K _ => ?_
  split_ifs with same
  · rw [QueryChannel.prob, QueryChannel.prob, run, run_compute_eq_sum, ← same]
    simp [expectation_proj, Fintype.sum_prod_type, Matrix.sum_apply, basisState, ketbra_apply, ket_apply,
      traceRight_apply, branch_apply]
  · rw [QueryChannel.prob, run_compute_eq_sum]
    simp [QueryChannel.prob, QueryChannel.run, branch_apply]

/-! ## The keys have to be bounded -/

variable {Y}

/-- An algorithm that draws a uniform `x`, and outputs it with the ciphertext `H x`. -/
theorem exists_hashing : ∃ enc : QueryChannel (X × Y) Unit (X × Y), enc.queries ≤ 1 ∧
    ∀ H x, stateWith enc (standardOracle H) x = (unif X).mass x • basisState (H x) := by
  obtain ⟨enc, queries, run⟩ := Costs.mix (unif X) fun x => costs_run (askOnce (fun _ : Unit => (x, (0 : Y))) id)
  refine ⟨enc, queries, fun H x => ?_⟩
  rw [stateWith, run, (hasKraus_branch x).map_averageState]
  simp [one_eq_basisState, standardOracle, run_askOnce, branch_basisState, averageState_eq_sum]

variable (X Y)

/-- A scheme with a long secret key can be secure. Let the secret key be the whole table of `H`, the
encapsulated key a uniform `x`, and the ciphertext `H x`. Then Eve does no better than Grover's algorithm. -/
theorem long_secret_key_is_secure : ∃ M : KEM X Y,
    (∀ pk, (M.enc pk).queries + (M.dec pk).queries ≤ 1) ∧
    1 - card X ^ 2 / card Y ≤ M.completeness ∧
    ∀ (eve : M.Eavesdropper) (q : ℕ), (∀ pk, (eve pk).queries ≤ q) →
      M.success eve ≤ (2 * q + 1) ^ 2 * (1 / card X + 1 / card Y) := by
  obtain ⟨enc, queries, hashes⟩ := exists_hashing (X := X) (Y := Y)
  obtain ⟨gen, -, reads⟩ := Costs.afterSampling (.read_table (fun H : X → Y => H) .univ) fun table =>
    costs_run (compute fun _ : Unit => ((), table))
  have table (H : X → Y) : stateWith gen (standardOracle H) () = basisState H := by
    simp [stateWith, reads, one_eq_basisState, run_compute, branch_basisState]
  refine ⟨⟨⟨Unit⟩, ⟨X → Y⟩, X, Y, gen, fun _ => enc, fun _ => compute fun (H, y) => Function.invFun H y⟩,
    fun _ => queries, ?_, fun eve q few => ?_⟩
  · calc _ ≤ (unif (X → Y)).pr Function.Injective := by
          linarith [pr_not_injective (ι := X) (α := Y), (unif (X → Y)).pr_not Function.Injective]
      _ ≤ (unif (X → Y)).ex fun H => (unif X).ex fun x => if Function.invFun H (H x) = x then 1 else 0 := by
          rw [Law.ex_comm, ← (unif X).ex_const (Law.pr _ _)]
          refine Law.ex_mono _ fun x => ?_
          rw [Law.ex_ite, mul_one, mul_zero, add_zero]
          exact Law.pr_mono _ fun H injective => Function.leftInverse_invFun injective x
      _ = _ := by
          simp only [KEM.completeness, Fintype.sum_unique, table, hashes, kronecker_smul, prob_smul,
            basisState_kronecker, prob_compute, (unif X).ex_eq_sum, Law.mass_def]
  · choose A small same using fun y : Y => ((eve ()).hasQueryChannel standardOracle).exists_algorithm
      (isState_ket y).isDensity
    refine le_trans (Law.ex_mono _ fun H => ?_) (randomFunction_oneWay A fun y => (small y).trans (few ()))
    calc _ = (unif X).ex fun x => (eve ()).prob (standardOracle H) (basisState (H x)) (· = x) := by
          simp only [Fintype.sum_unique, recovery, ← trace_stateWith, table, hashes, prob_smul, (unif X).ex_eq_sum,
            trace_basisState, Complex.one_re, one_mul, Law.mass_def]
      _ ≤ _ := Law.ex_mono _ fun x => (same _ H _).ge.trans ((A _).prob_mono _ fun _ => congrArg H)

/-- Theorem 1.1 is false without its hypothesis on the keys: no bound `q` on Eve's queries is enough, even if `enc` and
`dec` make one query in total and she may lose 1/4. -/
theorem keys_have_to_be_bounded (q : ℕ) : ∃ (X Y : Register) (_ : AddCommGroup Y) (M : KEM X Y),
    (∀ pk, (M.enc pk).queries + (M.dec pk).queries ≤ 1) ∧
    ∀ eve : M.Eavesdropper, (∀ pk, (eve pk).queries ≤ q) → M.success eve < M.completeness - 1 / 4 := by
  obtain ⟨N, pos, large⟩ : ∃ N : ℕ, 0 < N ∧ 8 * (2 * q + 1 : ℝ) ^ 2 ≤ N :=
    ⟨8 * (2 * q + 1) ^ 2, by positivity, by push_cast; rfl⟩
  have : NeZero N := ⟨pos.ne'⟩
  obtain ⟨M, queries, complete, secure⟩ := long_secret_key_is_secure ⟨ZMod N⟩ ⟨Fin 3 → ZMod N⟩
  refine ⟨_, _, _, M, queries, fun eve few =>
    (secure eve q few).trans_lt (lt_of_lt_of_le ?_ (sub_le_sub_right complete _))⟩
  have odd : (1 : ℝ) ≤ (2 * q + 1) ^ 2 := one_le_pow₀ (by linarith [q.cast_nonneg (α := ℝ)])
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have cube : 1 / (N : ℝ) ^ 3 ≤ 1 / N := one_div_le_one_div_of_le N_pos (le_self_pow₀ (by linarith) three_ne_zero)
  have small : (2 * q + 1 : ℝ) ^ 2 * (1 / N) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_iff₀ N_pos]; linarith
  have ratio : (N : ℝ) ^ 2 / N ^ 3 = 1 / N := by field_simp
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ratio]
  nlinarith [one_div_pos.2 N_pos]

end NoQuantumKEM.Sanity
