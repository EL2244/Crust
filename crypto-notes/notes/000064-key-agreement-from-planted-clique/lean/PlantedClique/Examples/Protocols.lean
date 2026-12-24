import PlantedClique.Definitions.Time
import PlantedClique.Parameters.Large
import Shared.Complexity.Circuit.Boolean
import Shared.Complexity.Computability.PartrecTypes
import Shared.Complexity.PolyTime.Calculus.List
import Shared.Cryptography.Efficient
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.PublicKey.Guessing
import Shared.Cryptography.PublicKey.Transcripts
import Shared.LinearAlgebra.Limits
import Shared.Probability.Basic

/-!
# Tests of the parameters and of the conclusion

There is a bound χ as the theorems ask for, and every pattern has admissible parameters. Correctness and security cannot
both be had without a conversation, if the key is sent in the clear, or against circuits of every size, and together
they imply one-way functions. Security implies the paper's form of it, and key agreement in a given polynomial time
implies key agreement as the shared library defines it.
-/

namespace PlantedClique.Examples

open Complexity Cryptography Filter Shared

/-- The logarithm is computable, non-decreasing and unbounded. -/
theorem log_is_message_bound : Computable (Nat.log 2) ∧ Monotone (Nat.log 2) ∧ Tendsto (Nat.log 2) atTop atTop :=
  have machine : TuringComputable fun n => Nat.log 2 n := by computable
  ⟨machine.computable, Nat.log_monotone, Nat.tendsto_log_atTop one_lt_two⟩

/-- Every number of nodes has admissible parameters with arbitrarily large `n`. -/
theorem admissible_parameters_exist {v : ℕ} (nodes : 1 ≤ v) : ∃ᶠ L in Params.large, L.v = v := by
  refine frequently_comap.2 (frequently_atTop.2 fun a => ?_)
  let L : Params := ⟨v, (100 * (v + 1) ^ 2) ^ 4 + a, nodes, (Nat.le_add_right _ a).trans Nat.lt_two_pow_self.le⟩
  have : L.b ≤ L.ℓ := Params.ℓ.eq_1 L ▸ Nat.lt_two_pow_self.le
  exact ⟨L.n, (Nat.le_add_left a _).trans (this.trans L.ℓ_le_n), L, rfl, rfl⟩

/-- Without messages, a key that looks uniform differs from the other party's about half of the time. -/
theorem error_of_silent {A B M : Type} [Bits M] {P : Protocol A B M F2} {S : ℕ} {ε : ℝ} (silent : P.messages = 0)
    (secure : P.Secure S ε) : 1 / 2 - ε ≤ P.error := by
  have empty (a b) : P.transcript a b = [] := by rw [Protocol.transcript, silent, Protocol.history]
  -- Eve may just output the bit that she is shown, so Alice's key is nearly balanced.
  have balanced : |(P.secretA.pr fun a => P.keyA a [] = 1) - 1 / 2| ≤ ε := by
    have test := secure Prod.snd IsProj.id.snd.hasCirc
    have alone (k : F2) : (P.secretB.pr fun _ => k = 1) = if k = 1 then 1 else 0 := by split_ifs <;> simp [*]
    simp only [Protocol.session, empty, Law.pr_bind, Law.pr_map, Law.pr_prod, Law.ex_const, alone] at test
    rw [Law.pr_eq]
    simpa [pr_unif_eq] using test
  -- So it often differs from any fixed bit, and hence from Bob's key, which is independent of it.
  have differs (k : F2) : 1 / 2 - ε ≤ P.secretA.pr fun a => P.keyA a [] ≠ k := by
    obtain ⟨low, high⟩ := abs_le.1 balanced
    obtain rfl | rfl : k = 0 ∨ k = 1 := by revert k; decide
    · rw [Law.pr_congr _ fun a => (by decide : ∀ k : F2, k ≠ 0 ↔ k = 1) (P.keyA a [])]
      linarith
    · rw [Law.pr_not]
      linarith
  calc 1 / 2 - ε ≤ P.secretB.ex fun b => P.secretA.pr fun a => P.keyA a [] ≠ P.keyB b [] :=
        Law.const_le_ex _ fun _ => differs _
    _ = P.error := by simp only [Protocol.error, empty, Law.pr_eq]; exact Law.ex_comm ..

/-- No protocol without messages meets the conclusion of the main theorem. -/
theorem no_silent_agreement : ¬KeyAgreementIn (fun _ => 0) Polynomially := by
  rintro ⟨_, _, _, P, -, silent, good⟩
  obtain ⟨n, ⟨correct, secure⟩, large⟩ := (Eventually.and (good 1) (eventually_ge_atTop 5)).exists
  have small : (1 / (n ^ 1 : ℕ) : ℝ) ≤ 1 / 5 := by grw [← large]; norm_num
  linarith [error_of_silent (Nat.le_zero.1 (silent n)) secure]

/-! ## The conclusion needs hardness -/

/-- A large enough circuit guesses Alice's key as well as Bob does, whatever the protocol. -/
theorem unbounded_eve_wins {A B : Type} {m : ℕ} {P : Protocol A B (Str m) F2} {ε : ℝ} (secure : ∀ S, P.Secure S ε) :
    1 / 2 ≤ P.error + ε := by
  classical
  obtain ⟨guess, often⟩ := P.exists_guess_key
  linarith [PseudorandomGiven.hard_to_guess (secure _) guess (.table _)]

/-- The conclusion of the main theorem implies that one-way functions exist. The proof is in the shared library. -/
theorem one_way_functions_follow {χ : ℕ → ℕ} (h : KeyAgreementIn χ Polynomially) : OneWayFunctionExists Polynomially :=
  KeyAgreementExists.oneWayFunctionExists ⟨χ, h⟩

/-! ## Guessing Bob's key -/

/-- The paper's form of security: no circuit guesses Bob's key from the messages. -/
theorem bobs_key_is_hard_to_guess {A B M : Type} [Bits M] {P : Protocol A B M F2} {S : ℕ} {ε : ℝ}
    (secure : P.Secure (S + 1) ε) {guess : (Fin P.messages → M) → F2} (small : HasCirc guess S) :
    (P.outcome.pr fun r => guess r.1 = r.2.2) ≤ 1 / 2 + (P.error + ε) :=
  have alice : PseudorandomGiven (P.outcome.map fun r => (r.1, r.2.1)) (S + 1) ε := secure
  have bob : PseudorandomGiven (P.outcome.map fun r => (r.1, r.2.2)) (S + 1) (P.error + ε) :=
    alice.of_agree (k' := fun r => r.2.2) .id (P.outcome.pr_mono fun _ => Ne.symm)
  bob.hard_to_guess guess small

/-- So a protocol in which Bob's key is one of the bits that are sent is wrong or broken half of the time. -/
theorem key_in_the_clear {A B M : Type} [Bits M] {P : Protocol A B M F2} {ε : ℝ} (secure : P.Secure 1 ε)
    (i : Fin P.messages) (j : Idx M) (clear : ∀ a b, bit j (P.view a b i) = P.keyB b (P.transcript a b)) :
    1 / 2 ≤ P.error + ε := by
  have read : HasCirc (fun v : Fin P.messages → M => bit j (v i)) 0 :=
    ⟨0, le_rfl, _, .start, fun _ => .inl ⟨⟨i, j⟩, rfl⟩⟩
  have guessed := bobs_key_is_hard_to_guess secure read
  simp only [Protocol.outcome, Law.pr_bind, Law.pr_map, clear] at guessed
  simp [Law.pr_eq] at guessed
  linarith

/-! ## Explicit time -/

/-- The parties ignore all messages beyond the number that they send. -/
private def trim {A B M K : Type} (P : Protocol A B M K) : Protocol A B M K :=
  { P with
    sayA a heard := P.sayA a (heard.take P.messages)
    sayB b heard := P.sayB b (heard.take P.messages)
    keyA a heard := P.keyA a (heard.take P.messages)
    keyB b heard := P.keyB b (heard.take P.messages) }

private theorem outcome_trim {A B M K : Type} (P : Protocol A B M K) : (trim P).outcome = P.outcome := by
  have next (a b) {t : List M} (short : t.length ≤ P.messages) : (trim P).next a b t = P.next a b t := by
    simp only [Protocol.next, trim, List.take_of_length_le short]
  have history (a b) {i : ℕ} (early : i ≤ P.messages) : (trim P).history a b i = P.history a b i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Protocol.history, ih (by omega), next a b (by simpa using Nat.le_of_succ_le early)]; rfl
  have view (a b) : (trim P).view a b = P.view a b := funext fun i =>
    (congrArg _ (history a b i.2.le)).trans (next a b ((P.history_length a b i).trans_le i.2.le))
  have transcript (a b) : (trim P).transcript a b = P.transcript a b := history a b le_rfl
  have whole (a b) : (P.transcript a b).take P.messages = P.transcript a b :=
    List.take_of_length_le (P.history_length a b _).le
  simp only [Protocol.outcome, view, transcript]
  simp only [trim, whole]

/-- **A polynomial bound on the time gives key agreement in the sense of the shared library.** So Theorem 14.1 and
Corollary 14.2 contain the conclusion of Theorem 1.2. -/
theorem keyAgreementIn_of_time {T R : ℕ → ℕ} {L : Level} (polynomial : PolyBounded T)
    (h : KeyAgreementInTime T R L) : KeyAgreementIn R L := by
  obtain ⟨c, m, t, P, take, time, few, good⟩ := h
  have bound : PBound enc t := by
    obtain ⟨K, time⟩ := time.bound
    refine pbound_of_polyBounded (((PolyBounded.const ⌈K⌉₊).mul polynomial).of_eventually_le ?_)
    filter_upwards [time] with n time
    rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast] at time
    have turns : (t n : ℝ) ≤ ((P n).messages + 1) * t n := le_mul_of_one_le_left (by positivity) (by simp)
    exact_mod_cast turns.trans (time.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by positivity)))
  obtain ⟨M, sizes⟩ := take.sizes
  have both : PTime enc fun n => (c n, (P n).messages) :=
    .of_encode (TuringMachine.ptime_of_outputs PTime.self.encode bound sizes)
  have turn {Y : ℕ → Type} [∀ n, Coded (Y n)] {f : ∀ n, Str (c n) → List (Str (m n)) → Y n}
      (h : TurnIn t (fun n => (P n).messages) f) :
      Efficient fun n => Function.uncurry fun coins heard => f n coins (List.take (P n).messages heard) := by
    obtain ⟨M, runs⟩ := h
    have count := both.snd
    have input : PTime (ext enc fun n => Str (c n) × List (Str (m n))) fun p =>
        (p.1, p.2.1, p.2.2.take (P p.1).messages) := by ptime
    exact efficient_iff.2 (.of_encode (TuringMachine.ptime_of_outputs input.encode
      (bound.pull Sigma.fst PTree.self.fst) fun p => runs p.1 p.2.1 (p.2.2.take _) (List.length_take_le _ _)))
  have coins := both.fst
  have length : PTime enc m := (turn take.sayA).length (x := fun n => (fun _ => 0, [])) (by ptime)
  obtain ⟨b, hb, short⟩ : Bounded enc fun n => Str (m n) := by ptime
  obtain ⟨d, degree⟩ := (pbound_iff_polyBd.1 hb).le_canon
  refine ⟨c, c, m, fun n => trim (P n), {
    secretA := ⟨_, fun _ ρ => ρ, coins.polyTime, efficient_iff.2 .var, fun n => (take.fair n).1⟩
    secretB := ⟨_, fun _ ρ => ρ, coins.polyTime, efficient_iff.2 .var, fun n => (take.fair n).2⟩
    messages := both.snd.polyTime
    short := ⟨d, fun n m => (codeLength_eq m).trans_le ((short n m).trans (degree n))⟩
    sayA := turn take.sayA
    sayB := turn take.sayB
    keyA := turn take.keyA
    keyB := turn take.keyB }, few, ?_⟩
  simp only [Protocol.Secure, Protocol.error_eq_outcome, Protocol.session_eq_outcome, outcome_trim]
  exact good

/-- So no protocol without messages meets the conclusion of Theorem 14.1 either. -/
theorem no_silent_agreement_in_time : ¬KeyAgreementInTime (· ^ 10) (fun _ => 0) Polynomially :=
  fun h => no_silent_agreement (keyAgreementIn_of_time (by fun_prop) h)

end PlantedClique.Examples
