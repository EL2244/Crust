import PerfectCorrectness.KeyAgreement.ExtraTurn
import PerfectCorrectness.KeyAgreement.Faulty
import PerfectCorrectness.KeyAgreement.LastMessage
import PerfectCorrectness.KeyAgreement.LongKeys
import PerfectCorrectness.Statements

/-!
# Key agreement with one more message (Proposition 8.7)

By repetition the parties agree, almost always, on a bit and on the coins of a commitment to it. The last speaker sends that
commitment, and the listener announces whether its own copy of the secret opens it. If so, binding makes their bits equal.
If not, both fall back on 0.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared Finset

namespace KeyAgreement

/-! ## Repetition makes errors negligible -/

theorem error_vote_parallel {A B M ι : Type} [Fintype ι] {P : Protocol A B M F2} (pos : 0 < P.messages)
    (error : P.error ≤ 1 / 4) : (vote (parallel P ι)).error ≤ Real.exp (-(2 * Fintype.card ι * (1 / 4) ^ 2)) := by
  have agree : 1 / 2 + 1 / 4 ≤ (runs P).pr fun r => r.2.1 = r.2.2 := by
    rw [error_eq_runs, Law.pr_not] at error
    linarith
  refine (error_vote (parallel P ι) pos).trans (le_trans ?_
    (Law.hoeffding_majority (fun _ : ι => runs P) (fun _ r => r.2.1 = r.2.2) (fun _ => agree) (by norm_num)))
  rw [runs_parallel, Law.pr_map]
  refine Law.pr_mono _ fun r many => ?_
  have total := card_filter_add_card_filter_not (s := univ) fun i => (r i).2.1 = (r i).2.2
  simp only [card_univ, ne_eq] at many total
  omega

/-- A faulty protocol gives one with long keys and negligible error, in the same number of messages. -/
theorem IsFaulty.repeated {a b m k : ℕ → ℕ} {P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2}
    (h : IsFaulty Polynomially P) (hk : PTime enc k) : ∃ N : ℕ → ℕ, PTime enc N ∧
      let Q n := parallel (vote (parallel (P n) (Fin (N n)))) (Fin (k n))
      Protocol.IsEfficient Q ∧ Polynomially fun n S ε => (Q n).error ≤ ε ∧ KeyHidden (Q n) S ε := by
  obtain ⟨N, hN, small⟩ := Voting.exists_trials Polynomially (.const 4) (.of_forall fun _ => by decide)
  refine ⟨N, hN, isEfficient_parallel (isEfficient_vote (isEfficient_parallel h.efficient hN) hN) hk,
    Polynomially.and ?_ (keyHidden_parallel (keyHidden_vote (keyHidden_parallel h.hidden hN) h.messages_pos) hk)⟩
  refine Level.error_mul small (polyBounded_of_pbound hk.pbound) ?_
  filter_upwards [h.messages_pos, h.error] with n pos error
  simpa using (error_parallel (ι := Fin (k n))).trans
    (mul_le_mul_of_nonneg_left (error_vote_parallel (ι := Fin (N n)) pos error) (Nat.cast_nonneg _))

/-! ## Confirming the key -/

section
variable {A B M K Y : Type} [Zero M] [Zero Y] [DecidableEq Y] (P : Protocol A B M K) (bit : K → F2) (com : K → Y)

/-- A key `k` of `P` holds a bit and the coins of a commitment `com k` to it. The last speaker sends its commitment, and
the listener notes whether it has the same one. -/
abbrev committed : Protocol (A × Unit) (B × Unit) (M × Y) (F2 × F2) :=
  postscript P (.pure ()) (say := fun _ k => com k) (speaker := fun _ k => (bit k, 1))
    (listener := fun y k => (bit k, if com k = y then 1 else 0))

/-- In one more message the listener announces what it found. Each party multiplies its bit by this answer. -/
abbrev confirmed : Protocol ((A × Unit) × Unit) ((B × Unit) × Unit) ((M × Y) × F2) F2 :=
  postscript (extraTurn (committed P bit com)) (.pure ()) (say := fun _ k => k.2) (speaker := fun _ k => k.1 * k.2)
    (listener := fun answer k => k.1 * answer)

/-- The new transcript: the old messages `v`, the commitment `y` and the answer. -/
def withConfirmation {μ : ℕ} (v : Fin μ → M) (y : Y) (answer : F2) : Fin (μ + 1) → (M × Y) × F2 :=
  attach (Fin.snoc (attach v y) 0) answer

variable {P bit com}

theorem runs_confirmed (pos : 0 < P.messages) : runs (confirmed P bit com) = (runs P).map fun r =>
    let answer : F2 := if com r.2.2 = com r.2.1 then 1 else 0
    (withConfirmation r.1 (com r.2.1) answer, bit r.2.2 * answer, bit r.2.1 * answer) := by
  rw [runs_postscript _ _ _ _ _ (Nat.succ_pos _), runs_extraTurn, runs_postscript _ _ _ _ _ pos]
  rfl

/-- **Correctness,** by binding. -/
theorem error_confirmed (pos : 0 < P.messages) (binding : ∀ k k', com k = com k' → bit k = bit k') :
    (confirmed P bit com).error = 0 := by
  rw [error_eq_runs, runs_confirmed pos, Law.pr_map]
  refine Law.pr_eq_zero _ fun r => ?_
  by_cases same : com r.2.2 = com r.2.1
  · simp [binding _ _ same]
  · simp [same]

/-- **Security.** We may suppose that the old keys agree, and then that they are uniform. What is left is a fresh
commitment. -/
theorem KeyHidden.confirmed [Bits M] [Bits Y] [Bits K] [Finite K] [Nonempty K] {S t : ℕ} {ε : ℝ} {ν : Law Y}
    (hidden : KeyHidden P (S + t) ε) (pos : 0 < P.messages) (error : P.error ≤ ε)
    (circuit : HasCirc (fun k => (com k, bit k)) t) (hides : (law fun k => (com k, bit k)) ≈[S, ε] ν.prod (unif F2)) :
    KeyHidden (confirmed P bit com) S (6 * ε) := by
  let views := (lastSession P).map Prod.fst
  let layout (r : (Fin P.messages → M) × Y × F2) := (withConfirmation r.1 r.2.1 1, r.2.2)
  have wiring : IsProj layout := by
    simp only [layout, withConfirmation]
    unfold attach
    fun_prop
  have agreeing : Close ε (lastSession (KeyAgreement.confirmed P bit com))
      ((runs P).map fun r => layout (r.1, com r.2.1, bit r.2.1)) := by
    rw [lastSession_eq_runs, runs_confirmed pos, Law.map_map]
    exact (close_map_map _ _ _).mono (((error_eq_runs P).ge.trans error).trans'
      (Law.pr_mono _ fun r differ agree => differ (by simp [layout, agree])))
  have fresh : ((lastSession P).map fun r => (r.1, com r.2, bit r.2)) ≈[S, ε] views.prod (law fun k => (com k, bit k)) :=
    Indist.map hidden ((IsProj.id.fst.hasCirc (s := 0)).prodMk (circuit.comp_proj IsProj.id.snd)) (by omega)
  exact (Indist.pseudorandomGiven (μ := (views.prod ν).map fun r => withConfirmation r.1 r.2 1)
    (agreeing.indist.trans ((fresh.trans (hides.prod_right views)).map_proj wiring))).mono le_rfl (by linarith)

end

theorem isEfficient_confirmed {A B M K : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)]
    [∀ n, Coded (K n)] [∀ n, Zero (M n)] {P : ∀ n, Protocol (A n) (B n) (M n) (K n)} {c : ℕ → ℕ} {bit : ∀ n, K n → F2}
    {com : ∀ n, K n → Str (c n)} (h : Protocol.IsEfficient P) (zero : PTime enc fun n => (0 : M n)) (hbit : Efficient bit)
    (hcom : Efficient com) (hc : PTime enc c) : Protocol.IsEfficient fun n => confirmed (P n) (bit n) (com n) := by
  have zero' : PTime enc fun n => (0 : Str (c n)) := by ptime
  have first : Protocol.IsEfficient fun n => committed (P n) (bit n) (com n) := by
    refine isEfficient_postscript h ?_ ?_ ?_ ?_ zero' (by ptime) <;> efficient [hbit.call, hcom.call]
  refine isEfficient_postscript (isEfficient_extraTurn first (zero.pair zero')) ?_ ?_ ?_ ?_ (.const 0) (.const F2) <;>
    efficient

/-- A commitment whose bit and coins are read from one uniform string: it binds the bit, and looks independent of it. -/
theorem exists_commitment_to_first_bit (h : CommitmentExists) :
    ∃ (r m : ℕ → ℕ) (com : ∀ n, Str (r n + 1) → Str (m n)) (ν : ∀ n, Law (Str (m n))),
      PTime enc r ∧ Efficient com ∧ (∀ n k k', com n k = com n k' → k 0 = k' 0) ∧
      Indistinguishable (fun n => law fun k => (com n k, k 0)) fun n => (ν n).prod (unif F2) := by
  obtain ⟨r, m, commit, hr, efficient, binding, hides⟩ := h
  have hr := hr.ptime
  refine ⟨r, m, fun n k => commit n (k 0) fun i => k i.succ, fun n => law (commit n 1), hr, by efficient [efficient.call₂],
    fun n k k' same => ?_, hides.imp (.of_forall fun n S ε hides => ?_)⟩
  · rcases F2.eq_zero_or_one (k 0) with x | x <;> rcases F2.eq_zero_or_one (k' 0) with x' | x' <;>
      simp only [x, x'] at same ⊢
    exacts [(binding n _ _ same).elim, (binding n _ _ same.symm).elim]
  · rw [law_finCons, ← Law.prod_map_swap]
    refine Indist.bind (unif F2) (g := fun x => (law (commit n 1)).map fun y => (y, x)) fun x => ?_
    have alike : law (commit n x) ≈[S, ε] law (commit n 1) := by
      rcases F2.eq_zero_or_one x with rfl | rfl
      exacts [hides, (Indist.refl _).mono le_rfl hides.nonneg]
    exact alike.map_proj (f := fun y => (y, x)) (by fun_prop)

end KeyAgreement

open KeyAgreement in
/-- **Proposition 8.7.** -/
theorem one_more_message_suffices : OneMoreMessageSuffices := by
  intro μ commitment agreement
  obtain ⟨r, c, com, ν, hr, hcom, binding, hides⟩ := exists_commitment_to_first_bit commitment
  obtain ⟨_, _, m, P, faulty, few⟩ := exists_isFaulty agreement
  obtain ⟨N, hN, efficient, secure⟩ := faulty.repeated (k := fun n => r n + 1) (by ptime)
  have hm := faulty.efficient.ptime_messageLength
  have hc : PTime enc c := hcom.length (x := fun _ => 0) (by ptime)
  obtain ⟨t, ht, circuit⟩ : PolySize fun n k => (com n k, k 0) := Efficient.polySize (by efficient [hcom.call])
  exact perfect_of_one_bit (hM := by ptime)
    (P := fun n => confirmed (parallel (vote (parallel (P n) (Fin (N n)))) (Fin (r n + 1))) (fun k => k 0) (com n))
    (efficient := isEfficient_confirmed efficient (by ptime) (by efficient) hcom hc)
    (few := few.mono fun _ => Nat.succ_le_succ)
    (correct := faulty.messages_pos.mono fun n pos => (error_confirmed (by exact pos) (binding n)).le)
    (hidden := (secure.and hides).of_reduces <| .linear (by monotonic) (by monotonic) (.const 1) ht (.const 6) <|
      faulty.messages_pos.mono fun n pos S ε _ ⟨⟨error, hidden⟩, hides⟩ =>
        KeyHidden.confirmed (hidden.mono (by omega) le_rfl) pos error (circuit n) (hides.mono (by omega) le_rfl))

end PerfectCorrectness
