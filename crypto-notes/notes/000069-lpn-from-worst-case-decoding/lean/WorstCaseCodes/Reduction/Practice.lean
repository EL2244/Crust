import Shared.LinearAlgebra.Estimates
import WorstCaseCodes.Reduction.Check
import WorstCaseCodes.Reduction.Failure
import WorstCaseCodes.Reduction.GoodPairs
import WorstCaseCodes.Reduction.Lightest
import WorstCaseCodes.Reduction.Majority

/-!
# The failures run out (Section 3.5)

Since the code is self-orthogonal, the real error and its flags are distributed just like a practice pair. So in every valid
state, the probability that decoding would fail is hardly more than the probability that one more round of practice stores a
partial detector. There is room for only `n h K` of these. Hence at most times, decoding would succeed.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset Matrix

/-- Suppose that each step of a Markov chain pays for the present loss, up to `ε`, out of a nonnegative potential, unless the
potential already covers all `R` steps. Then the mean loss is small at one of the first `R` times. -/
theorem exists_time_loss_le {S : Type} (next : S → Law S) (potential loss : S → ℝ) {R : ℕ} {ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (nonneg : ∀ σ, 0 ≤ potential σ) (bounded : ∀ σ, loss σ ≤ 1)
    (pays : ∀ σ, potential σ < R → loss σ + (next σ).ex potential ≤ potential σ + ε) (σ : S) :
    ∃ t < R, ((Law.pure σ).steps next t).ex loss ≤ potential σ / R + ε := by
  have total (T : ℕ) (hT : T ≤ R) (σ : S) : ∑ t ∈ range T, ((Law.pure σ).steps next t).ex loss ≤ potential σ + T * ε := by
    induction T generalizing σ with
    | zero => simpa using nonneg σ
    | succ T ih =>
      rcases lt_or_ge (potential σ) R with low | high
      · have later := (next σ).ex_mono (ih (by omega))
        simp only [sum_range_succ', Law.steps_succ', Law.pure_bind, Law.steps_eq_bind (next σ), Law.ex_bind, ← Law.ex_sum,
          Law.steps_zero, Law.ex_pure, Law.ex_add, Law.ex_const, Nat.cast_succ] at later ⊢
        linarith [pays σ low]
      · refine (sum_le_card_nsmul _ _ 1 fun _ _ => Law.ex_le_const _ bounded).trans ?_
        rw [card_range, nsmul_one]
        exact ((Nat.cast_le.2 hT).trans high).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨t, ht, small⟩ := exists_le_of_sum_le (g := fun _ => potential σ / R + ε) ⟨0, mem_range.2 hR⟩
    ((total R le_rfl σ).trans_eq (by
      rw [sum_const, card_range, nsmul_eq_mul, mul_add, mul_div_cancel₀ _ (Nat.cast_pos.2 hR).ne']))
  exact ⟨t, mem_range.1 ht, small⟩

variable {h : ℕ} {P : Params h} {solver : Solver P.k P.m} {C : BinaryCode P.n} {τ d : ℝ} {c e Φ : Str P.n}

/-! ## A round of practice uses up room -/

/-- The number of partial detectors that a position can still store. -/
def Dossier.room (D : Dossier P) : ℕ := h * K h - (D.level.val * K h + D.pending.length)

/-- Storing a partial detector keeps a dossier valid: by Lemma 3.4, if the level rises. -/
theorem Dossier.Valid.store {D : Dossier P} {i : Fin P.n} {R : Recipe P} (valid : D.Valid solver i) (hP : P.InRange)
    (low : D.level.val < h) (new : P.IsPartialDetector (R.detect solver) R.weak i (D.level.val + 1))
    (admissible : Admissible P.b D.spots R.weak) : (D.store R).Valid solver i ∧ (D.store R).room < D.room := by
  have all : ∀ R' ∈ R :: D.pending, P.IsPartialDetector (R'.detect solver) R'.weak i (D.level.val + 1) :=
    List.forall_mem_cons.2 ⟨new, valid.pending⟩
  have fits : D.level.val * K h + K h ≤ h * K h := Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right _ low
  have few := valid.few
  unfold Dossier.store
  split_ifs with more
  · exact ⟨⟨valid.no_voters, valid.detector, more, all, admissible, valid.spread⟩,
      by simp only [room, List.length_cons]; omega⟩
  have next : (D.level + 1).val = D.level.val + 1 := Fin.val_add_one_of_lt low
  refine ⟨⟨fun zero => absurd (next.symm.trans (congrArg Fin.val zero)) (Nat.succ_ne_zero _), fun _ => ?_,
    Nat.succ_pos _, nofun, trivial⟩, by simp only [room, next, Nat.succ_mul, List.length_nil]; omega⟩
  simp only [next]
  exact isDetector_majority hP (Recipe.detect · solver) Recipe.weak low (by rw [List.length_cons]; omega) all
    ⟨admissible, valid.spread⟩

namespace State
variable {σ : State P}

open Classical in
/-- The room that is left. A state that a wrong verdict has spoiled is charged for all the rounds. -/
def potential (σ : State P) (solver : Solver P.k P.m) : ℕ := if σ.Valid solver then ∑ i, (σ i).room else P.rounds

theorem Valid.potential_le (valid : σ.Valid solver) : σ.potential solver ≤ P.n * (h * K h) := by
  rw [potential, ite_eq_left valid]
  simpa using sum_le_card_nsmul univ (fun i => (σ i).room) (h * K h) fun _ _ => Nat.sub_le _ _

theorem potential_le_rounds (hP : P.InRange) (σ : State P) : σ.potential solver ≤ P.rounds := by
  by_cases valid : σ.Valid solver
  exacts [valid.potential_le.trans (Nat.le_mul_of_pos_left _ hP.n_pos), (ite_eq_right valid).le]

/-- Whichever position a steady candidate belongs to, it can be stored there. -/
theorem Valid.potential_store_lt (valid : σ.Valid solver) (hP : P.InRange) {choice : P.Choice}
    (steady : (σ.candidate e Φ choice).Steady solver 3) :
    potential (fun i => if i = (σ.candidate e Φ choice).i then (σ i).store (σ.candidate e Φ choice) else σ i) solver <
      σ.potential solver := by
  have kept := steady.usable.2.1
  have low := steady.usable.level_lt
  have new := steady.isPartialDetector hP fun _ outside => (σ.cleared_of_notMem outside).1
  rw [show (σ.candidate e Φ choice).level = _ from (σ.cleared_of_notMem kept).2] at low new
  obtain ⟨stays, less⟩ := (valid _).store hP low new (σ.admissible_of_notMem kept low)
  generalize σ.candidate e Φ choice = R at stays less ⊢
  have valid' : Valid (fun i => if i = R.i then (σ i).store R else σ i) solver := fun i => by
    dsimp only
    split_ifs with same
    exacts [same ▸ stays, valid i]
  rw [potential, potential, ite_eq_left valid, ite_eq_left valid']
  exact sum_lt_sum (fun i _ => by split_ifs with same; exacts [same ▸ less.le, le_rfl])
    ⟨R.i, mem_univ _, by rwa [ite_eq_left rfl]⟩

open Classical in
/-- If a pair has a steady candidate, then learning from it lowers the potential by 1. -/
theorem Valid.ex_learn_le (valid : σ.Valid solver) (hP : P.InRange) (e Φ : Str P.n) :
    ((σ.learn solver e Φ).ex fun σ' => potential σ' solver) +
      (if ∃ choice, (σ.candidate e Φ choice).Steady solver 1 then 1 else 0) ≤ σ.potential solver + 1 / P.n := by
  let verdicts := Law.pi fun choice => (σ.candidate e Φ choice).check solver
  let Wrong (passed : P.Choice → Bool) := ∃ choice, ¬(σ.candidate e Φ choice).RightVerdict solver (passed choice)
  have rare : verdicts.pr Wrong * (P.rounds + 1) ≤ 1 / P.n := by
    have choices : (0 : ℝ) < Fintype.card P.Choice := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hP.nonempty_choice)
    refine (mul_le_mul_of_nonneg_right (verdicts.pr_exists_le_card_mul_const fun choice =>
      (Law.pr_pi_apply _ choice _).trans_le (Recipe.pr_wrongVerdict_le _ solver hP)) (by positivity)).trans_eq ?_
    rw [Params.slip]
    field_simp
  rw [learn, Law.ex_map, ← le_sub_iff_add_le]
  refine (verdicts.ex_mono (ψ := fun passed => σ.potential solver + (if Wrong passed then P.rounds + 1 else 0 : ℝ) -
    if ∃ choice, (σ.candidate e Φ choice).Steady solver 1 then 1 else 0) fun passed => ?_).trans
    (by rw [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const, Law.ex_ite]; linarith)
  have one : (if ∃ choice, (σ.candidate e Φ choice).Steady solver 1 then 1 else 0 : ℝ) ≤ 1 := by split_ifs <;> norm_num
  by_cases wrong : Wrong passed
  · rw [ite_eq_left wrong]
    exact (Nat.cast_le.2 (potential_le_rounds hP _)).trans (by linarith [(σ.potential solver).cast_nonneg (α := ℝ)])
  rw [ite_eq_right wrong]
  have right := not_exists_not.1 wrong
  cases found : (allOf P.Choice).find? passed with
  | none =>
    rw [ite_eq_right fun ⟨choice, steady⟩ => List.find?_eq_none.1 found choice (mem_allOf _) ((right choice).complete steady)]
    simp
  | some choice =>
    have less := valid.potential_store_lt hP ((right choice).sound (List.find?_some found))
    rw [← Nat.add_one_le_iff, ← Nat.cast_le (α := ℝ), Nat.cast_add_one] at less
    rw [Option.elim_some]
    linarith

/-! ## Decoding fails only where practice would learn -/

theorem inCoset_trial (presents : Presents P.G P.pad C) (x : Str P.n) (trust : P.Trust) (ζ : P.Extra) :
    InCoset C x (P.trial solver x trust ζ) := fun _ hy => by
  obtain ⟨s, -, rfl⟩ := Law.mem_support_map.1 hy
  simpa only [LinearBits.add_add_cancel_left] using presents.mem s

theorem inCoset_decode (presents : Presents P.G P.pad C) (σ : State P) (x : Str P.n) : InCoset C x (σ.decode solver x) :=
  .bind _ fun _ => .lightest fun _ => inCoset_trial presents _ _ _

/-- If a trial succeeds with probability `1 / 2T`, then one of `2 T n` trials almost surely does. -/
theorem pr_trials_fail_le (hP : P.InRange) (presents : Presents P.G P.pad C) (distance : C.DistanceAtLeast d) (hc : c ∈ C)
    (light : 2 * hammingNorm e < d) {trust : P.Trust} {ζ : P.Extra}
    (succeeds : 1 / P.T / 2 ≤ P.trialSuccess solver e trust ζ) :
    (lightest (c + e) fun t : P.Extra × Fin (2 * P.T * P.n) => P.trial solver (c + e) trust t.1).pr (· ≠ e) ≤ 1 / P.n := by
  have T_pos : (0 : ℝ) < P.T := Nat.cast_pos.2 hP.T_pos
  have one : (P.trial solver (c + e) trust ζ).pr (· ≠ e) ≤ Real.exp (-(1 / P.T / 2)) := by
    rw [Law.pr_not]
    linarith [Params.trialSuccess_le solver presents hc e trust ζ, Real.add_one_le_exp (-(1 / P.T / 2))]
  calc _ ≤ (P.trial solver (c + e) trust ζ).pr (· ≠ e) ^ (2 * P.T * P.n) :=
        (pr_lightest_ne_le distance hc light (fun _ => inCoset_trial presents _ _ _) ({ζ} ×ˢ univ)).trans_eq
          (by rw [prod_product]; simp)
    _ ≤ Real.exp (-(1 / P.T / 2)) ^ (2 * P.T * P.n) := pow_le_pow_left₀ (Law.pr_nonneg _ _) one _
    _ = 1 / Real.exp P.n := by rw [← Real.exp_nat_mul, one_div (Real.exp _), ← Real.exp_neg]; push_cast; field_simp
    _ ≤ 1 / P.n := one_div_le_one_div_of_le (Nat.cast_pos.2 hP.n_pos) (by linarith [Real.add_one_le_exp P.n])

/-- **Why the code must be self-orthogonal:** `G (c + e) = G e`, so the detectors can be run on the real error. -/
theorem decode_codeword_add (presents : Presents P.G P.pad C) (orthogonal : SelfOrthogonal C) (hc : c ∈ C) (e : Str P.n) :
    σ.decode solver (c + e) = (σ.flags solver (P.G *ᵥ e)).bind fun Φ =>
      lightest (c + e) fun t : P.Extra × Fin (2 * P.T * P.n) => P.trial solver (c + e) (σ.trust Φ) t.1 := by
  have vanishes : P.G *ᵥ c = 0 := funext fun a => by
    have row := orthogonal _ (presents.mem (Pi.single a 1)) c hc
    rwa [← dotProduct_mulVec, single_dotProduct, one_mul] at row
  rw [decode, mulVec_add, vanishes, zero_add]

end State

/-! ## The decoder, with the right parameters -/

/-- The hypotheses of Theorem 3.1, for one choice of the parameters. -/
structure Params.Suitable (P : Params h) (solver : Solver P.k P.m) (C : BinaryCode P.n) (τ d : ℝ) : Prop where
  inRange : P.InRange
  presents : Presents P.G P.pad C
  orthogonal : SelfOrthogonal C
  distance : C.DistanceAtLeast d
  far : 2 * (2 * P.w) < d
  τ_pos : 0 < τ
  τ_le : τ ≤ 1 / 2
  solves : 1 / P.T ≤ solveProb τ solver

/-- One round of practice pays for the probability that decoding would fail. -/
theorem Params.Suitable.practice_pays (suit : P.Suitable solver C τ d) (hc : c ∈ C) {σ : State P} (valid : σ.Valid solver) :
    (P.noise.ex fun e => (σ.decode solver (c + e)).pr (· ≠ e)) +
      ((σ.practice solver).ex fun σ' => State.potential σ' solver) ≤ σ.potential solver + (P.badProb τ d + 2 / P.n) := by
  classical
  have hP := suit.inRange
  have bad := valid.pr_not_good_le hP suit.τ_pos (d := d) (by linarith [suit.far, hP.w_pos])
  have each (e Φ : Str P.n) :
      (lightest (c + e) fun t : P.Extra × Fin (2 * P.T * P.n) => P.trial solver (c + e) (σ.trust Φ) t.1).pr (· ≠ e) +
        ((σ.learn solver e Φ).ex fun σ' => State.potential σ' solver) ≤
      σ.potential solver + 2 * (1 / P.n) + if ¬σ.Good τ d e Φ then 1 else 0 := by
    have learns := valid.ex_learn_le hP e Φ
    have small : (0 : ℝ) ≤ 1 / P.n := by positivity
    by_cases good : σ.Good τ d e Φ
    · rw [ite_eq_right (not_not.2 good)]
      rcases good.succeeds_or_steady hP suit.presents suit.distance suit.τ_le suit.solves with ⟨ζ, succeeds⟩ | steady
      · have decodes := State.pr_trials_fail_le hP suit.presents suit.distance hc
          (by linarith [good.light, suit.far]) succeeds
        split_ifs at learns <;> linarith
      · rw [ite_eq_left steady] at learns
        exact (add_le_add (Law.pr_le_one _ _) le_rfl).trans (by linarith)
    · rw [ite_eq_left good]
      exact (add_le_add (Law.pr_le_one _ _) le_rfl).trans (by split_ifs at learns <;> linarith)
  have mean := (σ.pairs solver).ex_mono fun pair => each pair.1 pair.2
  rw [Law.ex_add, Law.ex_add, Law.ex_const, ← Law.pr_eq] at mean
  simp only [State.decode_codeword_add suit.presents suit.orthogonal hc]
  exact mean.trans (by rw [mul_one_div]; linarith)

theorem Params.inCoset_decode (presents : Presents P.G P.pad C) (x : Str P.n) : InCoset C x (P.decode solver x) :=
  .lightest fun _ => .bind _ fun σ => State.inCoset_decode presents σ x

/-- **With the right parameters, the decoder finds the error,** whatever the codeword. -/
theorem Params.Suitable.decode_fails_le (suit : P.Suitable solver C τ d) (hc : c ∈ C) :
    (P.noise.ex fun e => (P.decode solver (c + e)).pr (· ≠ e)) ≤ P.badProb τ d + 3 / P.n + 1 / P.w := by
  have hP := suit.inRange
  have valid : P.start.Valid solver := fun _ => ⟨fun _ => rfl, (absurd rfl ·), Nat.succ_pos _, nofun, trivial⟩
  have rounds : 0 < P.rounds := Nat.mul_pos hP.n_pos (Nat.mul_pos hP.n_pos (Nat.mul_pos hP.h_pos (Nat.succ_pos _)))
  have bad := (Law.pr_nonneg _ _).trans (valid.pr_not_good_le hP suit.τ_pos (d := d) (by linarith [suit.far, hP.w_pos]))
  obtain ⟨t, ht, small⟩ := exists_time_loss_le (State.practice · solver) (fun σ => State.potential σ solver)
    (fun σ => P.noise.ex fun e => (State.decode σ solver (c + e)).pr (· ≠ e)) rounds (add_nonneg bad (by positivity))
    (fun _ => Nat.cast_nonneg _) (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
    (fun σ low => suit.practice_pays hc (not_not.1 fun spoiled => (Nat.cast_lt.1 low).ne (ite_eq_right spoiled))) P.start
  have start : (P.start.potential solver / P.rounds : ℝ) ≤ 1 / P.n := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 rounds) (Nat.cast_pos.2 hP.n_pos), one_mul, mul_comm]
    exact_mod_cast Nat.mul_le_mul_left P.n valid.potential_le
  refine (ex_lightest_ne_le suit.distance hc P.noise suit.far
    (attempts := fun x (t : Fin P.rounds) =>
      ((Law.pure P.start).steps (State.practice · solver) t).bind (State.decode · solver x))
    (fun x _ => .bind _ fun σ => State.inCoset_decode suit.presents σ x) ⟨t, ht⟩).trans
    (add_le_add ?_ (pr_heavy_le hP))
  simp only [Law.pr_bind, P.noise.ex_comm]
  linarith [show (3 / P.n : ℝ) = 1 / P.n + 2 / P.n by ring]

end WorstCaseCodes
