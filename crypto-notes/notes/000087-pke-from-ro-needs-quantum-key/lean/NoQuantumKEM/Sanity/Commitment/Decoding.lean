import NoQuantumKEM.Sanity.Commitment
import NoQuantumKEM.Sanity.GoldreichLevin
import Shared.Cryptography.OneWay.ListDecoding

/-!
# The commitment has a reduction that calls a channel

It runs the Goldreich–Levin decoder of the shared library, and puts each of the decoder's questions to the adversary.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Filter Matrix Finset Shared Shared.Quantum
open Cryptography (agreement glDecode affinePoint)
open Function (update)
open scoped Kronecker

variable {κ : ℕ}

/-- The outcome of measuring a qubit. -/
def measured {σ : Op Bool} (h : IsDensity σ) : Law Bool := (isPOVM_proj fun b : Bool => b).law h

theorem pr_measured {σ : Op Bool} (h : IsDensity σ) (E : Bool → Prop) : (measured h).pr E = expectation (proj E) σ := by
  classical
  simp only [measured, Law.pr_eq_sum, IsPOVM.mass_law, expectation_proj, sum_ite_eq', mem_univ, ite_true, sum_filter]

theorem run_compute_kronecker {Q M Out : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype M] [DecidableEq M]
    [Fintype Out] [DecidableEq Out] (f : Bool × M → Out) (O : Op Q) {σ : Op Bool} (h : IsDensity σ) (s : M) :
    (compute f).run O (σ ⊗ₖ basisState s) = averageState (measured h) fun a => basisState (f (a, s)) := by
  rw [run_compute_eq_sum, averageState_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [measured, IsPOVM.mass_law, expectation_proj, sum_ite_eq', ite_eq_left (mem_univ a),
    ← Complex.coe_smul, Complex.conj_eq_iff_re.1 (h.isHermitian.apply a a)]
  simp [basisState, ketbra_apply, ket_apply, ite_smul]

/-- The decoder succeeds in proportion to the advantage of the predictor. -/
theorem le_pr_decode {ν : ℕ} {δ : ℝ} (hδ : 0 < δ) (enough : κ ≤ 2 * δ ^ 2 * 2 ^ ν) (P : BitString κ → ZMod 2)
    (x : BitString κ) : (agreement P x - 1 / 2 - δ) / (2 * 2 ^ ν) ≤
      (unif ((BitString κ × (Fin ν → BitString κ)) × ZMod 2 × (Fin ν → ZMod 2))).pr fun a =>
        glDecode P a.1 a.2 = x := by
  by_cases good : δ ≤ |agreement P x - 1 / 2|
  · refine le_trans ?_ (Cryptography.le_pr_glDecode hδ good (by simpa using enough))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : agreement P x ≤ 1 := Law.pr_le_one _ _
    nlinarith [pow_pos two_pos (M₀ := ℝ) ν]
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith [le_abs_self (agreement P x - 1 / 2)]) (by positivity)).trans
      (Law.pr_nonneg _ _)

/-- The coins of the decoder, and the bit `b` that the reduction puts in all its challenges. -/
abbrev Coins (κ ν : ℕ) : Type := ((BitString κ × (Fin ν → BitString κ)) × ZMod 2 × (Fin ν → ZMod 2)) × Bool

instance {ν : ℕ} : DecidableEq (Coins κ ν) := inferInstance

instance : DecidableEq (BitString κ → ZMod 2) := inferInstance

/-- The reduction remembers `y`, its coins, a table of predictions, and the `r` of its last challenge. -/
abbrev Record (κ ν : ℕ) : Register := ⟨BitString κ × Coins κ ν × (BitString κ → ZMod 2) × BitString κ⟩

instance {ν : ℕ} : DecidableEq (Record κ ν) := inferInstance

/-- The prediction of `⟨r, x⟩` that an answer stands for. -/
def prediction (b answer : Bool) : ZMod 2 := if xor b answer then 1 else 0

/-- The table, with the last answer included. -/
def predictions {ν : ℕ} (s : Bool × Record κ ν) : BitString κ → ZMod 2 :=
  update s.2.2.2.1 s.2.2.2.2 (prediction s.2.2.1.2 s.1)

/-- The Goldreich–Levin decoder works with any channel that predicts `⟨r, x⟩ + b` from the challenge
`asked (F x) b r`. -/
theorem exists_decoding_inverter (Challenge : ℕ → Register) (κ ν : ℕ)
    (asked : BitString κ → Bool → BitString κ → Challenge κ) :
    ∃ R : Reduction Challenge κ, R.cost ≤ 1 + κ * 2 ^ ν + κ ∧
      ∀ F A, (∀ κ, IsChannel (A κ)) → ∀ δ : ℝ, 0 < δ → κ ≤ 2 * δ ^ 2 * 2 ^ ν →
        (((unif (BitString κ)).ex fun x => (unif Bool).ex fun b => (unif (BitString κ)).ex fun r =>
          expectation (proj (· = xor b (innerBit r x))) (A κ (basisState (asked (F κ x) b r)))) - 1 / 2 - δ) /
            (2 * 2 ^ ν) ≤ R.inversionProb F A := by
  let Call := ParameterUpTo κ Challenge × Record κ ν
  let point (a : Coins κ ν) (j : Fin κ × (Fin ν → ZMod 2)) : BitString κ := affinePoint j.2 a.1.1 + Pi.single j.1 1
  let ask (a : Coins κ ν) (r : BitString κ) (s : Bool × Record κ ν) : Call :=
    (⟨Fin.last κ, asked s.2.1 a.2 r⟩, s.2.1, a, predictions s, r)
  let round (j) : QueryChannel (QueryUpTo 0) (Bool × Record κ ν) Call :=
    compute fun s => ask s.2.2.1 (point s.2.2.1 j) s
  let finish : QueryChannel (QueryUpTo 0) (Bool × Record κ ν) (BitString κ) :=
    compute fun s => glDecode (predictions s) s.2.2.1.1.1 s.2.2.1.1.2
  -- The first round tosses the coins.
  obtain ⟨toss, free, tosses⟩ := HasQueryChannel.const (O := (oracleOf · (L := 0))) <|
    isChannel_sum (unif (Coins κ ν)).mass_nonneg (unif (Coins κ ν)).sum_mass fun a =>
      (compute (Q := Unit) (ask a 0)).isChannel_run isUnitary_one
  refine ⟨⟨0, κ, Record κ ν, fun y => (y, Classical.arbitrary _), toss :: (univ.toList.map round), finish⟩,
    by simp [Reduction.cost, round, finish, Function.comp_def, Nat.le_zero.1 free], fun F A channel δ hδ enough => ?_⟩
  have unitary := isUnitary_oracleOf (L := 0) F
  have calls := (isChannel_callAdversary (N := κ + 1) (channel ·)).hasKraus
  have reply (c) : IsDensity (A κ (basisState c)) := (channel κ).isDensity (isState_ket c).isDensity
  have called (a r s) : onLeft (callAdversary A) (basisState (ask a r s)) =
      A κ (basisState (asked s.2.1 a.2 r)) ⊗ₖ basisState (s.2.1, a, predictions s, r) := by
    rw [← basisState_kronecker, calls.onLeft_kronecker, callAdversary_basisState channel]
    rfl
  let rest (l : List _) (E : BitString κ → Prop) (ρ) := finish.prob (oracleOf F)
    ((l.map round).foldl (fun ρ R => onLeft (callAdversary A) (R.run (oracleOf F) ρ)) ρ) E
  have linear (l E) {α : Type} (μ : Law α) (ρ) : rest l E (averageState μ ρ) = μ.ex fun a => rest l E (ρ a) := by
    induction l generalizing ρ with
    | nil => simp only [rest, List.map_nil, List.foldl_nil, QueryChannel.prob,
        (finish.isChannel_run unitary).hasKraus.map_averageState, expectation_averageState]
    | cons j l ih =>
      simp only [rest, List.map_cons, List.foldl_cons, ((round j).isChannel_run unitary).hasKraus.map_averageState,
        calls.onLeft.map_averageState]
      exact ih _
  -- The answers are independent, so they might as well be drawn at the start.
  let predictor (y : BitString κ) (b : Bool) :=
    Law.pi fun r : BitString κ => (measured (reply (asked y b r))).map (prediction b)
  have decodes (l) (E : BitString κ → Prop) [DecidablePred E] (y a table last) {σ} (h : IsDensity σ) :
      rest l E (σ ⊗ₖ basisState (y, a, table, last)) = (measured h).ex fun answer => (predictor y a.2).ex fun P =>
        if E (glDecode (fun r => if r ∈ l.map (point a) then P r else predictions (answer, y, a, table, last) r)
          a.1.1 a.1.2) then 1 else 0 := by
    induction l generalizing table last σ with
    | nil =>
      simp only [rest, finish, List.map_nil, List.foldl_nil, QueryChannel.prob, run_compute_kronecker _ _ h,
        expectation_averageState, expectation_basisState, List.not_mem_nil, ite_false, Law.ex_const]
    | cons j l ih =>
      have step : rest (j :: l) E (σ ⊗ₖ basisState (y, a, table, last)) =
          rest l E (averageState (measured h) fun answer => onLeft (callAdversary A)
            (basisState (ask a (point a j) (answer, y, a, table, last)))) := by
        simp only [rest, round, List.map_cons, List.foldl_cons, run_compute_kronecker _ _ h,
          calls.onLeft.map_averageState]
      rw [step, linear]
      refine Law.ex_congr _ fun answer => ?_
      rw [called, ih _ _ (reply _), Law.ex_comm]
      by_cases again : point a j ∈ l.map (point a)
      · refine Law.ex_congr _ fun P => (Law.ex_congr _ fun answer' => ?_).trans (Law.ex_const _ _)
        congr 3 with r
        by_cases same : r = point a j <;> simp_all [predictions]
      · refine Eq.symm ((Law.ex_pi_update _ (point a j) _).trans (Law.ex_congr _ fun P =>
          (Law.ex_map ..).trans (Law.ex_congr _ fun answer' => ?_)))
        congr 3 with r
        by_cases same : r = point a j <;> simp_all [predictions]
  have success (x) : rest univ.toList (F κ · = F κ x) (onLeft (callAdversary A)
      (toss.run (oracleOf F) (basisState (false, F κ x, Classical.arbitrary _)))) =
      (unif (Coins κ ν)).ex fun a => (predictor (F κ x) a.2).pr fun P => F κ (glDecode P a.1.1 a.1.2) = F κ x := by
    simp only [tosses, run_compute, ← averageState_eq_sum, calls.onLeft.map_averageState, linear, called]
    refine Law.ex_congr _ fun a => (decodes _ _ _ _ _ _ (reply _)).trans
      ((Law.ex_congr _ fun _ => ?_).trans (Law.ex_const _ _))
    rw [Law.pr_eq]
    refine Law.ex_congr _ fun P => ?_
    have listed (i c) : affinePoint c a.1.1 + Pi.single i 1 ∈ univ.toList.map (point a) :=
      List.mem_map.2 ⟨(i, c), by simp, rfl⟩
    congr 3 with i
    simp only [glDecode, listed, ite_true]
  have guess (x b) : ((unif (BitString κ)).ex fun r => expectation (proj (· = xor b (innerBit r x)))
      (A κ (basisState (asked (F κ x) b r)))) = (predictor (F κ x) b).ex (agreement · x) := by
    refine Eq.symm ((Law.ex_comm _ _ _).trans (Law.ex_congr _ fun r => ?_))
    have same : ∀ (s : ZMod 2) (b answer), prediction b answer = s ↔ answer = xor b (s = 1) := by decide
    refine (Law.pr_pi_apply (A := fun _ => ZMod 2) _ r (· = r ⬝ᵥ x)).trans ?_
    simp only [Law.pr_map, same, pr_measured, innerBit]
  calc _ = (unif (BitString κ)).ex fun x => (unif Bool).ex fun b => (predictor (F κ x) b).ex fun P =>
          (agreement P x - 1 / 2 - δ) / (2 * 2 ^ ν) := by
        simp only [guess, Law.ex_div_const, Law.ex_sub, Law.ex_const]
    _ ≤ _ := Law.ex_mono _ fun x => le_of_le_of_eq ?_ (success x).symm
  rw [ex_unif_pair, Law.ex_comm (unif (_ × _))]
  refine Law.ex_mono _ fun b => le_of_le_of_eq (Law.ex_mono _ fun P => (le_pr_decode hδ enough P x).trans
    (Law.pr_mono _ fun _ => congrArg (F κ))) (Law.ex_comm _ _ _)

/-- **The commitment has a reduction**, for all functions and all channels. -/
theorem commitment_hasReduction (allowed : LengthPreserving → Prop) : HasReduction allowed commitment := fun c => by
  choose R cost inverts using fun κ => exists_decoding_inverter (fun κ => (commitment κ).Challenge) κ
    (Nat.log 2 (2 * κ ^ (2 * c + 1)) + 1) fun y b r => ((), r, y, b)
  have points (κ : ℕ) : 2 ^ (Nat.log 2 (2 * κ ^ (2 * c + 1)) + 1) ≤ 4 * κ ^ (2 * c + 1) + 2 := by
    rcases eq_or_ne (2 * κ ^ (2 * c + 1)) 0 with zero | pos
    · simp [zero]
    · linarith [Nat.pow_log_le_self 2 pos, pow_succ 2 (Nat.log 2 (2 * κ ^ (2 * c + 1)))]
  refine ⟨R, .mono (g := fun κ => 1 + κ * (4 * κ ^ (2 * c + 1) + 2) + κ) (by fun_prop) fun κ =>
      (cost κ).trans (by gcongr; exact points κ),
    fun F A _ channel breaks => not_negligible_of_frequently (c := 3 * c + 2)
      ((breaks.and_eventually (eventually_gt_atTop 24)).mono fun κ ⟨wins, large⟩ =>
        lt_of_lt_of_le ?_ (inverts κ F A channel (1 / (2 * κ ^ c)) (by positivity) ?_))⟩
  all_goals
    have large : (24 : ℝ) < κ := by exact_mod_cast large
    have pos : (0 : ℝ) < κ := by linarith
    have lower : (2 * κ ^ (2 * c + 1) : ℝ) ≤ 2 ^ (Nat.log 2 (2 * κ ^ (2 * c + 1)) + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le
    have upper : (2 : ℝ) ^ (Nat.log 2 (2 * κ ^ (2 * c + 1)) + 1) ≤ 6 * κ ^ (2 * c + 1) := by
      have : (1 : ℝ) ≤ κ ^ (2 * c + 1) := one_le_pow₀ (by linarith)
      have : (2 : ℝ) ^ (Nat.log 2 (2 * κ ^ (2 * c + 1)) + 1) ≤ 4 * κ ^ (2 * c + 1) + 2 := by exact_mod_cast points κ
      linarith
    generalize (2 : ℝ) ^ (Nat.log 2 (2 * κ ^ (2 * c + 1)) + 1) = N at lower upper ⊢
  · calc 1 / (κ : ℝ) ^ (3 * c + 2) = 1 / (2 * κ ^ c) / (κ / 2 * κ ^ (2 * c + 1)) := by field_simp; ring
      _ < 1 / (2 * κ ^ c) / (2 * N) := by
          refine div_lt_div_of_pos_left (by positivity) ?_ ?_ <;> nlinarith [pow_pos pos (2 * c + 1)]
      _ ≤ _ := by
          have : 1 / (κ : ℝ) ^ c = 2 * (1 / (2 * κ ^ c)) := by field_simp
          rw [← commitment_guessProb F (channel κ)]
          gcongr
          · linarith [pow_pos pos (2 * c + 1)]
          · linarith
  · calc (κ : ℝ) = 2 * (1 / (2 * κ ^ c)) ^ 2 * (2 * κ ^ (2 * c + 1)) := by field_simp; ring
      _ ≤ _ := by gcongr

end NoQuantumKEM.Sanity
