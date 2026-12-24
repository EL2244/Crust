import EvaluationWithoutOT.Attacks.Executions
import EvaluationWithoutOT.Attacks.CleveImpagliazzo
import EvaluationWithoutOT.Definitions.Tasks

/-!
# From bets to fail-stop cheaters (Section 7.4, Steps 1 and 4)

There is one cheater for each party and each direction. It withholds a message when the bet is on that message and in
its direction. Between them, the four cheaters collect the gain of every bet. Here the oracle is fixed.
-/

noncomputable section
namespace EvaluationWithoutOT

/-- The paper's `τ`: the expected gain for which it is worth quitting, in a protocol of `n` rounds. -/
def threshold (n : ℕ) : ℝ := 1 / (20 * √n)

theorem threshold_nonneg (n : ℕ) : 0 ≤ threshold n := by unfold threshold; positivity

theorem threshold_le {n : ℕ} (pos : 0 < n) : threshold n ≤ 1 / 20 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Real.one_le_sqrt.2 (Nat.one_le_cast.2 pos)])

theorem mul_threshold_sq {n : ℕ} (pos : 0 < n) : n * threshold n ^ 2 = 1 / 400 := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 pos
  rw [threshold, div_pow, mul_pow, Real.sq_sqrt this.le]
  field_simp
  norm_num

theorem one_div_le_threshold {n : ℕ} (pos : 0 < n) : 1 / (4000 * n : ℝ) ≤ threshold n / 200 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_threshold_sq pos,
    mul_le_mul_of_nonneg_left (threshold_le pos) (mul_nonneg n.cast_nonneg (threshold_nonneg n))]

namespace Protocol
variable (P : Protocol Bool)

/-- What the receiver of message `j + 1` outputs if it does not come. From `j = rounds` on, these are the final
outputs. -/
def backup (r : Secret × Secret) (j : ℕ) : Bool := P.output (!speaker j) (P.view r (!speaker j) (min j P.rounds))

/-- The number of messages that are sent when the honest party `p` faces the cheater with the direction `s`. -/
def stopsAt (p : Party) (s : Bool) (bet : Bet) : ℕ :=
  if bet.time < P.rounds ∧ speaker bet.time = (!p) ∧ bet.direction = s then bet.time else P.rounds

/-- What `p` then outputs. -/
def cheated (p : Party) (s : Bool) (bet : Bet) (r : Secret × Secret) : ℝ :=
  (P.output p (P.view r p (P.stopsAt p s bet))).toNat

/-- The speaker quits with the direction `s` exactly when that is the bet. -/
def CarriesOut (quits : Bool → View → Bool) (bet : Secret × Secret → Bet) : Prop :=
  ∀ r s, ∀ i < P.rounds, quits s (P.view r (speaker i) i) = true ↔ bet r = ⟨i, s⟩

variable {P} {quits : Bool → View → Bool} {bet : Secret × Secret → Bet} {ε x : ℝ}

/-! ## The four cheaters collect the gain -/

theorem CarriesOut.transcript (h : P.CarriesOut quits bet) (p : Party) (s : Bool) (r : Secret × Secret) {A B : Strategy}
    (honest : side (A, B) p = P.honest p (side r p).1 (side r p).2)
    (cheater : side (A, B) (!p) = fun l =>
      if quits s ⟨(side r (!p)).1, (side r (!p)).2, l⟩ then none else P.honest (!p) (side r (!p)).1 (side r (!p)).2 l) :
    P.transcript A B = P.history r (P.stopsAt p s (bet r)) := by
  have le : P.stopsAt p s (bet r) ≤ P.rounds := by
    unfold stopsAt
    split_ifs with placed
    exacts [placed.1.le, le_rfl]
  refine P.transcript_eq_history r le (fun i lt => ?_) fun lt => ?_
  · by_cases turn : speaker i = !p
    · have goesOn := mt (h r s i (lt.trans_le le)).1 fun e =>
        lt.ne' (by simp [stopsAt, e, turn, lt.trans_le le])
      rw [turn] at goesOn ⊢
      exact (congrFun cheater _).trans (ite_eq_right goesOn)
    · rw [show speaker i = p by simpa using turn]
      exact congrFun honest _
  · unfold stopsAt at lt ⊢
    split_ifs at lt ⊢ with placed
    · obtain ⟨-, turn, direction⟩ := placed
      have stops := (h r s _ lt).2 (Bet.ext rfl direction)
      rw [turn] at stops ⊢
      exact (congrFun cheater _).trans (ite_eq_left stops)
    · omega

theorem CarriesOut.bias (h : P.CarriesOut quits bet) (p : Party) (s : Bool) :
    P.bias p (P.failStop (!p) (quits s)) = |((twoTapes P.length).ex fun r => P.cheated p s (bet r) r) - 1 / 2| := by
  simp only [Protocol.bias, failStop, twoTapes, secret, Law.ex_prod, Law.ex_map, pr_bit_true]
  refine congrArg (fun x : ℝ => |x - 1 / 2|) ?_
  cases p
  · rw [Law.ex_comm]
    exact Law.ex_congr _ fun a => Law.ex_congr _ fun b =>
      congrArg (fun l => ((P.output false ⟨[], a, l⟩).toNat : ℝ)) (h.transcript false s (([], a), ([], b)) rfl rfl)
  · exact Law.ex_congr _ fun a => Law.ex_congr _ fun b =>
      congrArg (fun l => ((P.output true ⟨[], b, l⟩).toNat : ℝ)) (h.transcript true s (([], a), ([], b)) rfl rfl)

/-- In each execution one cheater carries out the bet, and the other three play to the end. -/
theorem gain_le_cheated (r : Secret × Secret) (b : Bet) : b.gain P.rounds (P.backup r) ≤
    mismatch P.rounds (P.backup r) + (P.cheated alice true b r - P.cheated alice false b r) +
      (P.cheated bob true b r - P.cheated bob false b r) := by
  obtain ⟨j, s⟩ := b
  simp only [Bet.gain, mismatch, cheated, backup, stopsAt, speaker_succ, Nat.min_self,
    Nat.min_eq_right (Nat.le_add_right P.rounds 1)]
  have differ (x y : Bool) : (x.toNat - y.toNat : ℝ) ≤ (x.toNat - y.toNat) ^ 2 := by cases x <;> cases y <;> norm_num
  have aliceAbove := differ (P.output false (P.view r false P.rounds)) (P.output true (P.view r true P.rounds))
  have bobAbove := differ (P.output true (P.view r true P.rounds)) (P.output false (P.view r false P.rounds))
  by_cases lt : j < P.rounds
  · rw [Nat.min_eq_left lt.le]
    cases s <;> cases speaker j <;> cases speaker P.rounds <;> simp [lt, alice, bob] <;> linarith
  · rw [Nat.min_eq_right (not_lt.1 lt)]
    cases s <;> cases speaker j <;> cases speaker P.rounds <;> simp [lt] <;> linarith

/-- If none of the four cheaters achieves much bias, then the bets gain little. -/
theorem CarriesOut.gain_le (h : P.CarriesOut quits bet) {β : ℝ}
    (fair : ∀ p s, P.bias p (P.failStop (!p) (quits s)) ≤ β) :
    ((twoTapes P.length).ex fun r => (bet r).gain P.rounds (P.backup r)) ≤
      ((twoTapes P.length).ex fun r => mismatch P.rounds (P.backup r)) + 4 * β := by
  have collected := (twoTapes P.length).ex_mono fun r => P.gain_le_cheated r (bet r)
  simp only [h.bias, abs_le] at fair
  simp only [Law.ex_add, Law.ex_sub] at collected
  linarith [(fair alice true).2, (fair alice false).1, (fair bob true).2, (fair bob false).1]

/-! ## Protocols that do toss a coin -/

theorem close_backup (close : Close ε (P.outputs [] []) (law fun b : Bool => (b, b))) :
    Close ε ((twoTapes P.length).map fun r => (P.backup r P.rounds, P.backup r (P.rounds + 1)))
      (law fun b : Bool => (b, b)) := by
  rw [outputs, views_eq] at close
  simp only [backup, speaker_succ, Nat.min_self, Nat.min_eq_right (Nat.le_add_right P.rounds 1)]
  cases speaker P.rounds
  exacts [close.map fun k => (k.2, k.1), close]

/-- The two outputs rarely differ. -/
theorem mismatch_le (close : Close ε (P.outputs [] []) (law fun b : Bool => (b, b))) :
    ((twoTapes P.length).ex fun r => mismatch P.rounds (P.backup r)) ≤ ε := by
  simpa [mismatch] using (abs_le.1 ((close_backup close).abs_ex_sub_le (φ := fun k => (k.1.toNat - k.2.toNat) ^ 2)
    (fun _ => sq_nonneg _) fun _ => sq_sub_le_one (toNat_mem_Icc _) (toNat_mem_Icc _))).2

/-- No forecast `x` of the coin is any good. -/
theorem coin_is_uncertain (close : Close ε (P.outputs [] []) (law fun b : Bool => (b, b))) (hx : x ∈ Set.Icc 0 1) :
    1 / 4 - ε ≤ (twoTapes P.length).ex fun r => ((P.backup r P.rounds).toNat - x) ^ 2 := by
  have uniform := (abs_le.1 ((close_backup close).abs_ex_sub_le (φ := fun k => (k.1.toNat - x) ^ 2)
    (fun _ => sq_nonneg _) fun _ => sq_sub_le_one (toNat_mem_Icc _) hx)).1
  rw [Law.ex_map, ex_law, ex_unif_bool] at uniform
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at uniform
  linarith [sq_nonneg (x - 1 / 2)]

/-- **A payoff that is hardly negative must come from a bias,** because the uncertainty of the coin costs `τ / 4`. -/
theorem CarriesOut.exists_bias (h : P.CarriesOut quits bet) (pos : 0 < P.rounds) (hx : x ∈ Set.Icc 0 1)
    (close : Close (1 / (4000 * P.rounds)) (P.outputs [] []) (law fun b : Bool => (b, b)))
    (high : -(threshold P.rounds / 25) ≤
      (twoTapes P.length).ex fun r => (bet r).payoff (threshold P.rounds) P.rounds (P.backup r) x) :
    ∃ p s, 1 / (2000 * √P.rounds) < P.bias p (P.failStop (!p) (quits s)) := by
  by_contra! fair
  have target : 1 / (2000 * √P.rounds) = threshold P.rounds / 100 := by rw [threshold]; ring
  have τpos : 0 < threshold P.rounds / 200 := lt_of_lt_of_le (by positivity) (one_div_le_threshold pos)
  replace close := close.mono (one_div_le_threshold pos)
  have gain := h.gain_le fun p s => (fair p s).trans_eq target
  have times {a b : ℝ} (le : a ≤ b) := mul_le_mul_of_nonneg_left le (threshold_nonneg P.rounds)
  simp only [Bet.payoff, Law.ex_add, Law.ex_sub, Law.ex_const_mul] at high
  linarith [mismatch_le close, times (mismatch_le close), times (coin_is_uncertain close hx), times (threshold_le pos)]

/-- Without messages the two outputs are independent, so they are far from being one uniform bit. -/
theorem rounds_pos (close : Close (1 / 10) (P.outputs [] []) (law fun b : Bool => (b, b))) : 0 < P.rounds := by
  refine Nat.pos_of_ne_zero fun silent => ?_
  let output (p : Party) := (randomString P.length).map fun r => P.output p ⟨[], r, []⟩
  have independent : P.outputs [] [] = (output alice).prod (output bob) := by
    simp only [outputs, views, transcript, silent, output, Law.map_prod_map, Law.map_map]
    rfl
  rw [independent] at close
  have heads := close.symm.pr_le fun k => k.1 = true ∧ True
  have tails := close.symm.pr_le fun k => True ∧ k.2 = false
  have differ := close.pr_le fun k => k.1 = true ∧ k.2 = false
  rw [Law.pr_prod_and _ _ (· = true) fun _ => True] at heads
  rw [Law.pr_prod_and _ _ (fun _ => True) (· = false)] at tails
  rw [Law.pr_prod_and _ _ (· = true) (· = false)] at differ
  generalize (output alice).pr (· = true) = a, (output bob).pr (· = false) = b at heads tails differ
  norm_num [Law.pr_eq, ex_unif_bool] at heads tails differ
  nlinarith

theorem Agrees.bias_eq {P' : Protocol Bool} (h : P.Agrees P') (p : Party) (quits : View → Bool) :
    P.bias p (P.failStop (!p) quits) = P'.bias p (P'.failStop (!p) quits) := by
  simp only [bias, failStop, Law.ex_map, ← h.length]
  refine congrArg (fun x : ℝ => |x - 1 / 2|) (Law.ex_congr_support _ fun a ha => Law.pr_congr_support _ fun b hb => ?_)
  have honest := h.honest_eq p (x := []) (by simp) hb
  have cheater (l : List BitString) (short : P.Short l) : (if quits ⟨[], a, l⟩ then none else P.honest (!p) [] a l) =
      if quits ⟨[], a, l⟩ then none else P'.honest (!p) [] a l := by
    rw [h.honest_eq _ (by simp) ha l short]
  rw [outputAgainst, outputAgainst, ← h.transcript_eq honest cheater, ← h.transcript_eq cheater honest,
    h.output _ _ (Short.fits (by split_ifs <;> exact P.short_iterate _ _ le_rfl) (by simp) hb)]

end Protocol

/-- A coin toss has at least one round. -/
theorem TossesCoin.rounds_pos {P : ℕ → Protocol Bool} (h : TossesCoin P) : ∀ᶠ κ in Filter.atTop, 0 < (P κ).rounds := by
  filter_upwards [(h 0).eventually_le_const (u := 1 / 10) (by norm_num)] with κ close
  exact Protocol.rounds_pos (statDist_le_iff.1 (by simpa using close))

end EvaluationWithoutOT
