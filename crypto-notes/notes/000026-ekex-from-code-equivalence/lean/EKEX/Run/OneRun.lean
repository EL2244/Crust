import EKEX.Run.FinalHybrids
import EKEX.Run.Negation

/-! # One run hides its bit

A run with equal coins is changed in three steps into an ideal run, in which the coin plays no part: first the rounds, then Bob's
last code, then the samples. The rounds have something to hide for only one of the two coins at each step, so their bounds count
half. -/

noncomputable section
namespace EKEX.Parameters
open Matrix Run Schedule

/-- A pair (τ, ε) for each thing that a run has to hide. -/
structure Bounds : Type where
  blank : ℝ × ℝ
  /-- Bob's mask in round `r`. -/
  negation : ℕ → ℝ × ℝ
  /-- A mask on the commitment of round `r`: Alice's, and in the last round also Bob's. -/
  origin : ℕ → ℝ × ℝ
  sample : ℝ × ℝ

variable (P : Parameters)

def total (β : Bounds) : ℝ × ℝ :=
  (2⁻¹ : ℝ) • (β.blank + ∑ r ∈ Finset.range P.last, (β.negation r + β.origin (r + 1))) + β.origin P.last + (P.samples : ℝ) • β.sample

/-- The four facts of `EKEX.Hiding` hold at all sizes of a run. -/
structure Hides (O : Observers) (T : ℝ) (β : Bounds) : Prop where
  blank : O.HidesBlank 37 T β.blank.1 β.blank.2 4 (P.n 0) (P.schedule.hullDim 0)
  negation : ∀ r < P.last, O.HidesNegation 37 T (β.negation r).1 (β.negation r).2 (P.schedule.length r + P.schedule.added r)
    (P.schedule.hullDim r + P.schedule.added r) (4 + P.schedule.added r + P.schedule.setAside r) (P.schedule.addedPairs r)
  origin : ∀ r < P.last, O.HidesOrigin 37 T (β.origin (r + 1)).1 (β.origin (r + 1)).2 (P.schedule.length (r + 1))
    (P.schedule.hullDim (r + 1)) 4
  sample : O.HidesNoise 37 T β.sample.1 β.sample.2 4 (P.n P.last) (P.schedule.hullDim P.last) P.ℓ₁ P.ℓ₂

/-- The bound for the rounds when both coins are `a`. -/
def roundsBound (β : Bounds) (a : Bool) : ℝ × ℝ :=
  (if (P.last - 0) % 2 = a.toNat then 0 else β.blank) + ∑ r ∈ Finset.range P.last,
    ((if (P.last - r) % 2 = a.toNat then 0 else β.negation r) + if (P.last - (r + 1)) % 2 = a.toNat then 0 else β.origin (r + 1))

theorem roundsBound_add (β : Bounds) : P.roundsBound β false + P.roundsBound β true =
    β.blank + ∑ r ∈ Finset.range P.last, (β.negation r + β.origin (r + 1)) := by
  have this (t : ℕ) (b : ℝ × ℝ) : ((if t % 2 = false.toNat then 0 else b) + if t % 2 = true.toNat then 0 else b) = b := by
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]
  rw [roundsBound, roundsBound, add_add_add_comm, this, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun r _ => by rw [add_add_add_comm, this, this])

variable {P} (valid : P.Valid) {O : Observers} {T : ℝ} {β : Bounds}
include valid

theorem Valid.all_rounds {σ x δ blank bob alice} (tells : Tells (S := P.schedule) (p := 37) σ x δ) (hidden : Hidden O T σ δ blank bob alice) :
    O.Indist (T - 130 * overhead) ((blank + ∑ r ∈ Finset.range P.last, (bob r + alice r)).1 + 6000 * slip)
      (blank + ∑ r ∈ Finset.range P.last, (bob r + alice r)).2 (P.schedule.alone σ P.last) (P.schedule.idealStage x δ P.last) := by
  obtain ⟨r, e⟩ := Nat.exists_eq_add_one.2 valid.rounds
  have few : (r : ℝ) ≤ 127 := by exact_mod_cast (show r ≤ 127 by have : P.last ≤ 127 := valid.schedule.1; omega)
  have := valid.schedule.rounds_hide (r := r) tells hidden (show r < P.last by omega)
  rw [e]
  exact weaken this (by nlinarith [overhead_pos]) (by nlinarith [slip_pos]) le_rfl

/-- **The rounds** of either story look like the ideal rounds for the same numbers. -/
theorem Valid.real_rounds (hides : P.Hides O T β) (a A B) :
    O.Indist (T - overhead - 130 * overhead) ((P.roundsBound β a).1 + 6000 * slip) (P.roundsBound β a).2
      (P.schedule.alone (P.realScripts (a, A) (a, B)) P.last)
      (P.schedule.idealStage (P.idealScripts (numbers a A B)).1.value (P.idealScripts (numbers a A B)).2 P.last) := by
  have less : T - overhead ≤ T := by linarith [overhead_pos]
  refine valid.all_rounds (P.real_tells a A B valid.rounds) ⟨?_, fun r lt => ?_, fun r lt => ?_⟩
  · simp only [realScripts, relays_iff, ite_not]
    split_ifs
    exacts [rfl, ⟨valid.low, weaken hides.blank less le_rfl le_rfl⟩]
  · rw [show (P.idealScripts (numbers a A B)).2.turn r = 1 from rfl]
    by_cases leads : (P.last - r) % 2 = a.toNat
    · rw [ite_eq_left leads, show (P.realScripts (a, A) (a, B)).2.turn r = 1 from ite_eq_left leads]
      exact Run.of_eq rfl
    · rw [ite_eq_right leads, show (P.realScripts (a, A) (a, B)).2.turn r = -1 from ite_eq_right leads]
      exact valid.schedule.hidesTurn_neg lt rfl (hides.negation r lt)
  · simp only [realScripts, relays_iff, ite_not]
    split_ifs
    exacts [rfl, fun I _ A h h' => weaken (hides.origin r lt I A h h') less le_rfl le_rfl]

/-- **The hybrid argument,** for one value of the coins. -/
theorem Valid.gated_hides (hides : P.Hides O T β) (a otherwise) :
    O.Indist (T - 133 * overhead) ((P.roundsBound β a).1 + ((β.origin P.last).1 + P.samples * β.sample.1 + 2 ^ 14 * slip))
      ((P.roundsBound β a).2 + ((β.origin P.last).2 + P.samples * β.sample.2))
      (P.gated a otherwise (P.planGiven a a)) (P.gated a otherwise P.idealGiven) := by
  have := overhead_pos
  rw [gated_real valid.rounds, gated_ideal]
  conv => arg 6; rw [← numbers_uniform a, Law.bind_bind]; simp -implicitDefEqProofs only [law_bind]
  refine wired _ fun A _ => wired _ fun B _ => wired _ fun u _ => ?_
  have last := hides.origin (P.last - 1) (by have := valid.rounds; omega)
  rw [Nat.sub_add_cancel valid.rounds] at last
  have ideal := valid.all_rounds (O := O) (T := T) (blank := 0) (bob := 0) (alice := 0) (P.ideal_tells (numbers a A B))
    ⟨(rfl : (0 : ℝ × ℝ) = 0), fun _ _ => Run.of_eq rfl, fun _ _ => (rfl : (0 : ℝ × ℝ) = 0)⟩
  have beside := wired P.lastLaw fun X _ => prepared (T' := T - 132 * overhead) (backwards ideal) (valid.cheap_beside X) (by linarith)
  rw [Law.bind_comm, Law.bind_comm P.lastLaw] at beside
  have code (w : Bool → _) :=
    chain (prepared (T' := T - 132 * overhead) (valid.real_rounds hides a A B) (valid.cheap_finalCode a (w a)) (by linarith)) <|
    chain (weaken (valid.last_mask last _ _ a (w a)) (by linarith) le_rfl le_rfl) <|
      chain (of_close (Close.bind _ fun s => (valid.close_extended a).map (s, ·))) beside
  have few : (P.samples : ℝ) ≤ 2 ^ 17 := by exact_mod_cast valid.samples
  refine weaken (chain (wired _ fun w _ => wired _ fun c _ => prepared (T' := T - 133 * overhead) (code w) (valid.cheap_gate _ w c) (by linarith))
    (weaken (valid.all_samples hides.sample _ _ a) (by linarith) le_rfl le_rfl)) le_rfl ?_ ?_ <;>
    simp only [Pi.zero_apply, add_zero, Finset.sum_const_zero, Prod.fst_zero, Prod.snd_zero] <;> nlinarith [slip_pos]

/-- **One run.** Given that it is hidden, a run looks like an ideal run with an independent bit. -/
theorem Valid.one_run (hides : P.Hides O (T + 2 ^ 129) β) (swap : Bool) {q : ℝ} (pos : 0 < q) (likely : q ≤ 1 - 2 * P.missed) :
    O.Indist T (((P.total β).1 + 1 / 2 ^ 100) / q) ((P.total β).2 / q) (valid.model swap).realRun (valid.model swap).idealRun := by
  obtain ⟨otherwise⟩ := ((valid.model swap).ideal.bind Plan.alone).nonempty
  have quiet := likely.trans P.quiet_likely
  have split (φ : P.View × Bool → ℝ) (a plan) : (P.gated a otherwise plan).ex φ = φ (otherwise, a) +
      (P.noiseLaw.pr fun d => ∀ j, P.Quiet d j) * ((((P.quietLaw.bind plan).bind Plan.alone).ex fun v => φ (v, a)) - φ (otherwise, a)) := by
    rw [← Law.ex_const P.quietLaw (φ (otherwise, a)), Law.ex_bind, Law.ex_bind, ← Law.ex_sub, Law.ex_const, quietLaw, Law.pr_mul_ex_cond,
      ← sub_eq_iff_eq_add', ← Law.ex_const P.noiseLaw (φ (otherwise, a)), gated, Law.ex_bind, ← Law.ex_sub]
    refine Law.ex_congr _ fun d => ?_
    split_ifs <;> simp
  have real : (valid.model swap).realRun = (unif Bool).bind fun a => ((P.quietLaw.bind (P.planGiven a a)).bind Plan.alone).map (·, a) :=
    Law.bind_congr _ fun a => congrArg (fun μ => (μ.bind Plan.alone).map (·, a)) (P.planLaw_hidden valid.rounds (pos.trans_le quiet) a)
  suffices O.Indist (α := P.View × Bool) T (((P.total β).1 + 1 / 2 ^ 100) / q) ((P.total β).2 / q)
    ((unif Bool).bind fun a => ((P.quietLaw.bind (P.planGiven a a)).bind Plan.alone).map (·, a))
    (((P.quietLaw.bind P.idealGiven).bind Plan.alone).prod (unif Bool)) by rw [real]; exact this
  intro φ ρ bias range
  have bound := wired_mean (unif Bool) (fun a _ => valid.gated_hides hides a otherwise) φ ρ
    (O.mono bias (by unfold overhead; linarith)) range
  have gap : ((unif Bool).bind fun a => P.gated a otherwise (P.planGiven a a)).ex φ -
        ((unif Bool).bind fun a => P.gated a otherwise P.idealGiven).ex φ =
      (P.noiseLaw.pr fun d => ∀ j, P.Quiet d j) *
        (((unif Bool).bind fun a => ((P.quietLaw.bind (P.planGiven a a)).bind Plan.alone).map (·, a)).ex φ -
          (((P.quietLaw.bind P.idealGiven).bind Plan.alone).prod (unif Bool)).ex φ) := by
    rw [Law.ex_prod']
    simp -implicitDefEqProofs only [Law.ex_bind (unif Bool), ex_unif_bool, split, Law.ex_map]
    ring
  rw [gap, abs_mul, abs_of_pos (pos.trans_le quiet), ex_unif_bool, ex_unif_bool] at bound
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀' pos, total, ← roundsBound_add]
  refine (mul_le_mul_of_nonneg_right quiet (abs_nonneg _)).trans (bound.trans ?_)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, slip]
  nlinarith [range (otherwise, true) (otherwise, true)]

end EKEX.Parameters
