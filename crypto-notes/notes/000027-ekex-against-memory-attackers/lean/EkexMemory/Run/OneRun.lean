import EkexMemory.Run.FinalHybrids
import EkexMemory.Run.Turns
import Shared.Probability.Coupling

/-! # One run hides its bit

A hidden run is changed in three steps into an ideal run: first the rounds, then the two codes of the final phase, then the samples.
The ideal run shows the tale of an independent bit, coupled so that it has the same trace and the same dialogues.

The paper's ideal run shuffles Bob's marked coordinates. Ours has him make the negations of the other tale. That takes twice as many
hybrids, but half of the time the two bits, and with them the tales, are the same.

Stories.lean shows that the values of the forms and the dialogues do not reveal the bit. Turns.lean treats Bob's masks, and
FinalHybrids.lean the final phase. -/

noncomputable section
namespace EkexMemory.Parameters
open Matrix EKEX EKEX.Run Schedule Finset
variable (P : Parameters)

/-- The bound for Alice's messages in the rounds, when her bit is `a`. -/
def aliceBound (β : Bounds) (a : Bool) : ℝ × ℝ :=
  (if Relays P.last a 0 then β.blank else 0) + ∑ r ∈ range P.last, if Relays P.last a (r + 1) then β.origin (r + 1) else 0

/-- The bound for the rounds when her bit is `a`, and the ideal run shows a tale of the bit `a'`. -/
def roundsBound (β : Bounds) (a a' : Bool) : ℝ × ℝ := P.aliceBound β a + (if a = a' then 0 else 2 : ℝ) • ∑ r ∈ range P.last, β.bob r

/-- The same with the two masks of the final phase. -/
def codesBound (β : Bounds) (a a' : Bool) : ℝ × ℝ := P.roundsBound β a a' + (2 : ℝ) • β.origin P.last

/-- The same with the samples. -/
def runBound (β : Bounds) (a a' : Bool) : ℝ × ℝ := P.codesBound β a a' + (P.samples : ℝ) • β.sample

/-- Each of Alice's messages has to be hidden for exactly one of her two bits. -/
theorem aliceBound_add (β : Bounds) : P.aliceBound β false + P.aliceBound β true = β.blank + ∑ r ∈ range P.last, β.origin (r + 1) := by
  have (r : ℕ) (b : ℝ × ℝ) : ((if Relays P.last false r then b else 0) + if Relays P.last true r then b else 0) = b := by
    by_cases h : (P.last - r).bodd <;> simp [Relays, h]
  rw [aliceBound, aliceBound, add_add_add_comm, this, ← sum_add_distrib]
  simp only [this]

theorem ideal_tells (s : Story P.last) (first) : Tells (P.idealScripts s first) (fun r => withForms (s.shown first r)) s.bob.script :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => nofun, nofun, fun _ => ⟨_, wideTurn_reflections _⟩⟩

/-- A story tells the values of any story that has the same trace. -/
theorem real_tells (pos : 0 < P.last) {s s' : Story P.last} {first first'} (same : s.trace first = s'.trace first') :
    Tells (P.realScripts s) (fun r => withForms (s'.shown first' r)) s'.bob.script := by
  have values {r} (le : r ≤ P.last) : s.shown first r = s'.shown first' r ∧ s.change r (s.shown first r) = s'.change r (s'.shown first' r) :=
    Prod.ext_iff.1 (congrFun (congrArg Prod.fst same) ⟨r, Nat.lt_succ_of_le le⟩)
  have own {r} (h : ¬Relays P.last s.a r) : s.shown first r = s.drawn r := (ite_eq_right (h ·.2)).trans (ite_eq_right h)
  refine ⟨fun r le h => ?_, fun r lt => ?_, fun r lt h => ?_,
    fun h h' => ((s.relays_iff 1).1 h').alternates pos ((s.relays_iff 0).1 h), fun _ => ⟨_, wideTurn_reflections _⟩⟩
  · exact congrArg withForms ((own (mt (s.relays_iff r).2 h)).symm.trans (values le).1)
  · refine (s.turn_withForms ..).trans (Eq.trans ?_ (s'.turn_withForms ..).symm)
    rw [← (values lt.le).2, (values lt.le).1]
  · replace h := (s.relays_iff _).1 h
    refine (congrArg (· + _) (s'.turn_withForms ..)).trans ((withForms_add _ (s.drawn (r + 1))).symm.trans (congrArg withForms ?_))
    rw [← (values lt.le).2, ← (values lt).1, own (h.alternates lt), s.shown_of_pos _ r.succ_pos, Story.held, ite_eq_left h]
    rfl

variable {P} (valid : P.Valid) {O : Observers} {T : ℝ} {β : Bounds}
include valid

/-- eKEX's theorem on the rounds, for all of them together. -/
theorem Valid.all_rounds {σ x ideal blank bob alice} (tells : Tells (S := P.schedule) (p := 53) σ x ideal)
    (hidden : Hidden O T σ ideal blank bob alice) :
    O.Indist (T - 130 * overhead) ((blank + ∑ r ∈ range P.last, (bob r + alice r)).1 + 6000 * slip)
      (blank + ∑ r ∈ range P.last, (bob r + alice r)).2 (P.schedule.alone σ P.last) (P.schedule.idealStage x ideal P.last) := by
  suffices ∀ n, 0 < n → n ≤ P.last → O.Indist (T - 130 * overhead) ((blank + ∑ r ∈ range n, (bob r + alice r)).1 + 6000 * slip)
    (blank + ∑ r ∈ range n, (bob r + alice r)).2 (P.schedule.alone σ n) (P.schedule.idealStage x ideal n) from this _ valid.rounds le_rfl
  rintro (_ | r) pos le
  · cases pos
  have few : (r : ℝ) ≤ 127 := by exact_mod_cast (show r ≤ 127 by have : P.last ≤ 127 := valid.schedule.1; omega)
  exact weaken (valid.schedule.rounds_hide (r := r) tells hidden le) (by nlinarith [overhead_pos]) (by nlinarith [slip_pos]) le_rfl

/-- **The rounds** look like the ideal rounds of any story with the same trace. -/
theorem Valid.real_rounds (hides : P.Hides O T β) {s s' : Story P.last} {first first'} (same : s.trace first = s'.trace first') (a')
    (equal : s.a = a' → s = s') :
    O.Indist (T - 5 * overhead - overhead - 130 * overhead) ((P.roundsBound β s.a a').1 + 6000 * slip) (P.roundsBound β s.a a').2
      (P.schedule.alone (P.realScripts s) P.last) (P.schedule.idealStage (fun r => withForms (s'.shown first' r)) s'.bob.script P.last) := by
  have less : T - 5 * overhead - overhead ≤ T := by linarith [overhead_pos]
  rw [roundsBound, aliceBound, add_right_comm _ (∑ _ ∈ _, _), add_assoc _ (_ • _), smul_sum, ← sum_add_distrib]
  refine valid.all_rounds (P.real_tells valid.rounds same) ⟨?_, fun r lt => ?_, fun r lt => ?_⟩
  · simp only [realScripts, Story.relays_iff]
    split_ifs
    exacts [⟨valid.low, weaken hides.blank less le_rfl le_rfl⟩, rfl]
  · split_ifs with h
    · rw [zero_smul, equal h]; exact Run.of_eq rfl
    · exact hidesTurn valid.schedule lt hides _ _
  · simp only [realScripts, Story.relays_iff]
    split_ifs
    exacts [fun I _ A h h' => weaken (hides.origin r lt I A h h') less le_rfl le_rfl, rfl]

/-- **All codes** of a real run look like those of an ideal one. -/
theorem Valid.real_codes (hides : P.Hides O T β) {s s' : Story P.last} {first first'} (same : s.trace first = s'.trace first') (a')
    (equal : s.a = a' → s = s') (w) :
    O.Indist (T - 137 * overhead) ((P.codesBound β s.a a').1 + 2 ^ 14 * slip) (P.codesBound β s.a a').2
      ((P.schedule.alone (P.realScripts s) P.last).bind (realCodes s w))
      (((P.schedule.alone (P.idealScripts s' first') P.last).prod P.freshAnswer).prod P.lastLaw) := by
  have := overhead_pos
  have last := hides.origin (P.last - 1) (by have := valid.rounds; omega)
  rw [Nat.sub_add_cancel valid.rounds] at last
  have ideal := valid.all_rounds (O := O) (T := T) (blank := 0) (bob := 0) (alice := 0) (P.ideal_tells s' first')
    ⟨(rfl : (0 : ℝ × ℝ) = 0), fun _ _ => Run.of_eq rfl, fun _ _ => (rfl : (0 : ℝ × ℝ) = 0)⟩
  have rounds := prepared (T' := T - 137 * overhead) (valid.real_rounds hides same a' equal) (valid.cheap_realCodes s w) (by linarith)
  have final := weaken (T' := T - 137 * overhead) (valid.codes_hide last (fun r => withForms (s'.shown first' r)) s'.bob.script s w)
    (by linarith) le_rfl le_rfl
  have back := prepared (T' := T - 137 * overhead) (backwards ideal) valid.cheap_idealCodes (by linarith)
  rw [← bind_idealCodes]
  refine weaken (chain rounds (chain final back)) le_rfl ?_ ?_ <;>
    simp only [codesBound, Pi.zero_apply, add_zero, sum_const_zero, Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith [slip_pos]

/-- **The hybrid argument,** for two tales that show the same. -/
theorem Valid.tale_hides (hides : P.Hides O T β) {t t' : Tale P.last} (same : (t.1.trace t.2.1, t.2.2) = (t'.1.trace t'.2.1, t'.2.2)) (a')
    (equal : t.1.a = a' → t = t') (coin otherwise) :
    O.Indist (T - 138 * overhead) ((P.runBound β t.1.a a').1 + 2 ^ 14 * slip) (P.runBound β t.1.a a').2
      (P.gated coin otherwise fun d => .pure (P.agreeingPlan t d)) (P.gated coin otherwise (P.idealPlan t')) := by
  have := overhead_pos
  obtain ⟨trace, talk⟩ := Prod.mk.inj same
  rw [gated_real, gated_ideal, show t.1.closing = t'.1.closing from congrArg Prod.snd trace, talk]
  generalize Setting.mk coin t'.1.closing t'.2.2 otherwise = E
  have codes := valid.run_codes E (P.realCoins t.1.b) fun w =>
    valid.real_codes hides trace a' (fun h => congrArg Prod.fst (equal h)) (w !t.1.a)
  have samples := valid.all_samples hides.sample E ((P.schedule.alone (P.idealScripts t'.1 t'.2.1) P.last).prod P.freshAnswer) t.1.b
  refine weaken (chain (T := T - 138 * overhead) (weaken codes (by linarith) le_rfl le_rfl) (weaken samples (by linarith) le_rfl le_rfl))
    le_rfl ?_ ?_ <;> simp only [runBound, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith

/-- The same for the tales of two bits. -/
theorem Valid.bits_hide (hides : P.Hides O T β) (a a' otherwise) :
    O.Indist (T - 138 * overhead) ((P.runBound β a a').1 + 2 ^ 14 * slip) (P.runBound β a a').2
      ((tales P.strategy P.last a).bind fun t => P.gated a otherwise fun d => .pure (P.agreeingPlan t d))
      ((tales P.strategy P.last a').bind fun t => P.gated a otherwise (P.idealPlan t)) := by
  have bit {t} (h : t ∈ (tales P.strategy P.last a).support) : t.1.a = a := by
    obtain ⟨s, hs, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨_, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 h
    exact of_stories hs
  by_cases equal : a = a'
  · subst equal
    exact wired _ fun t h => by simpa only [bit h] using valid.tale_hides hides (t := t) rfl a (fun _ => rfl) a otherwise
  obtain ⟨π, ⟨left, right⟩, same⟩ := Law.exists_coupling_of_map_eq
    ((tales_hide valid.rounds valid.agrees_pos a).trans (tales_hide valid.rounds valid.agrees_pos a').symm)
  rw [← left, ← right, Law.map_bind, Law.map_bind]
  refine wired π fun t h => ?_
  obtain rfl := bit (left ▸ Law.mem_support_map.2 ⟨t, h, rfl⟩)
  exact valid.tale_hides hides (same t h) a' (absurd · equal) _ otherwise

/-- **One run.** Given that it is hidden, a run looks like an ideal run with an independent bit. -/
theorem Valid.one_run (hides : P.Hides O (T + 2 ^ 129) β) {q : ℝ} (pos : 0 < q) (likely : q ≤ P.quiet) :
    O.Indist T (((P.total β).1 + 1 / 2 ^ 100) / q) ((P.total β).2 / q) valid.model.realRun valid.model.idealRun := by
  obtain ⟨otherwise⟩ := (P.idealLaw.bind Plan.alone).nonempty
  intro (φ : P.View × Bool → ℝ) ρ bias range
  have bound := wired_mean (unif Bool) (fun a _ => wired_mean (unif Bool) fun a' _ => valid.bits_hide hides a a' otherwise) φ ρ
    (O.mono bias (by unfold overhead; linarith)) range
  let real (a) := (tales P.strategy P.last a).ex fun t =>
    ((P.quietLaw.bind fun d => .pure (P.agreeingPlan t d)).bind Plan.alone).ex fun v => φ (v, a)
  let ideal (a a') := (tales P.strategy P.last a').ex fun t => ((P.quietLaw.bind (P.idealPlan t)).bind Plan.alone).ex fun v => φ (v, a)
  have realRun : valid.model.realRun.ex φ = (unif Bool).ex real := by simp only [RunModel.realRun, valid.hidden_eq]; rfl
  have idealRun : valid.model.idealRun.ex φ = (unif Bool).ex fun a => (unif Bool).ex (ideal a) := Law.ex_prod' ..
  simp only [Law.ex_bind (unif Bool), Law.ex_bind (tales ..), ex_gated, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul] at bound
  rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos valid.quiet_pos] at bound
  rw [realRun, idealRun, div_mul_eq_mul_div, ← add_div, le_div_iff₀' pos, total, ← aliceBound_add]
  refine (mul_le_mul_of_nonneg_right likely (abs_nonneg _)).trans (bound.trans ?_)
  simp only [ex_unif_bool, runBound, codesBound, roundsBound, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, slip]
  linarith [range_nonneg valid.model.realRun range]

end EkexMemory.Parameters
