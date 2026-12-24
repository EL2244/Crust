import ConstantNoise.Simulation.Agreement
import ConstantNoise.Simulation.BadEvents
import ConstantNoise.Simulation.FailureSearch

/-!
# The advantage is at most the probability of Ask or of a bad event

The real and the random game are sampled from one world (`Planting.lean`), and both follow the intermediate game until
there is trouble (`Agreement.lean`). Here the probabilities of the kinds of trouble are added up.
-/

noncomputable section
namespace ConstantNoise
open Function Parameters
variable {U c B C Q qD : ℕ} {μ : Law Hash} {A : Attacker U} {decaps : Hash → SecretKey → Ciphertext → Option SharedKey}

/-- The probability of the guess 1 when all random choices of the game are fixed. -/
def guessChance (decaps : Hash → SecretKey → Ciphertext → Option SharedKey) (A : Attacker U) (real : Bool) (H : Hash)
    (sk : Fin U → SecretKey) (z : Fin U → Fin c → Str 512) (random : Fin U → Fin c → SharedKey) : ℝ :=
  ((A fun ν => publicKey H (sk ν)).trace (answer H (fun ν => decaps H (sk ν)) fun ν t =>
    (encaps H (publicKey H (sk ν)) (z ν t)).map fun e => (e.1, if real then e.2 else random ν t)) []).pr (·.1 0 = 1)

theorem pr_game (real : Bool) : (μ.bind (game decaps A c real)).pr (· = 1) =
    μ.ex fun H => (unif _).ex fun sk => (unif _).ex fun z => (unif _).ex fun random =>
      guessChance (c := c) decaps A real H sk z random := by
  simp only [game, guessChance, Law.pr_bind, Law.pr_map, Strategy.run_eq_trace]

/-! ## The two games in one world -/

namespace World
variable (W : World U c) (decaps A) (streams : SetStreams U C) (s : Hidden U c)

/-- The probability of the guess 1 in the game that is sampled from this world. -/
def guessChance (other : Fin U × Fin c → SharedKey) (real : Bool) : ℝ :=
  ConstantNoise.guessChance decaps A real (W.plant s (fun t => if real then (W.header t).K else other t) streams) s.sk
    (fun ν t => s.z (ν, t)) fun ν t => if real then other (ν, t) else (W.header (ν, t)).K

/-- The difference between the real and the random game in this world. -/
def gap : ℝ :=
  (unif _).ex fun other => |W.guessChance A decaps streams s other true - W.guessChance A decaps streams s other false|

variable {W decaps A streams s}

theorem gap_nonneg : 0 ≤ W.gap A decaps streams s := Law.const_le_ex _ fun _ => abs_nonneg _

theorem gap_le_one : W.gap A decaps streams s ≤ 1 := Law.ex_le_const _ fun _ =>
  abs_sub_le_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

/-- In both games the attacker gets the keys and the challenges of the world. -/
theorem Planted.guessChance_eq {real : Bool} {other : Fin U × Fin c → SharedKey} {G : Hash}
    (planted : W.Planted s (fun t => if real then (W.header t).K else other t) G) :
    ConstantNoise.guessChance decaps A real G s.sk (fun ν t => s.z (ν, t))
        (fun ν t => if real then other (ν, t) else (W.header (ν, t)).K) =
      ((A W.pk).trace (answer G (fun ν => decaps G (s.sk ν)) fun ν t => W.challenge (ν, t)) []).pr (·.1 0 = 1) := by
  have challenge (ν t) : ((encaps G (W.pk ν) (s.z (ν, t))).map fun e =>
      (e.1, if real then e.2 else if real then other (ν, t) else (W.header (ν, t)).K)) = W.challenge (ν, t) := by
    rw [planted.encaps_eq (ν, t), World.challenge, Option.map_map, Option.map_map]
    exact congrArg (Option.map · _) (by cases real <;> rfl)
  simp only [ConstantNoise.guessChance, planted.publicKey_eq, challenge]

/-- **Identical until bad.** -/
theorem gap_le_trouble (isDecaps : IsDecaps decaps) (yields : Yields streams W.x) (distinct : s.Distinct)
    (salts : Injective fun t => (W.header t).salt) : W.gap A decaps streams s ≤ (W.run A).pr (W.Trouble s) := by
  refine Law.ex_le_const _ fun other => ?_
  have planted (real : Bool) := W.planted (fun t => if real then (W.header t).K else other t) yields distinct salts
  rw [World.guessChance, World.guessChance, (planted true).guessChance_eq, (planted false).guessChance_eq]
  exact (A W.pk).abs_sub_le_pr_bad Trouble.later ((planted true).answer_eq isDecaps) ((planted false).answer_eq isDecaps)
    (· 0 = 1)

theorem pr_trouble_le (run : Law (List Query)) : run.pr (W.Trouble s) ≤
    run.pr W.Ask + run.pr W.Bad + run.pr fun history => ∃ q ∈ history, s.GuessedBy W.H q := by
  refine le_trans (Law.pr_le_add _ ?_) (add_le_add (Law.pr_or_le _ _ _) le_rfl)
  rintro history (ask | bad | guess)
  exacts [.inl (.inl ask), .inl (.inr bad), .inr guess]

/-- The secrets are rarely repeated or guessed. -/
theorem ex_gap_le [NeZero c] (isDecaps : IsDecaps decaps) (asks : A.QueriesAtMost Q qD) (yields : Yields streams W.x) :
    (unif _).ex (W.gap A decaps streams) ≤ (W.run A).pr W.Ask + (W.run A).pr W.Bad + Q * (2 * ((U * c : ℕ) / 2 ^ 256)) +
      4 * ((U * c : ℕ) ^ 2 / 2 ^ 256) + oneIf (¬ Injective fun t => (W.header t).salt) := by
  have fixed (s : Hidden U c) : W.gap A decaps streams s ≤
      (W.run A).pr W.Ask + (W.run A).pr W.Bad + ((W.run A).pr fun history => ∃ q ∈ history, s.GuessedBy W.H q) +
        oneIf (¬ s.Distinct) + oneIf (¬ Injective fun t => (W.header t).salt) := by
    have nonneg := (Law.pr_nonneg _ _).trans (pr_trouble_le (W := W) (s := s) (W.run A))
    exact le_add_oneIf_not gap_le_one (add_nonneg nonneg (oneIf_nonneg _)) fun salts =>
      le_add_oneIf_not gap_le_one nonneg fun distinct => (gap_le_trouble isDecaps yields distinct salts).trans (pr_trouble_le _)
  refine (Law.ex_mono _ fixed).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const, ← pr_eq_ex]
  linarith [Hidden.pr_guessed asks W, Hidden.pr_not_distinct (U := U) (c := c)]

end World

/-! ## The two bounds -/

/-- **From the real and the random game to the intermediate game.** -/
theorem advantage_le_intermediate [NeZero U] [NeZero c] (isDecaps : IsDecaps decaps) (asks : A.QueriesAtMost Q qD)
    (hN : U * c ≤ 2 ^ 64) : ∃ B₀, ∀ B ≥ B₀, ∀ μ, IsRandom μ B → advantage decaps A c μ ≤
      intermediateChance A c μ World.Ask + intermediateChance A c μ World.Bad + ((U * c : ℕ) + Q) / 2 ^ 189 := by
  obtain ⟨C, uniform⟩ := sets_are_uniform (Fin U) (δ := 1 / 2 ^ 192) (by positivity)
  refine ⟨32 * C, fun B fits μ random => ?_⟩
  calc advantage decaps A c μ
      ≤ (unif (SetStreams U C)).ex fun streams => (worlds c μ (setsOf streams)).ex fun W =>
          (unif _).ex (W.gap A decaps streams) := by
        rw [advantage, pr_game, pr_game, random.ex_plant fits true, random.ex_plant fits false]
        iterate 4 refine Law.abs_ex_sub_le _ fun _ => ?_
        exact le_rfl
    _ ≤ ((uniformSets.iid (Fin U)).ex fun x => eventChance (c := c) A μ x World.Ask + eventChance (c := c) A μ x World.Bad +
          Q * (2 * ((U * c : ℕ) / 2 ^ 256)) + 4 * ((U * c : ℕ) ^ 2 / 2 ^ 256) + (U * c : ℕ) ^ 2 / 2 ^ 256) + 1 / 2 ^ 192 := by
        refine uniform _ _ (fun _ => Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => World.gap_nonneg)
          (fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => World.gap_le_one) fun streams x yields => ?_
        rw [yields.setsOf_eq]
        refine (Law.ex_mono_support _ fun W mem => World.ex_gap_le isDecaps asks (by rwa [sets_of_mem_worlds mem])).trans ?_
        rw [Law.ex_add, ← pr_eq_ex]
        simp only [Law.ex_add, Law.ex_const, eventChance]
        exact add_le_add le_rfl (pr_repeated_salts x)
    _ ≤ _ := by
        simp only [Law.ex_add, Law.ex_const, intermediateChance]
        have one : (1 : ℝ) ≤ (U * c : ℕ) := Nat.one_le_cast.2 (NeZero.pos (U * c))
        have few : ((U * c : ℕ) : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
        have Q₀ := Nat.cast_nonneg (α := ℝ) Q
        generalize ((U * c : ℕ) : ℝ) = N at *
        linarith [mul_le_mul_of_nonneg_right few (zero_le_one.trans one), mul_le_mul_of_nonneg_right few Q₀]

/-- **The bad events are rare.** Almost all of the bound is its first term, the search for a failure. -/
theorem bad_is_rare [NeZero c] (random : IsRandom μ B) (asks : A.QueriesAtMost Q qD) (hN : U * c ≤ 2 ^ 64) :
    intermediateChance A c μ World.Bad ≤
      Q / 2 ^ 24 * (U * (33 / 32 * uniformSets.ex worstFailure + 1 / 2 ^ 122)) + (U + Q + qD) / 2 ^ 191 := by
  have union (x : Fin U → SecretSets) := eventChance_or (sameHash_is_rare (A := A) random x) <|
    eventChance_or (premature_is_rare asks x) <| eventChance_or (forged_is_rare random asks x) <|
    eventChance_or (tagCollision_is_rare random asks x hN) <|
    eventChance_or (early_is_rare random asks x) (failure_is_rare random asks x)
  refine (Law.ex_mono _ fun x => (eventChance_mono fun W history bad => ?covered).trans (union x)).trans ?total
  case covered =>
    have absorb (a b : Prop) : a ∨ ¬ a ∧ b ↔ a ∨ b := by tauto
    rw [absorb]
    cases bad <;> simp only [*, not_false_eq_true, true_or, or_true]
  case total =>
    simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Law.ex_pi_apply (fun _ : Fin U => uniformSets) _ worstFailure, nsmul_eq_mul]
    have keys : (U : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (Nat.le_mul_of_pos_right U (NeZero.pos c)).trans hN
    have challenges : (U * c : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
    have qD₀ := Nat.cast_nonneg (α := ℝ) qD
    linarith [mul_le_mul_of_nonneg_right keys (Nat.cast_nonneg U), mul_le_mul_of_nonneg_right challenges qD₀,
      Nat.cast_nonneg (α := ℝ) Q]

end ConstantNoise
