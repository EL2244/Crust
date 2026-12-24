import ArbitraryGates.Level.NearlyUniform
import ArbitraryGates.Level.Weighted

/-! # The same chance for all permutations (Sections 4.2 and 11.3)

The weight of a permutation is unknown and may be zero, so we cannot divide by it. Instead each word goes to a random
position `σ`, takes a pseudorandom step from there to `τ`, and goes on to its destination. The first and the last move
are guessed. The middle move needs no guess, and makes the other two almost independent. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {T A ω : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Strings A] [Fintype A] [DecidableEq A]
  [Strings ω] {q : Labels T A → ℝ} {E M c c' h y : ℕ}

/-! ## The last move -/

/-- The weight of the last move, if the word from `i` has come to `τ i` and is bound for `a i`. -/
def onward (q : Labels T A → ℝ) (a τ : Labels T A) : ℝ := 𝟙[Bijective (goal τ)] * q (permuted (goal τ) a)

omit [Strings ω] in
/-- A *record* is a word with its label. After the records have moved to `τ`, the last move takes every word to its
destination. -/
theorem sum_last_move [Fintype ω] (a τ : Labels T A) (X Y : T × A → ω) :
    ∑ R, moves (goal τ) (fun i => (a i, X i)) R * weighted (fun x => q x.1) (fun i => (R i).1, fun i => (R i).2) Y =
      onward q a τ * moves (goal a) X Y := by
  rw [sum_moves_mul, onward, mul_assoc]
  refine ind_mul_congr fun bijective => congrArg _ ((moves_permuted bijective _ X Y).trans ?_)
  exact congrArg (moves · X Y) (funext fun i => Prod.ext rfl (permuted_apply bijective a i))

/-- From uniform positions, the labels of the last move are uniform. -/
theorem ex_onward (vanishes : ∀ a, q a ≠ 0 → Bijective (goal a)) {a : Labels T A} (bijective : Bijective (goal a)) :
    (unif _).ex (onward q a) = (unif _).ex q := by
  simp only [ex_unif, onward, ← sum_moves_mul]
  refine congrArg (· / _) (sum_comm.trans (sum_congr rfl fun b _ => ?_))
  by_cases zero : q b = 0
  · simp [zero]
  -- The last move has the labels `b` for exactly one choice `τ₀` of the positions.
  have last := vanishes b zero
  choose τ₀ reaches using fun i : T × A => (bijective_goal.1 last i.1).2 (a i)
  have composed : goal b ∘ goal τ₀ = goal a := funext fun i => Prod.ext rfl (reaches i)
  refine Eq.trans (sum_congr rfl fun τ _ => congrArg (· * _) (ind_congr ⟨fun h => ?_, ?_⟩)) (sum_ind_eq τ₀ fun _ => q b)
  · exact funext fun i => (bijective_goal.1 last i.1).1 ((h.2 i).trans (reaches i).symm)
  · rintro rfl
    exact ⟨(last.of_comp_iff' _).1 (composed ▸ bijective), reaches⟩

/-! ## The middle move -/

variable [AddCommGroup A] [LinearBits A]

/-- At the cost `c`, every word can take a nearly uniform step. If two words meet, the run is rejected. -/
def TakesSteps (O : Oracle) (E : ℕ) (T A ω : Type) [Fintype T] [DecidableEq T] [Strings A] [Fintype A] [DecidableEq A]
    [AddCommGroup A] [LinearBits A] [Strings ω] (c : ℕ) : Prop :=
  ∃ weight : (T × A → A) → ℝ, NearlyUniform E weight ∧
    Runs O 1 (fun X Y : T × A → ω => ∑ δ, weight δ * moves (goal (shifted δ)) X Y) c

omit [Nonempty T] in
theorem TakesSteps.le (h : TakesSteps O E T A ω c) (le : c ≤ c' := by cost) : TakesSteps O E T A ω c' :=
  h.imp fun _ h => ⟨h.1, h.2.le le⟩

/-- The steps come from a generator of small bias, with `h` truly random exceptions. -/
theorem MovesAlong.takesSteps {Seed : Type} [Strings Seed] [Fintype Seed] {step : Seed → A}
    (hops : MovesAlong O T ω step h c) (bias : SmallBias step (1 / 2 ^ y)) (enough : E + Fintype.card (T × A) ≤ y * h) :
    TakesSteps O E T A ω (Fintype.card (T × A) * (8 * (len Seed + len A) + 2 * O.guessPrice + 20) + 10 + c) := by
  obtain ⟨F, runs, value⟩ := Solves.exists_runs hops (fun x => permuted (goal (shifted fun i => pick step (x.1 i))) x.2)
    fun _ _ h => ⟨h.1, (eq_permuted h.1).2 h.2⟩
  have swapped := runs.pre (s := 0) fun (X, choice) => (choice, X)
  refine ⟨_, bias.nearlyUniform enough, swapped.pseudorandom h step _ fun X choice Y few => ?_⟩
  rw [moves_eq, ← ind_and]
  exact value (choice, X) (fun bijective => ⟨few, bijective⟩) Y

/-! ## All three moves -/

/-- **The weight no longer depends on the labels.** It becomes the square of its mean over them. -/
theorem three_moves (first : RunsNear O E (weighted (ω := A × ω) fun x => q x.1) c M)
    (middle : TakesSteps O E T A (A × ω) c) (last : RunsNear O E (weighted (ω := ω) fun x => q x.1) c M)
    (bounded : ∀ a, |q a| ≤ 1) (vanishes : ∀ a, q a ≠ 0 → Bijective (goal a)) (short : len (T × A → A) < c) :
    RunsNear O E (weighted fun _ : Labelled T A ω => (unif _).ex q ^ 2) (20 * c)
      (2 * M + 2 * Fintype.card (T × A) + 5) := by
  have := Fintype.ofFinite ω
  obtain ⟨weight, uniform, steps⟩ := middle
  -- A run consists of the input and uniform labels `σ`. Each word carries its own label through the first two moves.
  let Run := Labelled T A ω × (T × A → A)
  let Records := T × A → A × ω
  replace first := first.pre (γ := Run) (s := 0) fun ((a, X), σ) => (σ, fun i => (a i, X i))
  replace steps := steps.near (E := E) (uniform.normLE fun _ => normLE_moves _ id)
  have middle := steps.pre (γ := Run × Records) (s := 0) fun (_, R) => R
  replace last := last.pre (γ := (Run × Records) × Records) (s := 0) fun (_, R) => (fun i => (R i).1, fun i => (R i).2)
  -- Its output is right, and has the weight with which the first and the last move both succeed.
  let both (a : Labels T A) := (unif _).ex fun σ => q σ * ∑ δ, weight δ * onward q a (σ + δ)
  have program : RunsNear O E (weighted (ω := ω) fun x => both x.1) (20 * c)
      (2 * M + 2 * Fintype.card (T × A) + 4) := by
    refine (first.bind (middle.bind last)).average.finish (fun (a, X) Y => ?_) (by omega) (by omega)
    rw [weighted, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun σ => ?_
    rw [sum_weighted_mul, mul_assoc]
    by_cases zero : q σ = 0
    · simp only [zero, zero_mul]
    have bijective := vanishes σ zero
    rw [← uniform.symmetric _ bijective]
    simp only [ind_pos bijective, one_mul, moves_permuted bijective, sum_mul]
    refine congrArg _ (Eq.trans (sum_congr rfl fun δ _ => ?_) sum_comm)
    simp only [mul_assoc, ← mul_sum, ← sum_last_move]
    rfl
  -- By the expander mixing lemma, they succeed almost independently.
  refine program.within (within_weighted fun (a, _) bijective => ?_)
  have mixing := uniform.fools.mixing (g := onward q a) bounded fun _ => abs_ind_mul_le (bounded _)
  rwa [ex_onward vanishes bijective, ← sq] at mixing

end ArbitraryGates
