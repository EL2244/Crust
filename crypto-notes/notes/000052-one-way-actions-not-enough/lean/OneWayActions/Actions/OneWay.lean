import OneWayActions.Actions.Encoded
import OneWayActions.OneOracle.Games
import OneWayActions.Background.Symmetry

/-!
# The action is one-way

This is the game for `OW` at the end of Section 6.2. In the quotient, many secrets give the same sample, so none of them can
be found. There is one such game for each point.
-/

noncomputable section
namespace OneWayActions.Blueprints
open Complexity Cryptography Classical Filter Shared

variable {Ω M G : ℕ → Type} [∀ n, Finite (Ω n)] {T : Towers Ω} [∀ n, Group (M n)] [∀ n, MulAction (M n) (Ω n)]
  [∀ n, Group (G n)] [∀ n, Coded (G n)] [∀ n, Bits (G n)] [∀ n, Finite (G n)] (B : Blueprints T M G)

/-- The player sees `x` and `g x`, and has to write down `g`. -/
@[reducible] def inversionGame (n : ℕ) (x : (B.nth n).Point) : Game (Ω n) (Str (T.length n)) where
  Challenge := G n
  Slot := Bool
  Input := Idx (Str (B.length n) × Str (B.length n))
  Output := Idx (G n)
  draw := unif (G n)
  shown g moved := cond moved ((B.nth n).act g x).1 x.1
  input g y := bitsOf (B.join n (y false, x.2), B.join n (y true, ((B.nth n).act g x).2))
  wins g output := output = bitsOf g

variable {n : ℕ} {x : (B.nth n).Point}

theorem fits_inversionGame : (B.inversionGame n x).Fits (2 * B.length n + len (G n) + 2) :=
  ⟨by simp, show len (_ × _) ≤ _ by simp [len_prod, len_fun, len_F2]; omega, show len (G n) ≤ _ by omega⟩

/-- In the quotient, multiplying `g` by an element that keeps `x` within its class changes nothing that the player sees. So
with `N` such elements, the game has value at most `1 / N`. -/
theorem valueAtMost_inversionGame {N : ℝ} (pos : 0 < N) (large : (T.tower n).HasLargeClasses (M n) (B.nth n).start N)
    (possible : x ∈ (B.nth n).points.support) {j : ℕ} (le : j ≤ (T.tower n).height) :
    (B.inversionGame n x).ValueAtMost ((T.tower n).level j).keys ((T.tower n).level j).hash (1 / N) := by
  refine fun encode A => Law.ex_le_const _ fun ω => ?_
  have := Finite.of_injective _ (B.nth n).injective
  have := B.short.faithful n
  have many := large j le ω x.1 (Law.mem_support_prod.1 possible).1
  refine pr_guess_le (fun m => Equiv.mulRight ((B.nth n).lift m.1 x.2 x.2)) ?distinct bitsOf_injective ?blind pos many
  case distinct => exact fun g m m' eq => Subtype.ext ((B.nth n).injective (by simpa [Blueprint.lift] using eq))
  case blind =>
    intro m g
    simp only [Equiv.coe_mulRight, Blueprint.act_mul, Blueprint.act_lift]
    simp only [Blueprint.act, Bool.cond_true, Bool.cond_false, B.invariant n j ω _ _ _ m.2]

/-- The action is free, so any element that takes `x` to `g x` is `g` itself and wins the game. -/
theorem oneWayFrom_of_game {w : T.hashing.World} {S : ℝ} (possible : x ∈ (B.nth n).points.support)
    (hard : ∀ A, w.oracle.HasCircuit S A → (B.inversionGame n x).success (T.encode w n) A ≤ 1 / S) :
    (B.action w n).OneWayFrom w.oracle S (.pure (B.write w n x)) := fun A circuit => by
  refine le_trans ((unif (G n)).pr_mono fun g ⟨g', output, solves⟩ => ?_) (hard A circuit)
  obtain rfl : g' = g := (B.nth n).act_injective possible <|
    B.write_inj.1 (((B.action_write w n g' x).symm.trans solves).trans (B.action_write w n g x))
  beta_reduce at output
  rwa [action_write] at output

/-- **The action is one-way,** if the classes are large. -/
theorem eventually_oneWay {S : ℕ → ℝ} (resists : T.Resists S)
    (large : ∀ᶠ n in atTop, (T.tower n).HasLargeClasses (M n) (B.nth n).start (2 * S n)) :
    ∀ᶠ w in T.hashing.worlds, ∀ᶠ n in atTop, (B.action w n).OneWay w.oracle (S n) := by
  have bits := B.short.bits
  have few (n) : Nat.card (B.nth n).points.support ≤ 2 ^ (2 * B.length n + len (G n) + 2) :=
    (Finite.card_subtype_le _).trans <| (B.card_point_le n).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hard := resists.eventually_hardToWin (fun n (x : (B.nth n).points.support) => B.inversionGame n x) (by fun_prop) few
    (fun _ _ => B.fits_inversionGame) <| by
      filter_upwards [large, resists.eventually_pos] with n large pos x j le
      exact B.valueAtMost_inversionGame (mul_pos two_pos pos) large x.2 le
  refine hard.mono fun w hard => hard.mono fun n hard => Action.oneWay_of_forall fun s mem => ?_
  obtain ⟨x, possible, rfl⟩ := Law.mem_support_map.1 mem
  exact B.oneWayFrom_of_game possible (hard ⟨x, possible⟩)

end OneWayActions.Blueprints
