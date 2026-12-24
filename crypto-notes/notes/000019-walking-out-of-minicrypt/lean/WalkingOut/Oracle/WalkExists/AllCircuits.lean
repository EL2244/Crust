import WalkingOut.Oracle.Construction.Translation
import WalkingOut.Oracle.WalkExists.OneDistinguisher

/-!
# The union bound over all distinguishers (Section 10.4)

There are far fewer than `e^(2S²)` circuits of size `S`, so almost every oracle defeats them all.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Filter Forest Function Real

namespace Shape
variable {P : Shape} {S : ℕ} {G : BitList → F2} {x : P.forest.Config}

/-- A circuit of size `S`, a game with its clock and height, and the side on which the circuit should accept. -/
abbrev Attempt (P : Shape) (S : ℕ) : Type :=
  Description (Challenge P.α P.s) 1 S × Game × Fin (P.T + 1) × Fin (P.R + 1) × Bool

/-- With the oracle `G`, the circuit has a signed difference above `1 / 2S` against the walk on the forest `x`. -/
def Wins (G : BitList → F2) (x : P.forest.Config) : P.Attempt S → Prop := fun (C, g, j, t, side) =>
  let accepts (side : Bool) : ℝ := (law (g.challenge (walk x) j t side)).pr fun a => C.eval G a 0 = 1
  g.IsPlayed P.R P.T j t ∧ 1 / (2 * S) < accepts side - accepts !side

/-- The forest has no collision, and no attempt of size `S` wins. -/
def DefeatsAll (S : ℕ) (G : BitList → F2) (x : P.forest.Config) : Prop :=
  CollisionFree x ∧ ∀ attempt : P.Attempt S, ¬Wins G x attempt

theorem DefeatsAll.hides (defeats : DefeatsAll S G x) : (walk x).Hides (onWords G).gates P.R P.T S (1 / (2 * S)) := by
  refine Game.hides fun g j t played D size => ?_
  obtain ⟨C, computes⟩ := Description.exists_eval (size.proj_comp (g := fun b (_ : Fin 1) => b) (by fun_prop))
  have loses (side : Bool) :=
    defeats.2 (C, g, ⟨j, Nat.lt_succ_of_le played.clock_mem.2⟩, ⟨t, Nat.lt_succ_of_le played.height_le⟩, side)
  simp only [Wins, computes, played, true_and, not_lt] at loses
  exact abs_sub_le_iff.2 ⟨loses true, loses false⟩

theorem card_attempt_le (fits : P.Withstands S) :
    Fintype.card (P.Attempt S) ≤ (2 * S + 2) ^ (9 * S + 1) * (4 * (S * (S * 2))) := by
  have : len (Challenge P.α P.s) = P.α + (P.s + P.s) := by simp
  have := P.le_w
  have := P.s_eq
  have := fits.short
  rw [Fintype.card_prod]
  refine Nat.mul_le_mul ((Description.card_le ..).trans (Nat.pow_le_pow_left (by omega) _)) ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, show Fintype.card Game = 4 from rfl]
  gcongr <;> omega

/-- Let the oracle `G x` be such that circuits of size `S` make `S` composite queries to the forest `x`. Then almost
every forest defeats them all. -/
theorem pr_not_defeatsAll_le : ∀ᶠ S : ℕ in atTop, ∀ P : Shape, P.Withstands S → ∀ G : P.forest.Config → BitList → F2,
    (∀ (C : Description (Challenge P.α P.s) 1 S) a,
      ByQueries answer (CutOff (Nat.log 2 S)) S fun x => C.eval (G x) a 0) →
    ((unif P.forest.Config).pr fun x => ¬DefeatsAll S (G x) x) ≤ 1 / S ^ 2 := by
  have total : ∀ᶠ S : ℕ in atTop, 1 / S ^ 16 * (1 / S ^ 16) +
      ((2 * S + 2) ^ (9 * S + 1) * (4 * (S * (S * 2))) : ℕ) * exp (-(2 * S ^ 2)) ≤ 1 / (S : ℝ) ^ 2 := by growth
  filter_upwards [one_distinguisher_fails, total, eventually_gt_atTop 0] with S fails total pos P fits G queries
  choose D few shallow computes using queries
  have collisions : ((unif P.forest.Config).pr fun x => ¬CollisionFree x) ≤ 1 / S ^ 16 * (1 / S ^ 16) := by
    refine (collisions_are_rare (P.sparse 0)).trans ?_
    rw [Nat.cast_zero, zero_add]
    gcongr <;> exact fits.wide
  have each : ∀ attempt : P.Attempt S,
      ((unif P.forest.Config).pr fun x => CollisionFree x ∧ Wins (G x) x attempt) ≤ exp (-(2 * S ^ 2)) := by
    rintro ⟨C, g, j, t, side⟩
    by_cases played : g.IsPlayed P.R P.T j t
    · simpa only [Wins, played, true_and, signedDifference, computes, pr_law] using
        fails P fits (fun a => ⟨D C a, few C a, shallow C a⟩) g j t side played
    · simp [Wins, played, exp_nonneg]
  refine (Law.pr_le_add _ fun x => ?_).trans <|
    (add_le_add collisions (Law.pr_exists_le_card_mul_const _ each)).trans (le_trans ?_ total)
  · rw [DefeatsAll]
    grind
  · gcongr
    exact card_attempt_le fits

end Shape

/-- **Almost every oracle defeats all circuits of size `S`.** They may also ask the forests of the other lengths, and
any function `H` that is fixed before the forests are drawn. -/
theorem Forests.all_circuits_fail (F : Forests) (H : BitList → F2) : ∀ᶠ S : ℕ in atTop, ∀ ℓ, (F.shape ℓ).Withstands S →
    F.measure.real {x | ¬Shape.DefeatsAll S (F.onStrings x H) (x ℓ)} ≤ 1 / S ^ 2 := by
  filter_upwards [Shape.pr_not_defeatsAll_le] with S rare ℓ fits
  have visible : ℓ < S + 1 := by linarith [F.long ℓ, (F.shape ℓ).s_eq, fits.short]
  refine uniformProduct_le_of_update visible (fun x y same => ?_) fun others => ?_
  · simp only [Shape.DefeatsAll, Shape.Wins, same ℓ visible, F.eval_congr same H, imp_self]
  · simpa only [update_self] using rare _ fits (fun x => F.onStrings (update others ℓ x) H)
      fun C a => (F.gates_to_queries_at ℓ others H C a).map (· 0)

end WalkingOut.Oracle
