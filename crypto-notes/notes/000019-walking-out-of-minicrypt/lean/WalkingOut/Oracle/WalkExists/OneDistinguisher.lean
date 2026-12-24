import WalkingOut.Oracle.Construction.Sparse
import WalkingOut.Oracle.Forest.Advice
import WalkingOut.Oracle.WalkExists.OnAverage
import Shared.LinearAlgebra.GrowthTactic

/-!
# One distinguisher fails on almost every oracle (Section 10.4)

We apply Lemma 10.4 to the process that plays both sides of a game, and scores the difference of the two answers.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Filter Forest Real
open scoped Finset

namespace Forest
variable {W : Forest} {A Ξ : Type} [Finite Ξ] [Nonempty Ξ] {B M S k θ : ℕ} {β σ η : ℝ}

/-- How much more often `D` accepts the challenge of one side than that of the other, in the configuration `x`. -/
def signedDifference (D : A → W.Test S θ) (challenge : W.Config → Bool → Ξ → A) (side : Bool) (x : W.Config) : ℝ :=
  let accepts (side : Bool) : ℝ := (unif Ξ).pr fun ξ => (D (challenge x side ξ)).algorithm.run (answer x) = 1
  accepts side - accepts !side

/-- If the two sides look alike on average for every restriction, then they do for almost every configuration. -/
theorem pr_large_difference_le (sparse : W.Sparse B σ) (D : A → W.Test S θ) {challenge : W.Config → Bool → Ξ → A}
    (side : Bool) (cheap : ∀ side ξ, ByQueries answer (CutOff θ) k (challenge · side ξ))
    (alike : ∀ U x₀, #U ≤ B →
      Alike (outside U x₀) S θ β (fun x => law (challenge x true)) fun x => law (challenge x false))
    (nonneg : 0 ≤ η) (room : M * (2 * (k + S)) * (W.T + 1) ≤ B) :
    ((unif W.Config).pr fun x => CollisionFree x ∧ β + 2 * B * σ + η ≤ signedDifference D challenge side x) ≤
      exp (-(M * η ^ 2 / 2)) := by
  have both_sides (ξ : Ξ) : ByQueries answer (CutOff θ) (2 * (k + S))
      fun x i => (D (challenge x (![side, !side] i) ξ)).algorithm.run (answer x) :=
    .pi fun i => (cheap _ ξ).bind (g := fun a x => (D a).algorithm.run (answer x))
      fun x => ⟨_, (D _).few, (D _).shallow, fun _ => rfl⟩
  choose process few _ computes using both_sides
  let score (answers : Fin 2 → F2) : ℝ := (if answers 0 = 1 then 1 else 0) - if answers 1 = 1 then 1 else 0
  have bounded (answers) : |score answers| ≤ 1 := by unfold score; split_ifs <;> norm_num
  have mean (x : W.Config) :
      ((unif Ξ).ex fun ξ => score ((process ξ).run (answer x))) = signedDifference D challenge side x := by
    simp only [score, computes, signedDifference, Law.ex_sub, Law.pr_eq]
    rfl
  have average (U x₀) (small : #U ≤ B) : (outside U x₀).ex (signedDifference D challenge side) ≤ β := by
    have close := abs_sub_le_iff.1 (alike U x₀ small D (· = 1))
    cases side
    exacts [(Law.ex_sub ..).trans_le close.2, (Law.ex_sub ..).trans_le close.1]
  have tail := advice_of_redrawing sparse (unif Ξ) (fun _ ξ O => score ((process ξ).run O))
    (fun _ ξ => (few ξ).hasQueries.map score) (fun _ _ _ => bounded _)
    (fun U x₀ small => (Law.ex_congr _ fun _ => mean _).trans_le (average U x₀ small)) nonneg room
  exact (Law.pr_mono _ fun x => And.imp_right fun large _ _ => large.trans (mean x).ge).trans tail

end Forest

namespace Shape
variable {P : Shape} {S : ℕ}

/-- The coins are too long to guess, and the staircase too deep to descend by luck, for circuits of size `S`. The
strings are short in comparison. -/
structure Withstands (P : Shape) (S : ℕ) : Prop where
  coins : S ^ 8 ≤ 2 ^ P.κ
  deep : S ^ 8 ≤ 2 ^ (P.α * (P.R - 1))
  short : 3 * P.s ≤ S

theorem Withstands.wide (fits : P.Withstands S) : (S : ℝ) ^ 16 ≤ 2 ^ P.w := mod_cast
  calc S ^ 16 = (S ^ 8) ^ 2 := by ring
    _ ≤ (2 ^ P.κ) ^ 2 := Nat.pow_le_pow_left fits.coins 2
    _ ≤ 2 ^ P.w := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by have := P.le_w; omega)

/-- With restrictions of `B = 192 S⁶` cells, the average advantage and the cost of passing to `P_ρ` are together at most
`1 / 4S`. -/
theorem averageBound_le : ∀ᶠ S : ℕ in atTop, ∀ P : Shape, P.Withstands S → ∀ B, B = 192 * S ^ 6 →
    P.averageBound B S (Nat.log 2 S) (2 / 2 ^ P.w) + 2 * B * ((B + 1) / 2 ^ P.w) ≤ 1 / (4 * S) := by
  have powers : ∀ᶠ S : ℕ in atTop, 3 * ((192 * S ^ 6 + S) / S ^ 8) + 2 * (S * (S / S ^ 8)) +
      2 * ((3 * (192 * S ^ 6) + 1 + 2 / S ^ 16) * (2 / S ^ 16)) + 2 * (192 * S ^ 6) * ((192 * S ^ 6 + 1) / S ^ 16) ≤
      1 / (4 * S : ℝ) := by growth
  filter_upwards [powers, eventually_gt_atTop 0] with S powers pos P fits B size
  have coins : (S : ℝ) ^ 8 ≤ 2 ^ P.κ := mod_cast fits.coins
  have deep : (S : ℝ) ^ 8 ≤ 2 ^ (P.α * (P.R - 1)) := mod_cast fits.deep
  have cutoff : (2 : ℝ) ^ Nat.log 2 S ≤ S := mod_cast Nat.pow_log_le_self 2 pos.ne'
  have wide := fits.wide
  refine le_trans ?_ powers
  push_cast [averageBound, guessing, dropping, colliding, size]
  gcongr

/-- **One distinguisher fails.** Collisions aside, a distinguisher with `S` queries has a signed difference above
`1 / 2S` on only a fraction `e^(-2S²)` of the configurations. As in the paper, the process is run `M = 64 S⁴` times. -/
theorem one_distinguisher_fails : ∀ᶠ S : ℕ in atTop, ∀ P : Shape, P.Withstands S →
    ∀ (D : Challenge P.α P.s → P.forest.Test S (Nat.log 2 S)) (g : Game) (j t : ℕ) (side : Bool),
    g.IsPlayed P.R P.T j t → ((unif P.forest.Config).pr fun x => CollisionFree x ∧
      1 / (2 * S) < signedDifference D (fun x => g.challenge (walk x) j t) side x) ≤ exp (-(2 * S ^ 2)) := by
  filter_upwards [averageBound_le, eventually_ge_atTop 4] with S small large P fits D g j t side played
  have clocks : P.T + 1 ≤ S := by have := fits.short; have := P.le_w; rw [s_eq] at *; omega
  have room : 64 * S ^ 4 * (2 * (2 + S)) * (P.T + 1) ≤ 192 * S ^ 6 :=
    calc _ ≤ 64 * S ^ 4 * (3 * S) * S := by gcongr _ * ?_ * ?_ <;> omega
      _ = 192 * S ^ 6 := by ring
  have tail := pr_large_difference_le (η := 1 / (4 * S)) (P.sparse _) D side
    (Game.byQueries_challenge played.height_le) (fun U x₀ few => average_advantage_le (P.sparse 1) few played)
    (by positivity) room
  refine ((Law.pr_mono _ fun x => And.imp_right fun wins => le_trans ?_ wins.le).trans tail).trans_eq ?_
  · rw [Nat.cast_one, one_add_one_eq_two]
    exact (add_le_add (small P fits _ rfl) le_rfl).trans_eq (by ring)
  · congr 2
    push_cast
    field_simp
    ring

end Shape
end WalkingOut.Oracle
