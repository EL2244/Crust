import WalkingOut.Oracle.Eve.Parameters
import WalkingOut.Oracle.Forest.Advice

/-!
# One protocol is broken on almost every oracle (Section 10.5)

The advice lemma turns Eve's success on average into success on almost every oracle. Its process runs a session and then
Eve, and outputs the score. With `8 n⁵` runs and `η = 1 / 2n`, she fails with probability at most `e^(-n³)`. Below, `N`
is the bound `budget` on her queries.
-/

namespace WalkingOut.Oracle.Turns
open Cryptography Forest
open scoped Finset
variable {W : Forest} {Cn M : Type} {T : Turns W Cn M} {n : ℕ} {σ : ℝ}

/-- The `8 n⁵` runs reveal at most `N²` cells. -/
theorem OfSize.room (size : T.OfSize n) (large : 100 ≤ n) (clocks : W.T ≤ n) :
    8 * n ^ 5 * (T.count * n + budget n T.count) * (W.T + 1) ≤ budget n T.count ^ 2 := by
  have session : T.count * n ≤ budget n T.count :=
    calc T.count * n ≤ n ^ 2 * n := by gcongr; nlinarith [size.short]
      _ ≤ budget n T.count := pow_le_budget (d := 3) (by omega) size.nonempty
  calc _ ≤ 8 * n ^ 5 * (budget n T.count + budget n T.count) * (n + n) := by gcongr; omega
    _ = n ^ 6 * 32 * budget n T.count := by ring
    _ ≤ n ^ 6 * n * budget n T.count := by gcongr; omega
    _ ≤ budget n T.count * budget n T.count := Nat.mul_le_mul_right _ (pow_le_budget (d := 7) (by omega) size.nonempty)
    _ = _ := (sq _).symm

variable [Finite Cn] [Nonempty Cn]

variable (T n) in
/-- Some `N²` cells of `x`, given to Eve as advice, let her fall short of Alice by less than `1 / n`. -/
def IsBroken (x : W.Config) : Prop :=
  ∃ U, #U ≤ budget n T.count ^ 2 ∧ T.shortfall (T.attack n (U, patch U x W.blank)).eve (answer x) < 1 / n

/-- **One protocol is broken,** except with probability `e^(-n³)`, collisions aside. -/
theorem eve_for_most_oracles (large : 100 ≤ n) (size : T.OfSize n) (clocks : W.T ≤ n)
    (sparse : W.Sparse (budget n T.count ^ 2) σ) (long : σ ≤ 1 / budget n T.count ^ 4) :
    ((unif W.Config).pr fun x => CollisionFree x ∧ ¬T.IsBroken n x) ≤ Real.exp (-n ^ 3) := by
  have large' : (100 : ℝ) ≤ n := mod_cast large
  have many : (n : ℝ) ≤ budget n T.count := mod_cast (pow_one n).ge.trans (pow_le_budget (by omega) size.nonempty)
  have margin : 40 / n ^ 2 + 2 * (budget n T.count ^ 2 : ℕ) * σ + 1 / (2 * n) ≤ (1 / n : ℝ) :=
    calc _ ≤ 40 / n ^ 2 + 2 * (budget n T.count ^ 2 : ℕ) * (1 / budget n T.count ^ 4 : ℝ) + 1 / (2 * n) := by gcongr
      _ = 40 / n ^ 2 + 2 / (budget n T.count : ℝ) ^ 2 + 1 / (2 * n) := by push_cast; field_simp
      _ ≤ 40 / n ^ 2 + 2 / (n : ℝ) ^ 2 + 1 / (2 * n) := by gcongr
      _ ≤ 1 / n := by field_simp; linarith
  have advice := advice_of_redrawing (η := 1 / (2 * n)) sparse (unif (Bool → Cn))
    (fun advice => T.score (T.attack n advice).eve)
    (fun advice => hasQueries_score size.few (atMost_eve advice (by omega) size)) (fun _ => T.abs_score_le _)
    (fun _ x₀ few => eve_on_average (by omega) size sparse long few x₀) (by positivity) (size.room large clocks)
  refine le_trans (Law.pr_mono _ fun x => And.imp_right fun unbroken U few => ?_) (advice.trans_eq ?_)
  · exact margin.trans (not_lt.1 fun close => unbroken ⟨U, few, close⟩)
  · congr 1
    push_cast
    field_simp
    ring

end WalkingOut.Oracle.Turns
