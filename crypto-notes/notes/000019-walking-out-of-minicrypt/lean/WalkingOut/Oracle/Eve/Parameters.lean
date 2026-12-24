import WalkingOut.Oracle.Eve.OnAverage

/-!
# Eve's parameters (Section 10.5)

They are chosen backwards from the end. A stage must guard against the queries of the next turn and the next stage, so
with each turn further from the end her threshold falls, and her number of probes rises, by a polynomial factor. The
paper defines both by a recursion. We round them to powers of `n`, with the factor `n^12` for each turn.
-/

noncomputable section
namespace WalkingOut.Oracle
open Cryptography Forest Ideal
open scoped Finset

/-- The bound `N` on the number of composite queries, against `E` turns of `n` queries each. -/
def budget (n E : ℕ) : ℕ := n ^ (12 * E)

/-- The number `γ` of bits by which Eve's cut-off falls with each turn. A given path crosses this gap with probability
about `1 / N²`. -/
def gap (n E : ℕ) : ℕ := Nat.log 2 (budget n E ^ 2)

theorem pow_le_budget {n E d : ℕ} (pos : 1 ≤ n) (nonempty : 1 ≤ E) (le : d ≤ 12 := by omega) : n ^ d ≤ budget n E :=
  Nat.pow_le_pow_right pos (by omega)

/-- The two terms of Eve's loss that come from drops and from repeated labels. -/
theorem drops_and_repeats_le {N u : ℕ} {σ : ℝ} (pos : 1 ≤ N) (few : u ≤ N ^ 2) (nonneg : 0 ≤ σ) (long : σ ≤ 1 / N ^ 4) :
    2 * N / 2 ^ Nat.log 2 (N ^ 2) + (N + 1) * (4 * N + 2 * u) * σ ≤ 16 / N := by
  have wide : (N : ℝ) ^ 2 ≤ 2 ^ Nat.log 2 (N ^ 2) * 2 := mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le
  rify at pos few
  calc _ ≤ 2 * N / (N ^ 2 / 2) + 2 * N * (6 * N ^ 2) * (1 / N ^ 4 : ℝ) := by
        gcongr _ / ?_ + ?_ * ?_ * ?_ <;> nlinarith
    _ = 16 / N := by field_simp; ring

namespace Turns
variable {W : Forest} {Cn M : Type} (T : Turns W Cn M) (n : ℕ) (advice : Finset W.Cell × W.Config)

/-- The turns are those of a protocol of size `n`: there are at most `n + 2` of them, and each makes at most `n` queries
with cut-off `log n`. -/
structure OfSize : Prop where
  nonempty : 1 ≤ T.count
  short : T.count ≤ n + 2
  few : T.AtMost n
  shallow : T.Within (Nat.log 2 n)

/-- **Eve's parameters.** With `i` turns to go, her threshold is `n^(-12 i)`, she has made `n^(12 i + 6)` probes to
reach it, and her cut-off lies `i` gaps above that of the parties. Her advice is a set of cells with their values. -/
def attack : Attack W Cn M where
  toTurns := T
  U := advice.1
  x₀ := advice.2
  cutOff e := Nat.log 2 n + (T.count - e) * gap n T.count
  ε e := 1 / n ^ (12 * (T.count - e))
  probes e := n ^ (12 * (T.count - (e + 1)) + 6)

variable {T n}

/-- A turn and its stage make at most three times as many queries as there are probes. -/
theorem epoch_le (e : ℕ) : n + 2 * (T.attack n advice).probes e ≤ 3 * n ^ (12 * (T.count - (e + 1)) + 6) := by
  have : n ≤ n ^ (12 * (T.count - (e + 1)) + 6) := Nat.le_self_pow (by omega) n
  simp only [attack]
  omega

/-- With these parameters, each stage fails with probability at most `1 / n³`. -/
theorem attack_thorough (large : 4 ≤ n) (short : T.count ≤ n + 2) : (T.attack n advice).Thorough n (1 / n ^ 3) :=
  have large' : (4 : ℝ) ≤ n := mod_cast large
  { pos e := by simp only [attack]; positivity
    δ_pos := by positivity
    rises e e' le := by simp only [attack]; gcongr; linarith
    enough e (lt : e < T.count) :=
      calc (2 * n * (e + 1) : ℝ) < n * n * n := by
            have : 2 * (e + 1) < n * n := by nlinarith
            exact_mod_cast (by nlinarith : 2 * n * (e + 1) < n * n * n)
        _ = _ := by simp only [attack, pow_add]; push_cast; field_simp
    small e (lt : e < T.count) :=
      calc _ ≤ 3 * n ^ (12 * (T.count - (e + 1)) + 6) * (2 * (1 / n ^ (12 * (T.count - e)) : ℝ)) :=
            mul_le_mul_of_nonneg_right (mod_cast epoch_le advice e) (by positivity)
        _ = 6 / n ^ 3 * (1 / n ^ 3) := by
            rw [show T.count - e = T.count - (e + 1) + 1 by omega]
            field_simp
            ring
        _ ≤ 1 / n ^ 3 := mul_le_of_le_one_left (by positivity) <|
            calc (6 / n ^ 3 : ℝ) ≤ 6 / 4 ^ 3 := by gcongr
              _ ≤ 1 := by norm_num }

theorem totalQueries_attack_le (large : 4 ≤ n) (size : T.OfSize n) :
    (T.attack n advice).totalQueries n ≤ budget n T.count := by
  have := size.nonempty
  have := size.short
  calc _ ≤ ∑ _e ∈ Finset.range T.count, 3 * n ^ (12 * (T.count - 1) + 6) :=
        Finset.sum_le_sum fun e _ => (epoch_le advice e).trans (by gcongr <;> omega)
    _ = T.count * (3 * n ^ (12 * (T.count - 1) + 6)) := by simp
    _ ≤ n ^ 2 * (n ^ 1 * n ^ (12 * (T.count - 1) + 6)) := by gcongr <;> nlinarith
    _ ≤ budget n T.count := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)

variable [Finite Cn] [Nonempty Cn]

theorem atMost_eve (large : 4 ≤ n) (size : T.OfSize n) (sent : List M) :
    ((T.attack n advice).eve sent).AtMost (budget n T.count) :=
  ((T.attack n advice).atMost_eve n sent).mono (totalQueries_attack_le advice large size)

theorem within_eve (sent : List M) :
    ((T.attack n advice).eve sent).Within (CutOff (Nat.log 2 n + T.count * gap n T.count)) :=
  (T.attack n advice).within_eve (fun e => by simp only [attack]; gcongr; omega) sent

/-- **On average over the oracle, Eve falls short of Alice by `O(1 / n²)`,** whatever the values of `N²` given cells
are, provided that the forest is sparse with total weight at most `1 / N⁴`. -/
theorem eve_on_average {σ : ℝ} (large : 4 ≤ n) (size : T.OfSize n) (sparse : W.Sparse (budget n T.count ^ 2) σ)
    (long : σ ≤ 1 / budget n T.count ^ 4) {U : Finset W.Cell} (few : #U ≤ budget n T.count ^ 2) (x₀ : W.Config) :
    ((unif W.Config).ex fun y => T.shortfall (T.attack n (U, x₀)).eve (answer (patch U x₀ y))) ≤ 40 / n ^ 2 := by
  have many : n ^ 2 ≤ budget n T.count := pow_le_budget (by omega) size.nonempty
  have pos : 1 ≤ budget n T.count := pow_le_budget (d := 0) (by omega) size.nonempty
  have short : (T.count : ℝ) ≤ 2 * n := mod_cast size.short.trans (by omega)
  refine ((T.attack n (U, x₀)).eve_predicts sparse (Nat.pow_pos pos) size.few size.shallow
    (attack_thorough _ large size.short) (totalQueries_attack_le _ large size) fun _ => rfl).trans ?_
  calc _ ≤ 2 * (2 * T.count * (1 / n ^ 3) + 16 / budget n T.count : ℝ) := by
        gcongr 2 * (_ + ?_)
        exact drops_and_repeats_le pos few sparse.nonneg long
    _ ≤ 2 * (2 * (2 * n) * (1 / n ^ 3) + 16 / n ^ 2) := by gcongr; exact_mod_cast many
    _ = 40 / n ^ 2 := by field_simp; ring

end Turns
end WalkingOut.Oracle
