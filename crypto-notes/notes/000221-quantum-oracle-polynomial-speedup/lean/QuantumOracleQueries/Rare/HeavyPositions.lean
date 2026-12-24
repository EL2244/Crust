import QuantumOracleQueries.Rare.Eve
import QuantumOracleQueries.Rare.Stopping

/-!
# The heavy positions run out

The attack divides its attention among the positions, and the shares add up to one. Since the real oracle is distributed like
a fake, reading a position removes, on average, exactly its weight from the share of the unread ones. So Eve cannot keep
finding heavy positions.
-/

noncomputable section
namespace QuantumOracleQueries

variable {X Y Out Out' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-! ## The view as a Markov chain -/

namespace ClassicalQueryAlgorithm
variable (B : ClassicalQueryAlgorithm X Y Out)

/-- One query to a random oracle, given the view so far. -/
def round (ρ : List (X × Y)) : Law (List (X × Y)) := (B.next ρ).bind fun i => (fake ρ).map fun H => ρ ++ [(i, H i)]

/-- A fake of a later view is, on average, a fake of the present one. -/
theorem steps_bind_fake (ρ : List (X × Y)) (j : ℕ) : ((Law.pure ρ).steps B.round j).bind fake = fake ρ := by
  have one (ρ : List (X × Y)) : (B.round ρ).bind fake = fake ρ := Law.ext' fun φ =>
    (Law.ex_congr _ fun i => (ex_fake_read ρ i fun _ => φ).symm).trans (Law.ex_const _ _)
  induction j with
  | zero => rfl
  | succ j ih => simpa only [Law.steps_succ, Law.bind_bind, one] using ih

/-- The joint distribution of the view and the real oracle: run the chain, and then draw a fake. -/
theorem ex_view_eq_steps (j : ℕ) (φ : List (X × Y) → (X → Y) → ℝ) :
    ((unif (X → Y)).ex fun H => (B.view H j).ex fun ρ => φ ρ H) =
      ((Law.pure []).steps B.round j).ex fun ρ => (fake ρ).ex (φ ρ) := by
  induction j generalizing φ with
  | zero => rfl
  | succ j ih =>
    refine (ih fun ρ H => (B.next ρ).ex fun i => φ (ρ ++ [(i, H i)]) H).trans (Law.ex_congr _ fun ρ => ?_)
    exact (Law.ex_comm ..).trans (Law.ex_congr _ fun i => ex_fake_read ρ i fun y => φ (ρ ++ [(i, y)]))

end ClassicalQueryAlgorithm

/-! ## The share of the unread positions -/

namespace Attack
variable (A : Attack X Y Out) (B : ClassicalQueryAlgorithm X Y Out')

/-- Some unread position has weight above `β`. -/
def HasHeavy (β : ℝ) (ρ : List (X × Y)) : Prop := ∃ i, β < A.weight ρ i

/-- The share of the attack's attention that goes to positions which have not been read. -/
def unreadShare (ρ : List (X × Y)) : ℝ := (A.fakeLook ρ).pr (· ∉ dom ρ)

/-- On average, a read lowers that share by the weight of the position. -/
theorem ex_round_unreadShare (ρ : List (X × Y)) :
    (B.round ρ).ex A.unreadShare = A.unreadShare ρ - (B.next ρ).ex (A.weight ρ) := by
  rw [← Law.ex_const (B.next ρ) (A.unreadShare ρ), ← Law.ex_sub]
  refine (B.next ρ).ex_congr fun i => ?_
  have after (y : Y) : A.unreadShare (ρ ++ [(i, y)]) = (A.fakeLook (ρ ++ [(i, y)])).pr fun j => j ∉ dom ρ ∧ j ≠ i :=
    Law.pr_congr _ fun j => by simp [and_comm]
  have weight : A.weight ρ i = (A.fakeLook ρ).pr fun j => j ∉ dom ρ ∧ j = i := by
    unfold Attack.weight
    split_ifs with hi
    exacts [(Law.pr_eq_zero _ fun j h => h.1 (h.2 ▸ hi)).symm, Law.pr_congr _ fun j => ⟨fun h => ⟨h ▸ hi, h⟩, And.right⟩]
  calc ((fake ρ).ex fun H => A.unreadShare (ρ ++ [(i, H i)]))
      = (A.fakeLook ρ).pr fun j => j ∉ dom ρ ∧ j ≠ i := by
        simp only [after]
        exact (ex_fake_read ρ i fun _ H => (A.look H).pr fun j => j ∉ dom ρ ∧ j ≠ i).symm
    _ = A.unreadShare ρ - A.weight ρ i := by
        rw [weight, unreadShare, ← Law.pr_and_add_pr_and_not _ (· ∉ dom ρ) (· = i), add_sub_cancel_left]

/-- **The heavy positions run out.** With the threshold `β = 1 / N`, the chance that a heavy position exists in each of
`4 k / β` rounds is at most `2⁻ᵏ`. -/
theorem heavy_positions_run_out {N : ℕ} (hN : 0 < N) (finds : ∀ ρ, FindsHeavy (1 / N) (A.weight ρ) (B.next ρ)) (k : ℕ)
    (ρ : List (X × Y)) : staysBusy B.round (A.HasHeavy (1 / N)) (k * (4 * N)) ρ ≤ 1 / 2 ^ k := by
  refine staysBusy_mul_le (fun ρ => ?_) k ρ
  have markov := staysBusy_le_budget (step := B.round) (busy := A.HasHeavy (1 / N)) (budget := A.unreadShare)
    (δ := 1 / N / 2) (by positivity) (fun _ => Law.pr_nonneg _ _)
    (fun ρ heavy => (A.ex_round_unreadShare B ρ).trans_le (sub_le_sub_left (finds ρ heavy) _)) (4 * N) ρ
  have positive : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show ((4 * N : ℕ) : ℝ) * (1 / N / 2) = 2 by push_cast; field_simp; norm_num] at markov
  linarith [show A.unreadShare ρ ≤ 1 from Law.pr_le_one _ _]

end Attack
end QuantumOracleQueries
