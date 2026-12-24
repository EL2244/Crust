import Shared.Probability.Basic

/-!
# Tables of probabilities, for the kernel

A distribution on the natural numbers is approximated from below by a list of its first probabilities, which are
multiplied by `scale` and rounded down. Such a list gives a lower bound on the mean of any nonnegative function.
-/

namespace EarlyWarning.Failure

def scale : ℕ := 2 ^ 60

/-- The sum of the entries of a list, weighted by `ψ d`, `ψ (d + 1)`, and so on. -/
def weigh (ψ : ℕ → ℕ) : (d : ℕ) → List ℕ → ℕ
  | _, [] => 0
  | d, x :: table => x * ψ d + weigh ψ (d + 1) table

/-- The list approximates `μ` from below. -/
def Below (table : List ℕ) (μ : Law ℕ) : Prop := ∀ ψ : ℕ → ℕ, (weigh ψ 0 table : ℝ) ≤ scale * μ.ex fun d => ψ d

def lowerMean (table : List ℕ) (ψ : ℕ → ℕ) : ℕ := weigh ψ 0 table / scale

theorem Below.lowerMean_map_le {α : Type} {table : List ℕ} {μ : Law α} {X : α → ℕ} (h : Below table (μ.map X)) {ψ : ℕ → ℕ}
    {φ : α → ℝ} (le : ∀ a ∈ μ.support, (ψ (X a) : ℝ) ≤ φ a) : (lowerMean table ψ : ℝ) ≤ μ.ex φ := by
  have pos : (0 : ℝ) < scale := Nat.cast_pos.2 (Nat.two_pow_pos 60)
  exact Nat.cast_div_le.trans (((div_le_iff₀' pos).2 (h ψ)).trans (μ.ex_mono_support le))

theorem Below.lowerMean_le {table : List ℕ} {μ : Law ℕ} (h : Below table μ) {ψ : ℕ → ℕ} {φ : ℕ → ℝ}
    (le : ∀ d ∈ μ.support, (ψ d : ℝ) ≤ φ d) : (lowerMean table ψ : ℝ) ≤ μ.ex φ := Below.lowerMean_map_le (X := id) h le

/-- A list of lower bounds on the probabilities. -/
theorem below_of_le_mass {μ : Law ℕ} {lower : ℕ → ℕ} (le : ∀ d, (lower d : ℝ) ≤ scale * μ.mass d) (length : ℕ) :
    Below ((List.range' 0 length).map lower) μ := fun ψ => by
  have (d : ℕ) : (weigh ψ d ((List.range' d length).map lower) : ℝ) ≤ scale * μ.ex fun x => if d ≤ x then (ψ x : ℝ) else 0 := by
    induction length generalizing d with
    | zero => simpa [weigh] using mul_nonneg (Nat.cast_nonneg scale) (μ.ex_nonneg _ fun x => by split_ifs <;> simp)
    | succ length ih =>
      have split (x : ℕ) : (if d ≤ x then (ψ x : ℝ) else 0) =
          (if x = d then 1 else 0) * ψ d + if d + 1 ≤ x then (ψ x : ℝ) else 0 := by
        split_ifs <;> first | omega | simp [*]
      rw [μ.ex_congr split, Law.ex_add, Law.ex_mul_const, ← Law.pr_eq, mul_add, ← mul_assoc,
        List.range'_succ, List.map_cons, weigh]
      push_cast
      exact add_le_add (mul_le_mul_of_nonneg_right (le d) (Nat.cast_nonneg _)) (ih _)
  simpa using this 0

/-! ## Counters that go up by zero, one or two -/

/-- The numbers of ways for a counter to go up by zero, one and two. -/
structure Odds where
  (zero one two : ℕ)

/-- The sum of `ψ` over the ways to go on from `d`. -/
def Odds.next (odds : Odds) (ψ : ℕ → ℕ) (d : ℕ) : ℕ := odds.zero * ψ d + odds.one * ψ (d + 1) + odds.two * ψ (d + 2)

/-- The table after one more step, from the value `d` on. There are `total` ways to take a step. The carries `a` and `b`
are what arrives at `d` and `d + 1` from smaller values. -/
def advance (odds : ℕ → Odds) (total : ℕ) : (d a b : ℕ) → List ℕ → List ℕ
  | _, _, _, [] => []
  | d, a, b, x :: table =>
    (a + x * (odds d).zero) / total :: advance odds total (d + 1) (b + x * (odds d).one) (x * (odds d).two) table

theorem weigh_advance_le (odds : ℕ → Odds) (total : ℕ) (ψ : ℕ → ℕ) (d a b : ℕ) (table : List ℕ) :
    total * weigh ψ d (advance odds total d a b table) ≤
      a * ψ d + b * ψ (d + 1) + weigh (fun d => (odds d).next ψ d) d table := by
  induction table generalizing d a b with
  | nil => simp [advance, weigh]
  | cons x table ih =>
    rw [advance, weigh, weigh, mul_add, ← mul_assoc]
    refine (add_le_add (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) (ih _ _ _)).trans_eq ?_
    generalize weigh _ (d + 1) table = rest
    rw [Odds.next]
    ring

/-- The probabilities of the values up to `top` after `v` steps, for a counter that starts at zero. The odds depend on
the time and the value. -/
def counterTable (odds : ℕ → ℕ → Odds) (total top : ℕ) : (v : ℕ) → List ℕ
  | 0 => scale :: List.replicate top 0
  | v + 1 => advance (odds v) total 0 0 0 (counterTable odds total top v)

theorem below_counterTable {odds : ℕ → ℕ → Odds} {total : ℕ} (pos : 0 < total) (μ : ℕ → Law ℕ) (start : μ 0 = .pure 0)
    (step : ∀ v (ψ : ℕ → ℕ), total * ((μ (v + 1)).ex fun d => ψ d) = (μ v).ex fun d => (odds v d).next ψ d) (top v : ℕ) :
    Below (counterTable odds total top v) (μ v) := by
  induction v with
  | zero =>
    intro ψ
    have (d : ℕ) : weigh ψ d (List.replicate top 0) = 0 := by
      induction top generalizing d <;> simp [List.replicate_succ, weigh, *]
    simp [counterTable, weigh, this, start]
  | succ v ih =>
    refine fun ψ => le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 pos)
    rw [mul_left_comm, step, ← Nat.cast_mul]
    exact le_trans (Nat.cast_le.2 (by simpa [counterTable] using weigh_advance_le (odds v) total ψ 0 0 0 _)) (ih _)

end EarlyWarning.Failure
