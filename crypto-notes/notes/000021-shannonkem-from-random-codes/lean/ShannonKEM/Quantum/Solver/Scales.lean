import ShannonKEM.Quantum.Solver.Moves
import ShannonKEM.Quantum.Solver.OneScale
/-!
# One step, at several scales

A test may react a little to every syndrome, or strongly to a few. Large batches are the cheap way to find
a small reaction. But they are wasted on a strong one, which a few runs would show, and for which the solver
should rather try many selections. So we cut the reaction into layers, and bound each layer by a solver with
its own size of batch. The top layer is left to single runs.

The lowest layer gives the main term `k θ`, with `k` close to 1. All others are of order `θ²`.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Real
variable {Φ : Type} {μ : Law Φ} {p : Φ → ℝ} {a s θ u : ℝ}

/-- The mean of the part of the reaction that lies above `τ`. -/
def above (a : ℝ) (μ : Law Φ) (p : Φ → ℝ) (τ : ℝ) : ℝ := μ.ex fun φ => max (p φ - a - τ) 0

theorem above_le (τ x : ℝ) :
    above a μ p τ ≤ μ.ex (fun φ => max (min (p φ - a) x - τ) 0) + above a μ p x := by
  rw [above, above, ← Law.ex_add]
  refine μ.ex_mono fun φ => max_le ?_ (add_nonneg (le_max_right ..) (le_max_right ..))
  have := le_max_left (min (p φ - a) x - τ) 0
  rcases le_total (p φ - a) x with h | h
  · linarith [min_eq_left h, le_max_right (p φ - a - x) 0]
  · linarith [min_eq_right h, le_max_left (p φ - a - x) 0]

/-- A layer that starts at `A` times a bound `s` on the standard deviation. If `s` is too small for the
solver, the layer is empty. -/
theorem RisesLittle.layer {batch : ℕ} (h : RisesLittle u batch a μ p) (p1 : ∀ φ, p φ ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (u0 : 0 ≤ u) (hs : 0 ≤ s ∧ a * (1 - a) ≤ s ^ 2) {A x η waste : ℝ} (A0 : 0 < A)
    (visible : 3 * u ≤ A ^ 2) (cases : 1 - a ≤ s ^ 2 ∨ A ≤ s) (η0 : 0 ≤ η) (waste0 : 0 ≤ waste)
    (trade : (batch - 1) * x ≤ η * waste) : μ.ex (fun φ => max (min (p φ - a) x - A * s) 0) ≤
      u * (1 + η) * (s / A + 2 * (1 - a) + 2 * waste) := by
  obtain ⟨⟨a0, a1⟩, s0, variance⟩ := And.intro ha hs
  have rest := sub_nonneg.2 a1
  rcases le_or_gt A s with large | small
  · have τ0 := mul_pos A0 (A0.trans_le large)
    refine (h _ x η waste τ0 ?_ η0 waste0 trade).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · have : a * (1 - a) + 2 * (1 - a) * (A * s) ≤ 3 * s ^ 2 := by
        linarith [mul_nonneg a0 τ0.le, mul_le_mul_of_nonneg_right large s0]
      linarith [mul_le_mul_of_nonneg_left this u0, mul_le_mul_of_nonneg_right visible (sq_nonneg s)]
    · have : a * (1 - a) / (A * s) ≤ s / A := by
        rw [div_le_div_iff₀ τ0 A0]
        linarith [mul_le_mul_of_nonneg_right variance A0.le]
      linarith
  · refine le_trans (μ.ex_le_const fun φ => max_le ?_ le_rfl) (by positivity)
    linarith [min_le_left (p φ - a) x, p1 φ, cases.resolve_right small.not_ge,
      mul_le_mul_of_nonneg_right small.le s0]

/-! ## The upper layers -/

/-- Each layer starts at `start` standard deviations, and its solver pays `cost` for a run. -/
inductive Ladder
  | single (cost start : ℚ)
  | batch (ω : ℕ) (cost start η : ℚ) (next : Ladder)

namespace Ladder

def start : Ladder → ℚ
  | single _ start | batch _ _ start _ _ => start

/-- Where the last layer starts. -/
def top : Ladder → ℚ
  | single _ start => start
  | batch _ _ _ _ next => next.top

def scales : Ladder → List (ℕ × ℚ)
  | single cost _ => [(0, cost)]
  | batch ω cost _ _ next => (ω, cost) :: next.scales

/-- All layers together hold at most `θ² (slope s + rest (1 - a))`. -/
def slope : Ladder → ℚ
  | single cost start => cost / start
  | batch ω cost start η next => cost * (1 + η) * (1 / start + 2 * (2 ^ ω * next.start / η)) + next.slope

def rest : Ladder → ℚ
  | single cost _ => 2 * cost
  | batch _ cost _ η next => 2 * cost * (1 + η) + next.rest

/-- The layers ascend, and each solver can resolve its own if `θ ≤ most`. -/
def suits (most : ℚ) : Ladder → Bool
  | single cost start => 1 ≤ cost ∧ 0 < start ∧ 3 * cost * most ^ 2 ≤ start ^ 2
  | batch _ cost start η next => (1 ≤ cost ∧ 0 < start ∧ 3 * cost * most ^ 2 ≤ start ^ 2) ∧
    0 < η ∧ start ≤ next.start ∧ start ≤ next.top ∧ next.suits most

theorem above_le {most : ℚ} (l : Ladder) (suits : l.suits most) (small : θ ^ 2 ≤ most ^ 2)
    (little : ∀ c ∈ l.scales, RisesLittle (c.2 * θ ^ 2) (2 ^ c.1) a μ p) (p1 : ∀ φ, p φ ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hs : 0 ≤ s ∧ a * (1 - a) ≤ s ^ 2) (cases : 1 - a ≤ s ^ 2 ∨ l.top ≤ s) :
    above a μ p (l.start * s) ≤ θ ^ 2 * (l.slope * s + l.rest * (1 - a)) := by
  have real {cost start : ℚ} (h : 1 ≤ cost ∧ 0 < start ∧ 3 * cost * most ^ 2 ≤ start ^ 2) :
      0 ≤ cost * θ ^ 2 ∧ (0 : ℝ) < start ∧ 3 * (cost * θ ^ 2) ≤ start ^ 2 := by
    have cost0 : (0 : ℝ) ≤ cost := Rat.cast_nonneg.2 (zero_le_one.trans h.1)
    have visible := (Rat.cast_le (K := ℝ)).2 h.2.2
    push_cast at visible
    exact ⟨by positivity, Rat.cast_pos.2 h.2.1, by linarith [mul_le_mul_of_nonneg_left small cost0]⟩
  induction l with
  | single cost start =>
    obtain ⟨u0, A0, visible⟩ := real (of_decide_eq_true suits)
    have layer := (little (0, cost) (.head _)).layer (x := 1) p1 ha u0 hs A0 visible cases le_rfl le_rfl
      (by simp)
    have empty : above a μ p 1 ≤ 0 := μ.ex_le_const fun φ => max_le (by linarith [p1 φ, ha.1]) le_rfl
    refine (Solver.above_le _ 1).trans ((add_le_add layer empty).trans_eq ?_)
    simp only [slope, rest]
    push_cast
    ring
  | batch ω cost start η next ih =>
    obtain ⟨own, η0, ascends, below, later⟩ := of_decide_eq_true suits
    obtain ⟨u0, A0, visible⟩ := real own
    replace η0 : (0 : ℝ) < η := Rat.cast_pos.2 η0
    have x0 : (0 : ℝ) ≤ next.start * s := mul_nonneg (A0.le.trans (Rat.cast_le.2 ascends)) hs.1
    have layer := (little (ω, cost) (.head _)).layer (x := next.start * s)
      (waste := 2 ^ ω * (next.start * s) / η) p1 ha u0 hs A0 visible
      (cases.imp_right (Rat.cast_le.2 below).trans) η0.le (by positivity)
      (by rw [mul_div_cancel₀ _ η0.ne']; push_cast; linarith)
    refine (Solver.above_le _ _).trans
      ((add_le_add layer (ih later (fun c h => little c (.tail _ h)) cases)).trans_eq ?_)
    simp only [slope, rest]
    push_cast
    ring

end Ladder

/-! ## All layers -/

/-- The lowest layer has batches of `2^ω`, at cost 1, and starts at `k θ` standard deviations. -/
structure Layers where
  ω : ℕ
  k : ℚ
  upper : Ladder

namespace Layers
variable (l : Layers)

def scales : List (ℕ × ℚ) := (l.ω, 1) :: l.upper.scales

def slope : ℚ := l.k ^ 2 * (2 * (2 ^ l.ω * l.upper.start / (l.k ^ 2 - 1))) + l.upper.slope

def rest : ℚ := 2 * l.k ^ 2 + l.upper.rest

/-- A step has the size `k θ + K θ²`, ... -/
def K : ℚ := l.slope / 2 + l.rest + 2

/-- ... and a rise has the second term `e θ²`. -/
def e : ℚ := l.slope * l.upper.top + l.rest + 2

abbrev Suit (most : ℚ) : Prop :=
  1 < l.k ∧ l.upper.suits most ∧
    0 ≤ l.upper.start ∧ 0 ≤ l.upper.top ∧ 2 * l.upper.top ≤ 1 ∧ 0 ≤ l.slope ∧ 0 ≤ l.rest

variable {l} {most : ℚ} (suit : l.Suit most) (θ0 : 0 < θ) (small : θ ^ 2 ≤ most ^ 2)
include suit θ0 small

theorem rise_le (little : ∀ c ∈ l.scales, RisesLittle (c.2 * θ ^ 2) (2 ^ c.1) a μ p)
    (p1 : ∀ φ, p φ ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ ∧ a * (1 - a) ≤ σ ^ 2) (hs : σ ≤ s)
    (cases : 1 - a ≤ s ^ 2 ∨ l.upper.top ≤ s) : μ.ex (fun φ => max (p φ - a) 0) ≤
      2 * l.k * θ * σ + θ ^ 2 * (2 + l.slope * s + l.rest * (1 - a)) := by
  obtain ⟨k1, suits, start0, -⟩ := suit
  obtain ⟨σ0, variance⟩ := hσ
  replace k1 : (1 : ℝ) < l.k := by exact_mod_cast k1
  have k0 : (0 : ℝ) < l.k := by linarith
  have η0 : (0 : ℝ) < l.k ^ 2 - 1 := by nlinarith only [k1]
  have x0 : (0 : ℝ) ≤ l.upper.start * s := mul_nonneg (Rat.cast_nonneg.2 start0) (σ0.trans hs)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = l.k * θ * σ + 2 * θ ^ 2 := ⟨_, rfl⟩
  have first : 0 ≤ l.k * θ * σ := by positivity
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have main : θ ^ 2 * l.k ^ 2 * (a * (1 - a)) ≤ l.k * θ * σ * τ := by
    rw [hτ]
    linarith [mul_le_mul_of_nonneg_left variance (sq_nonneg (θ * l.k)), mul_nonneg first (sq_nonneg θ)]
  have lowest := little _ (.head _) τ (l.upper.start * s) (l.k ^ 2 - 1)
    (2 ^ l.ω * (l.upper.start * s) / (l.k ^ 2 - 1)) τ0
    (by
      have : τ ^ 2 = (l.k * θ * σ + 2 * θ ^ 2) * τ := by rw [← hτ, sq]
      rw [Rat.cast_one]
      linarith [mul_nonneg (mul_nonneg (sq_nonneg θ) η0.le) (mul_nonneg ha.1 (sub_nonneg.2 ha.2)),
        mul_nonneg (sq_nonneg θ) (mul_nonneg ha.1 τ0.le)])
    η0.le (by positivity) (by rw [mul_div_cancel₀ _ η0.ne']; push_cast; linarith)
  have upper := l.upper.above_le suits small (fun c h => little c (.tail _ h)) p1 ha
    ⟨σ0.trans hs, variance.trans (pow_le_pow_left₀ σ0 hs 2)⟩ cases
  have bottom : μ.ex (fun φ => max (p φ - a) 0) ≤ μ.ex fun φ => τ + max (p φ - a - τ) 0 :=
    μ.ex_mono fun φ => max_le (by linarith [le_max_left (p φ - a - τ) 0])
      (by linarith [le_max_right (p φ - a - τ) 0])
  rw [Law.ex_add, Law.ex_const] at bottom
  replace main := (div_le_iff₀ τ0).2 main
  refine (bottom.trans (add_le_add le_rfl ((above_le τ _).trans (add_le_add lowest upper)))).trans ?_
  calc _ = τ + θ ^ 2 * l.k ^ 2 * (a * (1 - a)) / τ + θ ^ 2 * (l.slope * s + l.rest * (1 - a)) := by
        simp only [slope, rest]
        push_cast
        ring
    _ ≤ _ := by linarith

/-- **The bound for one step**, from solvers for the rise and for the fall at each scale. -/
theorem moves (little : ∀ c ∈ l.scales, RisesLittle (c.2 * θ ^ 2) (2 ^ c.1) a μ p ∧
      RisesLittle (c.2 * θ ^ 2) (2 ^ c.1) (1 - a) μ (1 - p ·))
    (hp : ∀ φ, 0 ≤ p φ ∧ p φ ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1) :
    Moves (l.k * θ + l.K * θ ^ 2) (l.e * θ ^ 2) a μ p := by
  have rise {σ s} := rise_le (σ := σ) (s := s) suit θ0 small (fun c h => (little c h).1) (hp · |>.2) ha
  have fall {σ s} := rise_le (σ := σ) (s := s) suit θ0 small (fun c h => (little c h).2)
    (fun φ => sub_le_self 1 (hp φ).1) ⟨sub_nonneg.2 ha.2, sub_le_self 1 ha.1⟩
  simp only [sub_sub_sub_cancel_left, sub_sub_cancel] at fall
  obtain ⟨k1, -, -, top0, top1, slope0, rest0⟩ := suit
  replace k1 : (1 : ℝ) ≤ l.k := by exact_mod_cast k1.le
  replace top0 : (0 : ℝ) ≤ l.upper.top := Rat.cast_nonneg.2 top0
  replace top1 : (2 * l.upper.top : ℝ) ≤ 1 := by exact_mod_cast top1
  replace slope0 := mul_nonneg (sq_nonneg θ) (Rat.cast_nonneg.2 slope0)
  replace rest0 := mul_nonneg (sq_nonneg θ) (Rat.cast_nonneg.2 rest0)
  obtain ⟨a0, a1⟩ := ha
  have root := sq_sqrt a0
  have root0 := sqrt_nonneg a
  have half := sq_nonneg (a - 1 / 2)
  have hK : (l.K : ℝ) = l.slope / 2 + l.rest + 2 := by simp [K]
  have he : (l.e : ℝ) = l.slope * l.upper.top + l.rest + 2 := by simp [e]
  have larger : θ ^ 2 ≤ (l.k * θ + l.K * θ ^ 2) ^ 2 := pow_le_pow_left₀ θ0.le
    (by rw [hK]; linarith [mul_le_mul_of_nonneg_right k1 θ0.le, sq_nonneg θ]) 2
  rw [hK] at larger ⊢
  rw [he]
  have spare := mul_nonneg (sq_nonneg θ) root0
  refine ⟨le_min ?_ ?_, le_min ?_ ?_⟩
  · linarith [rise (σ := 1 / 2) ⟨by norm_num, by linarith⟩ le_rfl (.inr (by linarith)),
      mul_nonneg rest0 a0]
  · linarith [rise (s := √a + l.upper.top) ⟨root0, by linarith [sq_nonneg a]⟩ (by linarith)
      (.inr (by linarith)), mul_nonneg rest0 a0, mul_nonneg rest0 root0]
  · linarith [fall (σ := 1 / 2) ⟨by norm_num, by linarith⟩ le_rfl (.inr (by linarith)),
      mul_le_mul_of_nonneg_left a1 rest0]
  · have : a ≤ 2 * √a := by nlinarith only [root, root0, a1]
    linarith [fall ⟨root0, by linarith [sq_nonneg a]⟩ le_rfl (.inl root.ge),
      mul_le_mul_of_nonneg_left this rest0]

end Layers
end ShannonKEM.KEM.Solver
