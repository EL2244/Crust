import Common.Dist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! # Edges of a line, and the walk

Lemma 5 of designs/d-lattice/proofs.md in general form, and the part of Lemma 6 that concerns a step of the walk. -/
noncomputable section
namespace Vrf.Math.Edges
open Classical Finset Common

/-! ## One line -/
section Line
variable (S N I : ℝ)
/-- The weight of the point `y + n•V` over that of `y`, where `I = ⟨y, V⟩` and `N = ⟨V, V⟩`. -/
def wt (n : ℤ) : ℝ := Real.exp (-(n ^ 2 * N + 2 * n * I) / (2 * S))
/-- `g(n)` of SPEC.md, section 7, step 3. -/
def g (n : ℤ) : ℝ := wt S N |I| n
/-- `g(1) - g(2) + …`, to infinity. -/
def away : ℝ := ∑' k : ℕ, (-1) ^ k * g S N I (k + 1)
/-- `g(-1) - g(-2) + …` at the central point, and `1 - away` elsewhere. -/
def back : ℝ := if -N ≤ I ∧ I < N then ∑' k : ℕ, (-1) ^ k * g S N I (-(k + 1)) else 1 - away S N I
/-- The sum `away` cut after 24 terms, as SPEC.md has it. -/
def awayCut : ℝ := ∑ k ∈ range 24, (-1) ^ k * g S N I (k + 1)
/-- The sum `back` cut after 24 terms, as SPEC.md has it. -/
def backCut : ℝ := if -N ≤ I ∧ I < N then ∑ k ∈ range 24, (-1) ^ k * g S N I (-(k + 1)) else 1 - awayCut S N I
/-- The edge towards `y + V`, over the weight of `y`. -/
def up : ℝ := if 0 ≤ I then away S N I else back S N I
/-- The edge towards `y - V`, over the weight of `y`. -/
def down : ℝ := if 0 ≤ I then back S N I else away S N I
end Line

/-- The bound on (odd - even)/central for a line whose weights have variance `a = α²`. -/
def excess (a : ℝ) : ℝ :=
  2 * √a * √(2 * Real.pi) * Real.exp (1 / (2 * a)) * ∑' k : ℕ, Real.exp (-(Real.pi ^ 2 * a * (2 * k + 1) ^ 2 / 2))

/-- Both edges are nonnegative, and a point receives its own weight from its two neighbours. Away from the central point
the edges add up to 1, and at it to 1 + odd - even, the weights being counted over that of the central point. -/
def Line : Prop := ∀ S N I : ℝ, 0 < S → 0 < N →
  0 ≤ away S N I ∧ 0 ≤ back S N I ∧
  wt S N I (-1) * up S N (I - N) + wt S N I 1 * down S N (I + N) = 1 ∧
  away S N I + back S N I =
    if -N ≤ I ∧ I < N then 1 + (∑' n : ℤ, wt S N I (2 * n + 1) - ∑' n : ℤ, wt S N I (2 * n)) else 1
/-- On a line of variance `S/N ≥ a`, the two edges add up to 1 within `excess a`. -/
def Parity : Prop := ∀ S N I a : ℝ, 0 < S → 0 < N → 1 / 9 ≤ a → a * N ≤ S → |away S N I + back S N I - 1| ≤ excess a
/-- The values of `α²` for `μ = 1 + 2^-7` (category 1 and the set of section 9) and `μ = 1 + 2^-8` (categories 3 and 5).
The roots are 1.41671649434… and 1.56037916118…. -/
def Numbers : Prop := excess 1.4167164944 ≤ 1 / 2 ^ 7 ∧ excess 1.5603791612 ≤ 1 / 2 ^ 8

/-! ## One step -/

/-- The law that gives 1 with chance `a`, -1 with chance `b`, and 0 otherwise. It means nothing if these are not chances. -/
def three (a b : ℝ) : PMF SignType :=
  if h : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 then
    .ofFintype (fun γ => .ofReal (match γ with | .pos => a | .neg => b | .zero => 1 - a - b)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => by cases γ <;> simp only <;> linarith]
      simp [show (univ : Finset SignType) = {.pos, .neg, .zero} by decide])
  else pure 0
/-- The exact step: add `V` (1), subtract it (-1), or drop the attempt (0). -/
def exact (S N μ I : ℝ) : PMF SignType := three (up S N I / μ) (down S N I / μ)
/-- The decision of SPEC.md on the numbers `u`, `a` (away) and `b` (back). -/
def decision (I u a b : ℝ) : SignType :=
  if u < a then (if 0 ≤ I then 1 else -1) else if u < a + b then (if 0 ≤ I then -1 else 1) else 0
/-- On each of `M` coins, the rule `r` decides by three numbers that are right to within `η`. -/
def Precise (S N μ I η : ℝ) (M : ℕ) (r : Fin M → SignType) : Prop := ∀ k : Fin M, ∃ u a b : ℝ,
  |u - k * μ / M| ≤ η ∧ |a - awayCut S N I| ≤ η ∧ |b - backCut S N I| ≤ η ∧ r k = decision I u a b

/-- The cut sums are within `exp(-575N/2S)` of the infinite ones. This is under `2^-207` if `S ≤ 2N` (category 1 and the
set of section 9), and under `2^-165` if `S ≤ 5N/2` (categories 3 and 5). -/
def Cut : Prop := ∀ S N I : ℝ, 0 < S → 0 < N →
  |away S N I - awayCut S N I| ≤ Real.exp (-(575 * N) / (2 * S)) ∧
  |back S N I - backCut S N I| ≤ Real.exp (-(575 * N) / (2 * S)) ∧
  (S ≤ 2 * N → Real.exp (-(575 * N) / (2 * S)) ≤ 1 / 2 ^ 207) ∧
  (S ≤ 5 / 2 * N → Real.exp (-(575 * N) / (2 * S)) ≤ 1 / 2 ^ 165)
/-- A precise rule on a uniform coin is close to the exact step. -/
def Precision : Prop := ∀ (S N μ I η : ℝ) (M : ℕ) [NeZero M] (r : Fin M → SignType), 0 < S → 0 < N → 1 ≤ μ →
  away S N I + back S N I ≤ μ → Precise S N μ I η M r →
  statDist ((unif (Fin M)).map r) (exact S N μ I) ≤ 5 * η + 2 / M + 3 * Real.exp (-(575 * N) / (2 * S))

/-! ## The walk -/
section Walk
variable {G : Type} [AddCommGroup G] {T : ℕ}

/-- Step `j`: on bit 0 stay, and on bit 1 move along `v j` or drop, as the law `K j y` says. -/
def move (v : Fin T → G) (K : Fin T → G → PMF SignType) (bits : Fin T → Bool) : Option G → Fin T → PMF (Option G)
  | none, _ => pure none
  | some y, j => if bits j then (K j y).map fun γ : SignType => if γ = 0 then none else some (y + (γ : ℤ) • v j) else pure (some y)
/-- The steps `0, …, T - 1` in order, from the state `y`. -/
def walk (v : Fin T → G) (K : Fin T → G → PMF SignType) (bits : Fin T → Bool) (y : G) : PMF (Option G) :=
  (List.finRange T).foldlM (move v K bits) (some y)
/-- The same walk on given coins, for a rule `r`. -/
def walkOn {C : Type} (v : Fin T → G) (r : Fin T → G → C → SignType) (bits : Fin T → Bool) (y : G) (u : Fin T → C) : Option G :=
  (List.finRange T).foldlM (fun y j =>
    if bits j then (if r j y (u j) = 0 then none else some (y + (r j y (u j) : ℤ) • v j)) else some y) y

/-- States with a symmetric additive form, a summable weight and `T` integer coordinates. No key is in it. -/
structure Space (G : Type) [AddCommGroup G] (T : ℕ) where
  S : ℝ
  ip : G → G → ℝ
  c : Fin T → G →+ ℤ
  pos : 0 < S
  add : ∀ x y z, ip (x + y) z = ip x z + ip y z
  symm : ∀ x y, ip x y = ip y x
  summable : Summable fun y => Real.exp (-ip y y / (2 * S))
namespace Space
variable (X : Space G T)
def ρ (y : G) : ℝ := Real.exp (-X.ip y y / (2 * X.S))
/-- The weight of the states whose coordinates are all even. -/
def evenMass : ℝ := ∑' y, if ∀ j, Even (X.c j y) then X.ρ y else 0
/-- A state with even coordinates, drawn by weight. -/
def start : PMF G :=
  let w : G → ENNReal := fun y => if ∀ j, Even (X.c j y) then .ofReal (X.ρ y) else 0
  if h : tsum w ≠ 0 ∧ tsum w ≠ ⊤ then .normalize w h.1 h.2 else pure 0
def parity (y : G) : Fin T → Bool := fun j => decide (Odd (X.c j y))
/-- The number of odd coordinates. -/
def odd (y : G) : ℕ := #{j | Odd (X.c j y)}
/-- Moves of norm `N`, each of which raises its own coordinate by 1, and whose edges add up to at most `μ`. -/
structure Moves (v : Fin T → G) (N μ : ℝ) : Prop where
  pos : 0 < N
  norm : ∀ j, X.ip (v j) (v j) = N
  coord : ∀ i j, X.c i (v j) = if i = j then 1 else 0
  room : ∀ I, away X.S N I + back X.S N I ≤ μ
/-- The exact walk. -/
def exactWalk (v : Fin T → G) (N μ : ℝ) : (Fin T → Bool) → G → PMF (Option G) :=
  walk v fun j y => exact X.S N μ (X.ip y (v j))
/-- An exact attempt under uniform bits, masked by any function of the start: the bits and the end, or a drop. -/
def attempt (v : Fin T → G) (N μ : ℝ) (mask : G → Fin T → Bool := fun _ _ => false) : PMF (Option ((Fin T → Bool) × G)) := do
  let y ← X.start
  let b ← unif (Fin T → Bool)
  let bits := fun j => xor (b j) (mask y j)
  let e ← X.exactWalk v N μ bits y
  pure (e.map fun y' => (bits, y'))
end Space

/-- Under any laws of the steps, the end is the start plus moves with coefficients in {0, ±1}, nonzero where the bit is 1. -/
def Reach : Prop := ∀ (G : Type) [AddCommGroup G] (T : ℕ) (v : Fin T → G) K bits y y',
  some y' ∈ (walk v K bits y).support →
    ∃ γ : Fin T → SignType, y' = y + ∑ j, (γ j : ℤ) • v j ∧ ∀ j, γ j ≠ 0 ↔ bits j = true
/-- Lemma 5 for given bits: the exact walk ends only at states whose parity is the bits, and there by weight. -/
def Given : Prop := ∀ (G : Type) [AddCommGroup G] (T : ℕ) (X : Space G T) v N μ, X.Moves v N μ → ∀ bits y',
  X.start.bind (X.exactWalk v N μ bits) (some y') =
    if bits = X.parity y' then .ofReal (X.ρ y' / (μ ^ X.odd y' * X.evenMass)) else 0
/-- Lemma 5: under uniform bits, the exact walk ends at `y'` with chance `2^-T μ^-odd ρ(y')/ρ(even)`, and the bits are then
the parity of `y'`. So the law of an attempt depends neither on the moves nor on the mask. -/
def Ends : Prop := ∀ (G : Type) [AddCommGroup G] (T : ℕ) (X : Space G T) v N μ mask, X.Moves v N μ →
  (∀ bits y', X.attempt v N μ mask (some (bits, y')) =
    if bits = X.parity y' then .ofReal (X.ρ y' / (2 ^ T * μ ^ X.odd y' * X.evenMass)) else 0) ∧
  ∀ v' N' mask', X.Moves v' N' μ → X.attempt v N μ mask = X.attempt v' N' μ mask'
/-- Walks whose steps are within `δ` of each other are within `δ` for each bit 1. -/
def Close : Prop := ∀ (G : Type) [AddCommGroup G] (T : ℕ) (v : Fin T → G) K K' (δ : ℝ) bits y,
  (∀ j y, statDist (K j y) (K' j y) ≤ δ) → statDist (walk v K bits y) (walk v K' bits y) ≤ #{j | bits j = true} * δ
/-- A rule on independent uniform coins makes the walk whose steps have the rule's law. -/
def Coins : Prop := ∀ (G : Type) [AddCommGroup G] (T : ℕ) (C : Type) [Fintype C] [Nonempty C] (v : Fin T → G)
  (r : Fin T → G → C → SignType) bits y,
  (unif (Fin T → C)).map (walkOn v r bits y) = walk v (fun j y => (unif C).map (r j y)) bits y
end Walk
end Vrf.Math.Edges
