import CollisionMemory.Model.Outputs
import Shared.Probability.Basic

/-!
# Amplitudes that need `k` collisions (Section 5.1)

The two halves of the proof meet in a statement that mentions neither advice nor hashing. This file has its vocabulary.

The input is a list `f : X → Option V`, in which each position holds a value or is blank. (The paper has two kinds of blank,
`⊥` and `⊤`. One is enough here.) The algorithms are those of the paper *Fast quantum collision finding needs memory*: their
memory is bounded, but they may move registers to an environment of any size and never touch them again.
-/

noncomputable section
namespace AdviceCollisions
open Finset Shared.Quantum CollisionMemory
variable {X X' Y Y' V : Type} [Fintype X] [Fintype X']

/-- The **collision number** (Definition 5.1): the number of positions that hold a value, minus the number of distinct values. -/
def collisionNumber [Fintype V] [DecidableEq V] (f : X → Option V) : ℕ :=
  ∑ v : V, ((univ.filter fun j => f j = some v).card - 1)

/-- If every value of `f'` is copied from a position of `f` that serves it alone, then `f` has at least as many collisions. -/
theorem collisionNumber_le [Fintype V] [DecidableEq V] {f : X → Option V} {f' : X' → Option V} (serves : X → X')
    (copied : ∀ j' v, f' j' = some v → ∃ j, f j = some v ∧ serves j = j') : collisionNumber f' ≤ collisionNumber f :=
  sum_le_sum fun v _ =>
    Nat.sub_le_sub_right (card_le_card_of_surjOn serves fun j' mem => by simpa using copied j' v (by simpa using mem)) 1

variable (V) in
/-- A position that is blank with probability `q`, and otherwise holds a uniform value. -/
def blankWith [Fintype V] [Nonempty V] (q : ℝ) : Law (Option V) :=
  (coin q).bind fun blank => if blank then Law.pure none else (unif V).map some

theorem ex_blankWith [Fintype V] [Nonempty V] {q : ℝ} (nonneg : 0 ≤ q) (le_one : q ≤ 1) (φ : Option V → ℝ) :
    (blankWith V q).ex φ = q * φ none + (1 - q) * (unif V).ex fun v => φ (some v) := by
  simp [blankWith, ex_coin nonneg le_one]

/-- `φ f` is an amplitude of the final state, on the input `f`, of an algorithm with `T` queries and a memory of dimension `D`. -/
def IsAmplitude (T D : ℕ) (φ : (X → Y) → ℂ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (G : (X → Y) → Ket E) (u : Ket E), QueryState T D G ∧ IsState u ∧ ∀ f, φ f = braket u (G f)

namespace IsAmplitude
variable {T T' D D' : ℕ} {φ : (X → Y) → ℂ}

theorem mono (h : IsAmplitude T D φ) (hT : T ≤ T') (hD : D ≤ D') : IsAmplitude T' D' φ :=
  let ⟨E, _, G, u, state, rest⟩ := h
  ⟨E, _, G, u, state.mono hT hD, rest⟩

/-- Each entry of the input may be computed from one entry of another input. -/
theorem substitute [DecidableEq X'] (h : IsAmplitude T D φ) (source : X → X') (value : X → Y' → Y) :
    IsAmplitude T D fun g : X' → Y' => φ fun j => value j (g (source j)) :=
  let ⟨E, _, _, u, state, unit, eq⟩ := h
  ⟨E, _, _, u, state.substitute source value, unit, fun _ => eq _⟩

theorem norm_le_one (h : IsAmplitude T D φ) (f : X → Y) : ‖φ f‖ ≤ 1 := by
  obtain ⟨E, _, G, u, state, unit, eq⟩ := h
  rw [eq]
  exact (norm_braket_le _ _).trans_eq (by rw [unit.norm₂_eq, (state.isState f).norm₂_eq, one_mul])

end IsAmplitude

/-- The number `W` of Proposition 5.2. It is `S T²` times the loss from an induction with `h` levels. -/
def W (S T h ℓ : ℕ) : ℝ := S * T ^ 2 * (⌈(T / S : ℝ) ^ (1 / h : ℝ)⌉₊ : ℝ) ^ 2 * (1024 * ℓ) ^ (2 * h + 6)

/-- The hypotheses of Proposition 5.2, for `M` positions, `N` values, space `S`, `T` queries and `k` collisions. -/
structure Sizes (M N S T h ℓ k : ℕ) : Prop where
  two_le_M : 2 ≤ M
  sixteen_le_N : 16 ≤ N
  one_le_S : 1 ≤ S
  S_le_T : S ≤ T
  one_le_h : 1 ≤ h
  log_le : 8 * M * N * T ≤ 2 ^ ℓ
  one_le_k : 1 ≤ k
  k_le : k ≤ 2 * S * ℓ

end AdviceCollisions
