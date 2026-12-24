import ShortCollisions.Runs.Offline

/-!
# Selectors, and the general form of the selection lemma

A selector receives uniform targets, makes `T` queries and may point to one target. Its targets are whole answers, so for the
sponge each comes with a random label. Selectors are deterministic, since the reductions can fix all other coins.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {Ω Q R V ι : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]

/-- A selector with one target for each element of `ι`. -/
abbrev Selector (Q R ι : Type) : Type := (ι → R) → Strategy Q R (Option ι)

/-- How strongly the selector prefers the vertex `v`. A blind guess has preference one. This is the paper's `g`. -/
def Model.preference [Finite ι] (M : Model Ω Q R V) (sel : Selector Q R ι) (T : ℕ) (F : Ω) (v : V) : ℝ :=
  card V * (unif (ι → R)).pr fun y => ∃ i, (sel y).result (M.answer F) T = some i ∧ M.vertex (y i) = v

/-- **The conclusion of the selection lemma.** Let the oracle have a dense law, and let a hint about it choose the selector. Then
`S T` sample queries can be placed before the offline queries so that the selector's preferences for all the answers add up to
about `T (S + s + |hint| + D)`, where `D` is the number of targets. The trivial bound is `2 S T D`. -/
def Model.HardToSelect (M : Model Ω Q R V) (S T : ℕ) (L : ℝ) : Prop :=
  ∀ (ι H : Type) [Fintype ι] [Fintype H], card ι ≤ T → card H ≤ exp L →
  ∀ (offline : Exploration M (Fin S × Fin T)) (μ : Law Ω) (s : ℝ), Dense μ s →
  ∀ (sel : (H → Prop) → Selector Q R ι) (hint : Ω → H → Prop),
  ∃ samples : (H → Prop) → Exploration M (Fin S × Fin T),
    (μ.ex fun F => ∑ i, ind (((samples (hint F)).append offline).New F i) *
        M.preference (sel (hint F)) T F (M.vertex (((samples (hint F)).append offline).answer F i))) ≤
      2 ^ 59 * L ^ 4 * T * (S + s + L * (μ.ex fun F => count (hint F)) + L * card ι)

/-- The range of parameters of the selection lemma, for `Q` queries and `N` vertices. -/
structure SelectionRange (Q N S T : ℕ) (L : ℝ) : Prop where
  advice_pos : 1 ≤ S
  time_pos : 1 ≤ T
  sparse : 2 ^ 10 * (S * T) ≤ N
  vertices : N ≤ exp L
  queries : Q ≤ exp L

end ShortCollisions
