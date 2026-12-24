import LovaszSchrijver.Juntas

/-!
# What is needed of frames and cells (Section 4)

A frame `ω` picks out a cell for each point `σ` of a cube. We identify a cell with the uniform law `cell ω σ` on it.
Rows and columns have different cells, but the same four properties, which are listed here. `Cells/Gadget` proves them,
and the lemmas on reweighting and removal use nothing else.
-/

noncomputable section

namespace LSLowerBound
variable {ι Ω Y : Type}

/-- The part of the mean of `v` on the cell `C` that comes from values more than `T` times that mean. -/
def spikes (C : Law Y) (v : Y → ℝ) (T : ℝ) : ℝ := C.ex fun y => if T * C.ex v < v y then v y else 0

/-- Almost all of the mean of `v` on `C` comes from values that are not far above it (Section 2.5). This takes the
place of Definition 4.5. -/
def Flat (M : ℝ) (C : Law Y) (v : Y → ℝ) : Prop := spikes C v (M ^ 45) ≤ C.ex v / M

variable [Finite Y] [Nonempty Y]

/-- Pick a random cell, and in it an element with probability proportional to `v`. Then no element is more than `M` times
as likely as under the uniform law. Matrix scaling achieves this. -/
def Balanced (R : Law (Law Y)) (M : ℝ) (v : Y → ℝ) : Prop :=
  ∀ g : Y → ℝ, (∀ y, 0 ≤ g y) → (R.ex fun C => (C.ex fun y => v y * g y) / C.ex v) ≤ M * (unif Y).ex g

/-- A balanced function owes little of its mean on a random cell to spikes. No constant here depends on the size of the
tables. The paper bounds a moment instead (Step 2 of Lemma 4.6). -/
def FewSpikes (R : Law (Law Y)) : Prop :=
  ∀ (v : Y → ℝ) (M T : ℝ), (∀ y, 0 ≤ v y) → 0 < M → 0 < T → Balanced R M v →
    (R.ex fun C => spikes C v (M * T ^ 11) / C.ex v) ≤ 7 * M / T

variable [Finite Ω] [Nonempty Ω]

/-- The averages of a nonnegative function over the cells exceed a conical junta of degree `k` by an error whose mean
square is at most `ε` times that of the function (Lemma 4.3). -/
def ExpandsInJuntas (cell : Ω → (ι → Bool) → Law Y) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ f : Y → ℝ, (∀ y, 0 ≤ f y) → ∃ J : Ω → (ι → Bool) → ℝ,
    (∀ ω, ConicalJunta k (J ω)) ∧ (∀ ω σ, J ω σ ≤ (cell ω σ).ex f) ∧
    ∀ σ, ((unif Ω).ex fun ω => ((cell ω σ).ex f - J ω σ) ^ 2) ≤ ε * (unif Y).ex fun y => f y ^ 2

/-- The properties that the cells of rows and the cells of columns share. -/
structure IsCellSystem (cell : Ω → (ι → Bool) → Law Y) (k : ℕ) (ε : ℝ) : Prop where
  /-- It makes sense to speak of a random cell. -/
  same_law : ∀ σ τ, law (cell · σ) = law (cell · τ)
  /-- A uniform element of a random cell is uniform. -/
  unbiased : ∀ σ f, ((unif Ω).ex fun ω => (cell ω σ).ex f) = (unif Y).ex f
  few_spikes : ∀ σ, FewSpikes (law (cell · σ))
  expands : ExpandsInJuntas cell k ε

/-- A small set is rarely dense in a cell (Lemma 4.2). Only the columns need this. -/
def SmallSetsStaySmall (cell : Ω → (ι → Bool) → Law Y) : Prop :=
  ∀ σ (A : Y → Prop), ((unif Ω).ex fun ω => (cell ω σ).pr A ^ 2) ≤ (unif Y).pr A * √((unif Y).pr A)

end LSLowerBound
