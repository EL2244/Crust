import EarlyWarning.Programs.Elimination
import EarlyWarning.Search.Distinguishers
import EarlyWarning.Search.Okamoto

/-!
# Step 1: the decoder

The decoder tests each of 1024 intervals of positions for errors. It disturbs its last nine rows so that they stay right if the
interval has no errors, and go wrong otherwise. Adding random combinations of these rows to the others gives as many inputs for
the distinguisher as it likes. They look like syndromes in the first case, and like uniform vectors in the second.

The paper selects the 513 intervals with the most acceptances. Here the decoder selects those that reach the threshold by which
the paper analyzes this choice, which spares it the sorting.
-/

noncomputable section
namespace EarlyWarning.Search
open Matrix

/-! ## Intervals -/

abbrev Interval := Fin 1024

/-- The positions, cut into 1024 intervals of length 64. -/
@[irreducible] def intervals : Position ≃ Interval × Fin 64 :=
  finSumFinEquiv.trans ((finCongr (by rw [k_eq])).trans finProdFinEquiv.symm)

/-- The interval of a position. -/
def interval (p : Position) : Interval := (intervals p).1

/-- The vector `e` vanishes on the interval. -/
def Clean (e : ErrorVector) (I : Interval) : Prop := ∀ p, interval p = I → e p = 0

/-- Set the entries outside `c` to zero. -/
abbrev keep {κ : Type} (c : κ → Bool) (v : κ → 𝔽) : κ → 𝔽 := Set.indicator {p | c p} v

/-- Set the columns outside `c` to zero. -/
def keepColumns {ι κ : Type} (c : κ → Bool) (A : Matrix ι κ 𝔽) : Matrix ι κ 𝔽 := of fun i => keep c (A i)

theorem keepColumns_mulVec {ι κ : Type} [Fintype κ] (c : κ → Bool) (A : Matrix ι κ 𝔽) (v : κ → 𝔽) :
    keepColumns c A *ᵥ v = A *ᵥ keep c v := by
  ext i
  simp [mulVec, dotProduct, keepColumns, Set.indicator_apply]

/-! ## The rows of an instance -/

/-- The rows that the distinguisher reads, and the nine others. -/
def rows : TopRow ⊕ Fin 9 ≃ Row :=
  (Equiv.sumAssoc _ _ _).trans (.sumCongr (.refl _) (finSumFinEquiv.trans (finCongr (by rw [J_eq]))))

/-- Nine rows without noise, and their entries of the syndrome. -/
abbrev NineRows := Matrix (Fin 9) (Fin k) 𝔽 × (Fin 9 → 𝔽)

/-- An instance as `(X, y)` and `(Y, Y s)`. -/
def splitRows (x : ParityCheck × Syndrome) : TopRows × NineRows :=
  ((x.1.submatrix (fun i => rows (.inl i)) .inl, fun i => x.2 (rows (.inl i))),
    (x.1.submatrix (fun i => rows (.inr i)) .inl, fun i => x.2 (rows (.inr i))))

/-! ## The decoder -/

/-- The matrix `(B | B')`. -/
abbrev Disturbance := Matrix (Fin 9) Position 𝔽

/-- `Ỹ = Y + B' X₀ - B` and `ỹ = Y s + B' y₀`. The paper has the opposite sign for `B`. With this one, `σ = (B | B') e`. -/
def disturb (B : Disturbance) (top : TopRows) (last : NineRows) : NineRows :=
  (last.1 + (B.toCols₂ * top.1.toRows₁ - B.toCols₁), last.2 + B.toCols₂ *ᵥ (top.2 ∘ .inl))

/-- Run `D` on `(X + R Ỹ, y + R ỹ)`, for a uniform `R`. -/
def rerandomize (D : TopRows → Law Bool) (top : TopRows) (last : NineRows) : Law Bool :=
  (unif (Matrix TopRow (Fin 9) 𝔽)).bind fun R => D (top.1 + R * last.1, top.2 + R *ᵥ last.2)

/-- One run for the interval `I`, with the columns of `B` that lie in it. -/
def trial (D : TopRows → Law Bool) (x : ParityCheck × Syndrome) (I : Interval) (B : Disturbance) : Law Bool :=
  rerandomize D (splitRows x).1 (disturb (keepColumns (fun p => interval p = I) B) (splitRows x).1 (splitRows x).2)

/-- Find an error vector that vanishes on the selected intervals, by Gaussian elimination. -/
def solveOutside (x : ParityCheck × Syndrome) (selected : Interval → Bool) : ErrorVector :=
  keep (fun p => !selected (interval p)) (solveLinear (keepColumns (fun p => !selected (interval p)) x.1) x.2)

/-- Select the intervals whose rate of acceptance, in `⌈16 / θ²⌉` runs, has a square root of at least `a + 0.57 θ`. -/
def select (a θ : ℝ) (trials : Interval → Law Bool) : Law (Interval → Bool) :=
  Law.pi fun I => reaches ⌈16 / θ ^ 2⌉₊ (a + 0.57 * θ) (trials I)

/-- The decoder for the error vectors whose syndromes raise the square root of `D`'s acceptance probability by at least `θ`. -/
def decoder (D : TopRows → Law Bool) (θ : ℝ) (x : ParityCheck × Syndrome) : Law ErrorVector :=
  ((unif Disturbance).iid Interval).bind fun B => (select √(acceptsUniform D) θ fun I => trial D x I (B I)).map (solveOutside x)

end EarlyWarning.Search
