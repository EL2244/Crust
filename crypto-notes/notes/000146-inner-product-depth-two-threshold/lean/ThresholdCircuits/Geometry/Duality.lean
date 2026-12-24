import ThresholdCircuits.Geometry.HahnBanach

/-!
# Duality and extension

The least cost per copy to which a position can be reduced is the value of an additive function that resists the game.
The paper proves this by Zorn's lemma for exact reductions and by Blackwell's strategy for the others. Here the first
argument serves for every game.
-/

noncomputable section

namespace ThresholdCircuits.Geometry.Game

open Filter

variable {M : Type} [AddCommMonoid M] {G : Game M} {A : ℝ → Set M} {σ : M} {t : ℝ}

/-- `A t` is the set of final positions of cost at most `t`, and from every position a final one can be reached. -/
structure IsCost (G : Game M) (A : ℝ → Set M) : Prop where
  zero : 0 ∈ A 0
  mono : ∀ s t, s ≤ t → A s ⊆ A t
  add : ∀ s t, ∀ σ ∈ A s, ∀ τ ∈ A t, σ + τ ∈ A (s + t)
  reach : ∀ σ, ∃ t, G.Reduces σ (A t)

/-- The least cost that the player can force. -/
def value (G : Game M) (A : ℝ → Set M) (σ : M) : ℝ := sInf {t | 0 ≤ t ∧ G.Reduces σ (A t)}

theorem value_le (ht : 0 ≤ t) (h : G.Reduces σ (A t)) : G.value A σ ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, h⟩

theorem IsCost.le_value (cost : G.IsCost A) (h : ∀ s, 0 ≤ s → G.Reduces σ (A s) → t ≤ s) : t ≤ G.value A σ :=
  let ⟨s, red⟩ := cost.reach σ
  le_csInf ⟨max 0 s, le_max_left .., G.mono red (cost.mono _ _ (le_max_right ..))⟩ fun s hs => h s hs.1 hs.2

theorem IsCost.reduces (cost : G.IsCost A) (lt : G.value A σ < t) : G.Reduces σ (A t) := by
  by_contra no
  exact not_le.2 lt (cost.le_value fun s _ red => le_of_not_gt fun h => no (G.mono red (cost.mono _ _ h.le)))

/-- A move without an outcome would let the player reach everything. -/
theorem nonempty_of_not_reduces {τ : M} {B B' : Set M} (no : ¬G.Reduces τ B') (red : G.Reduces σ B) : B.Nonempty := by
  by_contra empty
  refine no (G.trans (G.pad (B := {σ + τ}) σ (add_comm τ σ)) ?_)
  rintro _ rfl
  exact G.trans (G.add τ red) fun _ ⟨β, hβ, _⟩ => (empty ⟨β, hβ⟩).elim

/-- Unless the player can reach everything, the value is subadditive and resists the game. -/
theorem IsCost.isUpper (cost : G.IsCost A) {σ₀ : M} {B₀ : Set M} (no : ¬G.Reduces σ₀ B₀) : G.IsUpper (G.value A) := by
  have nonneg (σ : M) : 0 ≤ G.value A σ := cost.le_value fun _ h _ => h
  refine ⟨⟨(value_le le_rfl (G.of_mem cost.zero)).antisymm (nonneg 0), nonneg, fun σ τ => ?_⟩,
    resists_of_finite fun σ B red fin lt => ?_⟩
  · refine le_of_forall_gt_imp_ge_of_dense fun t lt => ?_
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_sub_iff_add_lt.2 lt)
    have := G.both (cost.reduces hs) (cost.reduces (lt_sub_comm.1 hs')) (cost.add _ _)
    exact value_le (by linarith [nonneg σ, nonneg τ]) (by rwa [add_sub_cancel] at this)
  · obtain ⟨β, hβ, most⟩ := Set.exists_max_image B (G.value A) fin (nonempty_of_not_reduces no red)
    obtain ⟨s, hs, hs'⟩ := exists_between (lt β hβ)
    exact not_le.2 hs'
      (value_le ((nonneg β).trans hs.le) (G.trans red fun γ hγ => cost.reduces ((most γ hγ).trans_lt hs)))

/-- **Duality.** If no additive function that resists the game and is bounded by the cost reaches `t` at `σ`, then some
number of copies of `σ` can be reduced to the cost `t` per copy. -/
theorem IsCost.duality (cost : G.IsCost A)
    (h : ∀ φ : M →+ ℝ, G.Resists φ → (∀ s, 0 ≤ s → ∀ β ∈ A s, φ β ≤ s) → φ σ < t) :
    ∃ r ≥ 1, G.Reduces (r • σ) (A ((r : ℕ) * t)) := by
  by_cases no : G.Reduces (1 • σ) (A ((1 : ℕ) * t))
  · exact ⟨1, le_rfl, no⟩
  obtain ⟨gauge, resists⟩ := cost.isUpper no
  obtain ⟨q, lim⟩ := gauge.exists_stableLimit
  have upper : G.IsUpper q := ⟨lim.isGauge gauge, resists.stableLimit gauge lim⟩
  obtain ⟨φ, resists, le, eq⟩ := upper.exists_additive (additiveOn_multiples (lim.nsmul · σ))
  have lt := h φ resists fun s hs β hβ => (le β).trans ((lim.le gauge β).trans (value_le hs (G.of_mem hβ)))
  rw [eq σ (AddSubmonoid.mem_multiples σ)] at lt
  obtain ⟨r, hr, lt⟩ := ((eventually_ge_atTop 1).and ((lim σ).eventually_lt_const lt)).exists
  exact ⟨r, hr, cost.reduces ((div_lt_iff₀' (Nat.cast_pos.2 hr)).1 lt)⟩

/-- **Extension.** If no move from a position in `A` decreases `ψ`, then `ψ` can be lowered elsewhere so that it
resists. -/
theorem extension (ψ : M →+ ℝ) (nonneg : ∀ σ, 0 ≤ ψ σ) (A : AddSubmonoid M)
    (h : ∀ σ ∈ A, ∀ t, G.Reduces σ {β | ψ β ≤ t} → ψ σ ≤ t) :
    ∃ φ : M →+ ℝ, G.Resists φ ∧ (∀ σ, φ σ ≤ ψ σ) ∧ ∀ σ ∈ A, φ σ = ψ σ := by
  have cost : G.IsCost fun t => {β | ψ β ≤ t} :=
    ⟨(map_zero ψ).le, fun _ _ le _ h => le_trans h le, fun _ _ σ hσ τ hτ => (map_add ψ σ τ).trans_le (add_le_add hσ hτ),
      fun σ => ⟨ψ σ, G.of_mem (le_refl (ψ σ))⟩⟩
  have le (σ : M) : G.value (fun t => {β | ψ β ≤ t}) σ ≤ ψ σ := value_le (nonneg σ) (G.of_mem (le_refl (ψ σ)))
  have eq (σ : M) (hσ : σ ∈ A) := (le σ).antisymm (cost.le_value fun t _ => h σ hσ t)
  obtain ⟨φ, resists, below, same⟩ :=
    (cost.isUpper fun red => not_le.2 (sub_one_lt _) (h 0 A.zero_mem (ψ 0 - 1) red)).exists_additive (A := A)
      fun σ hσ τ hτ => by rw [eq σ hσ, eq τ hτ, eq _ (add_mem hσ hτ), map_add]
  exact ⟨φ, resists, fun σ => (below σ).trans (le σ), fun σ hσ => (same σ hσ).trans (eq σ hσ)⟩

end ThresholdCircuits.Geometry.Game
