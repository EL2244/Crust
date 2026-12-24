import RigidMatrices.Round.Attains

/-!
# How the prover lowers the sparsity

The oracle finds a program. The prover then runs it level by level, because the factors that it has to decompose at one
level depend on the decompositions that it found at the level before.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

variable {Γ K : Type} [Context Γ] [Field K] [Fintype K] {φ : Format} {m : ℕ} {S : Stages K φ Γ}
  (G : ∀ γ, Fin (S γ).batches → (S γ).OldFamily) (X Y : ∀ γ, Fin m → Fin (S γ).batches → (S γ).NewFamily)
  (p : ∀ γ, Plan (S γ)) (H : ∀ γ, (S γ).Node → Register (S γ))

/-- The prover runs one level of a program. -/
theorem attains_level (hS : PolyAccessible S := by checkable) (hp : PolyAccessible p := by checkable)
    (hH : PolyAccessible H := by checkable) :
    Attains S fun γ => (p γ).Generates (G γ) → ∀ t, (p γ).RunsTo (H γ) t → ∃ H', (p γ).RunsTo H' (t + 1) := by
  have inputs : Attains S fun γ => ∀ i σ ℓ, Splits (S γ).κ ((p γ).value (.inl i) σ ℓ).toMatrix := .loop (.splits_old _)
  have left : Attains S fun γ => ∀ b i ℓ, Splits (S γ).κ ((p γ).stepLeft (H γ) i b ℓ) :=
    .finite fun _ => .loop (.splits_new _)
  have right : Attains S fun γ => ∀ b i ℓ, Splits (S γ).κ ((p γ).stepRight (H γ) i b ℓ) :=
    .finite fun _ => .loop (.splits_new _)
  exact (inputs.and (left.and (right.and (.ready 2)))).mono fun _ ⟨inputs, left, right, _, room⟩ generates _ run =>
    run.advance generates room inputs left right

/-- It runs all the levels. -/
theorem attains_run (hS : PolyAccessible S := by checkable) (hp : PolyAccessible p := by checkable) :
    Attains S fun γ => (p γ).Generates (G γ) → ∃ H, (p γ).RunsTo H (logOrder γ / 5000 + 2) := by
  have levels : Attains S fun γ => ∀ t : Fin (logOrder γ / 5000 + 2),
      (∃ H, (p γ).RunsTo H t) → (p γ).Generates (G γ) → ∃ H, (p γ).RunsTo H (t + 1) :=
    .loop <| .search _ <| (attains_level (G ·.1.1) (p ·.1.1) (·.2)).mono
      fun _ next run generates => next generates _ run
  refine levels.mono fun γ levels generates => ?_
  suffices ∀ t ≤ logOrder γ / 5000 + 2, ∃ H, (p γ).RunsTo H t from this _ le_rfl
  intro t le
  induction t with
  | zero => exact ⟨Classical.arbitrary _, by simp, by simp, by simp⟩
  | succ t ih => exact levels ⟨t, le⟩ (ih (by omega)) generates

/-- From a complete run it gets the results. -/
theorem attains_results (hS : PolyAccessible S := by checkable) (hX : PolyAccessible X := by checkable)
    (hY : PolyAccessible Y := by checkable) (hp : PolyAccessible p := by checkable)
    (hH : PolyAccessible H := by checkable) : Attains S fun γ =>
      (p γ).RunsTo (H γ) (logOrder γ / 5000 + 2) → (p γ).Generates (G γ) → ∃ Z, Resets (G γ) (X γ) (Y γ) Z := by
  have left : Attains S fun γ =>
      ∀ t w ℓ, Splits (S γ).κ ((p γ).finalLeft (H γ) (X γ) (fun ℓ => ((p γ).left ℓ).toMatrix) w t ℓ) :=
    .finite fun _ => .loop (.splits_new _)
  have right : Attains S fun γ =>
      ∀ t w ℓ, Splits (S γ).κ ((p γ).finalRight (H γ) (Y γ) (fun ℓ => ((p γ).right ℓ).toMatrix) w t ℓ) :=
    .finite fun _ => .loop (.splits_new _)
  exact (left.and (right.and (.ready (2 * Fintype.card (Fin m ⊕ Bool) + 1)))).mono
    fun _ ⟨left, right, _, room⟩ run generates => Resets.complete run generates room left right

/-- **The prover lowers the rank and the sparsity, or aborts.** -/
theorem attains_resets (hS : PolyAccessible S) (hG : PolyAccessible G) (hX : PolyAccessible X) (hY : PolyAccessible Y) :
    Attains S fun γ => (∀ w σ ℓ, Sparse (2 ^ (logOrder γ / 8)) (G γ w σ ℓ)) → ∃ Z, Resets (G γ) (X γ) (Y γ) Z := by
  have run := attains_run (S := fun x : Σ γ, Plan (S γ) => S x.1) (G ·.1) (·.2)
  have results : Attains (fun x : Σ γ, Plan (S γ) => S x.1) fun x => (∃ H, x.2.RunsTo H (logOrder x.1 / 5000 + 2)) →
      x.2.Generates (G x.1) → ∃ Z, Resets (G x.1) (X x.1) (Y x.1) Z :=
    .search _ (attains_results _ _ _ _ _)
  have planned : Attains S fun γ => (∃ p : Plan (S γ), p.Generates (G γ)) → ∃ Z, Resets (G γ) (X γ) (Y γ) Z :=
    .search _ ((run.and results).mono fun _ ⟨run, results⟩ generates => results (run generates) generates)
  exact (planned.and (.ready 0)).mono fun γ ⟨planned, ready, _⟩ sparse => planned (ready.plans (G γ) sparse)

end RigidMatrices.Round
