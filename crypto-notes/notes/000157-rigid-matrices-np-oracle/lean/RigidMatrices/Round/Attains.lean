import RigidMatrices.Halving.Reduction
import RigidMatrices.Prover.Rules
import RigidMatrices.Round.InNP

/-!
# What the prover attains during a round

All our statements about the prover have the same provisos: the tables are right, the order and `k` are large, and the
prover does not abort. We give them a name, and restate the prover's rules for it.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

variable {Γ K : Type} [Context Γ] [Field K] [Fintype K] {φ : Format}

/-- What the honest prover needs of a stage. -/
structure Stage.Ready {ν : ℕ} (S : Stage K φ ν) : Prop where
  large : 10000 ≤ ν
  few_places : S.n ≤ 2 ^ (ν / 10000)
  plans : S.HasPlans
  lifts : S.tables.Lifts
  sparse : ∀ c, Sparse (2 ^ (ν / 33)) (S.tables.const c)

/-- If `k` is large enough, and the prover decomposes matrices with rank `N / k²`, then `Q` holds or the prover
aborts. -/
def Attains (S : Stages K φ Γ) (Q : Γ → Prop) : Prop :=
  ∃ κ₀, ∀ ⦃F : Type⦄ [Data F] ⦃Hard : ℕ → ∀ n, Square n F → Prop⦄ ⦃c : ℕ⦄, Decomposes K Hard c →
    OrAborts Hard fun γ => (S γ).Ready ∧ κ₀ ≤ (S γ).κ ∧ 4 ^ (S γ).κ ≤ c → Q γ

namespace Attains

variable {S : Stages K φ Γ} {P Q : Γ → Prop}

/-- The provisos may be used. -/
theorem ready (κ₀ : ℕ) : Attains S fun γ => (S γ).Ready ∧ κ₀ ≤ (S γ).κ :=
  ⟨κ₀, fun _ _ _ _ _ => .of_forall fun _ ready => ⟨ready.1, ready.2.1⟩⟩

theorem and : Attains S P → Attains S Q → Attains S fun γ => P γ ∧ Q γ := fun ⟨κ₀, hP⟩ ⟨κ₁, hQ⟩ =>
  ⟨κ₀ + κ₁, fun _ _ _ _ decomposes => (hP decomposes).combine (hQ decomposes) fun _ p q ⟨ready, large, rank⟩ =>
    ⟨p ⟨ready, by omega, rank⟩, q ⟨ready, by omega, rank⟩⟩⟩

theorem mono (h : Attains S P) (follows : ∀ γ, P γ → Q γ) : Attains S Q :=
  Exists.imp (fun _ h _ _ _ _ decomposes => (h decomposes).mono fun γ p ready => follows γ (p ready)) h

theorem of_ready (h : ∀ γ, (S γ).Ready → Q γ) : Attains S Q := (ready 0).mono fun γ ready => h γ ready.1

/-- A fixed number of computations, one after the other. -/
theorem finite {ι : Type} [Fintype ι] {Q : ι → Γ → Prop} (h : ∀ i, Attains S (Q i)) :
    Attains S fun γ => ∀ i, Q i γ := by
  have lists (l : List ι) : Attains S fun γ => ∀ i ∈ l, Q i γ := by
    induction l with
    | nil => exact of_ready (by simp)
    | cons i l ih => exact ((h i).and ih).mono fun _ both => by simpa only [List.forall_mem_cons] using both
  exact (lists Finset.univ.toList).mono (by simp)

/-- A loop of polynomial length. -/
theorem loop {ι : Γ → Type} [∀ γ, Data (ι γ)] {Q : ∀ γ, ι γ → Prop}
    (h : Attains (fun x : Σ γ, ι γ => S x.1) fun x => Q x.1 x.2)
    (range : ∃ n, Enumerated .poly n ι ∧ PolySize n := by apply Exists.intro; constructor; checkable; checkable) :
    Attains S fun γ => ∀ i, Q γ i := by
  refine Exists.imp (fun κ₀ h _ _ _ c decomposes => ?_) h
  exact (OrAborts.forall (Q := fun γ i => (S γ).Ready ∧ κ₀ ≤ (S γ).κ ∧ 4 ^ (S γ).κ ≤ c → Q γ i) (h decomposes)
    range).mono fun _ each ready i => each i ready

/-- The oracle finds a witness for `R`, and the prover goes on with it. -/
theorem search {D : Γ → Type} [∀ γ, Data (D γ)] (R : ∀ γ, D γ → Prop)
    (h : Attains (fun x : Σ γ, D γ => S x.1) fun x => R x.1 x.2 → Q x.1) (hD : Guessable .poly D := by checkable)
    (hR : InNP (fun x : Σ γ, D γ => R x.1 x.2) := by checkable) : Attains S fun γ => (∃ x, R γ x) → Q γ := by
  refine Exists.imp (fun κ₀ h _ _ _ c decomposes => ?_) h
  exact (OrAborts.search (Q := fun γ => (S γ).Ready ∧ κ₀ ≤ (S γ).κ ∧ 4 ^ (S γ).κ ≤ c → Q γ) hD hR
    ((h decomposes).mono fun _ q r ready => q ready r)).mono fun _ q ready r => q r ready

/-- The prover decomposes a matrix, place by place. -/
theorem splits (M : ∀ γ, (S γ).Matrix) (hS : PolyAccessible S := by checkable)
    (hM : PolyAccessible M := by checkable) : Attains S fun γ => Splits (S γ).κ (M γ) := by
  have each : Attains S fun γ => ∀ P,
      Decomposable (2 ^ logOrder γ / 4 ^ (S γ).κ) (2 ^ (logOrder γ / 33)) (Matrix.of fun u v => M γ u v P) := by
    refine loop ⟨0, fun _ _ _ c decomposes => ?_⟩
    exact (decomposes (Γ := Σ γ, Fin (S γ).n) (fun x => Matrix.of fun u v => M x.1 u v x.2) (by checkable)).mono
      fun _ split ready => split.mono (Nat.div_le_div_left ready.2.2 (Nat.pow_pos (by omega))) le_rfl
  exact (each.and (ready 0)).mono fun _ ⟨each, ready, _⟩ => splits_of_places ready.few_places each

/-- The same for all members of a family of the new system. -/
theorem splits_new (X : ∀ γ, (S γ).NewFamily) (hS : PolyAccessible S := by checkable)
    (hX : PolyAccessible X := by checkable) : Attains S fun γ => ∀ ℓ, Splits (S γ).κ (X γ ℓ) := loop (splits _)

/-- The same for a family of the old system. -/
theorem splits_old (X : ∀ γ, (S γ).OldFamily) (hS : PolyAccessible S := by checkable)
    (hX : PolyAccessible X := by checkable) : Attains S fun γ => ∀ σ ℓ, Splits (S γ).κ (X γ σ ℓ) := loop (splits_new _)

end Attains

end RigidMatrices.Round
