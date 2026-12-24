import RigidMatrices.Round.Sizes

/-!
# Decomposed families in the new system

Here we count the equations with which the new system lowers the rank of a decomposed family. There are polylog(`k`) of
them, where writing the family out would take `O(k)`. This is the cost in the paper's lemma "Rank parameter".
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

open Finset

variable {Γ K : Type} [Context Γ] [Field K] [Fintype K] {φ : Format}

/-- The new systems. In counting their equations we ignore factors that are polynomial in `slack`. -/
abbrev Stage.languageWith {ν : ℕ} (S : Stage K φ ν) (slack : ℕ) := System.language S.tables S.j S.W S.V slack

/-- Usually we ignore factors polylog(`k`). -/
abbrev Stage.language {ν : ℕ} (S : Stage K φ ν) := S.languageWith S.κ

/-- The values of the unknowns of the new system. -/
abbrev Stage.Unknowns {ν : ℕ} (S : Stage K φ ν) : Type := ℕ → S.NewFamily

/-- A family that depends on what the verifier knows and on the unknowns of the new system. -/
abbrev Term (S : Stages K φ Γ) : Type := ∀ γ, (S γ).Unknowns → (S γ).NewFamily

variable {S : Stages K φ Γ} {n w v slack : Γ → ℕ}

local notation "𝓛" => fun γ => Stage.language (S γ)

/-- A check of cost `N ^ 1.9` for each member of a family counts as one equation. -/
theorem expressible_known {P : Γ → Prop} (h : Checkable (fun γ => (S γ).j + 19 * logOrder γ / 10) P) :
    Expressible 𝓛 w v fun γ _ => P γ := .known h

/-- Up to `w` conditions, each of which takes polylog(`k`) equations. -/
theorem expressible_all {P : ∀ γ, Fin (n γ) → (S γ).Unknowns → Prop} (le : ∀ γ, n γ ≤ w γ)
    (h : Expressible (fun x : Σ γ, Fin (n γ) => (S x.1).language) (fun _ => 0) (fun _ => 0) fun x y => P x.1 x.2 y)
    (hn : Accessible n := by checkable) : Expressible 𝓛 w v fun γ y => ∀ i, P γ i y :=
  (Expressible.all (L := 𝓛) (w := fun _ => 0) (v := fun _ => 0) hn h).mono (by simpa using le) (by simp)

/-- A term remains one when the verifier is told more. -/
theorem isTerm_fst {D : Γ → Type} [∀ γ, Data (D γ)] {t : Term S} (h : IsTerm 𝓛 t) :
    IsTerm (fun x : Σ γ, D γ => (S x.1).language) fun x => t x.1 :=
  Expressible.comp h Sigma.fst (by checkable) fun _ => rfl

/-- A known sparse family is a term. -/
theorem isTerm_known (G : ∀ γ, BitVec (S γ).j → (S γ).Known) (hS : Accessible S := by checkable)
    (hG : Accessible G := by checkable) :
    IsTerm (fun γ => (S γ).languageWith (slack γ)) fun γ _ ℓ => (G γ ℓ).toMatrix :=
  .sparse (by checkable) fun _ _ => KnownMatrix.sparse _

/-- So is each of the `k` parts of a decomposed family. -/
theorem isTerm_value (G : ∀ γ, (S γ).SparsePart) (a b : Γ → ℕ) (σ : ∀ γ, BitVec (S γ).κ)
    (hS : Accessible S := by checkable) (hG : Accessible G := by checkable) (ha : Accessible a := by checkable)
    (hb : Accessible b := by checkable) (hσ : Accessible σ := by checkable) :
    IsTerm (fun γ => (S γ).languageWith (slack γ)) fun γ y => Register.value ⟨G γ, y (a γ), y (b γ)⟩ (σ γ) := by
  have hW : Accessible fun γ => (S γ).W := by checkable
  have block : IsTerm (fun γ => (S γ).languageWith (slack γ)) fun γ _ _ => Δ (σ γ) :=
    .sparse hW fun _ _ => (sparse_Δ _).mono Nat.one_le_two_pow
  exact (isTerm_known fun γ => G γ (σ γ)).add hW (((IsTerm.unknown ha).mul hW block).mul hW (.unknown hb))

theorem expressible_blockDiagonal (hS : Accessible S) (a : ℕ) :
    Expressible 𝓛 w v fun γ y => ∀ ℓ, BlockDiagonal (S γ).κ (y a ℓ) := by
  have hW : Accessible fun x : Σ γ, Fin (S γ).κ => (S x.1).W := by checkable
  have mask : IsTerm (fun x : Σ γ, Fin (S γ).κ => (S x.1).language) fun x _ _ => bitMask x.2 :=
    .sparse hW fun _ _ => (Sparse.diagonal _).mono Nat.one_le_two_pow
  have given : IsTerm (fun x : Σ γ, Fin (S γ).κ => (S x.1).language) fun _ y => y a := .unknown .const
  exact (Expressible.few (L := 𝓛) (n := fun γ => (S γ).κ)
    (P := fun _ i y => (fun _ => bitMask i) * y a = y a * fun _ => bitMask i) (by checkable) (.of_le fun _ => le_rfl)
    (.eq (mask.mul hW given) (given.mul hW mask))).congr
    fun _ _ => forall_comm.trans (forall_congr' fun _ => funext_iff.symm)

variable {T : Type} [Fintype T] [Data T] [Word T] {X Y A A' : T → Term S} {X' Y' : Term S}

theorem expressible_merges (hS : Accessible S) (hX : ∀ t, IsTerm 𝓛 (X t)) (hY : ∀ t, IsTerm 𝓛 (Y t))
    (hA : ∀ t, IsTerm 𝓛 (A t)) (hA' : ∀ t, IsTerm 𝓛 (A' t)) (hX' : IsTerm 𝓛 X') (hY' : IsTerm 𝓛 Y') :
    Expressible 𝓛 w v fun γ y =>
      ∀ ℓ, Merges (S γ).κ (X · γ y ℓ) (Y · γ y ℓ) (A · γ y ℓ) (A' · γ y ℓ) (X' γ y ℓ) (Y' γ y ℓ) := by
  have hW : Accessible fun γ => (S γ).W := by checkable
  have new (i : Fin 4) (t : T) : IsTerm 𝓛 fun _ y => y (fresh (i, t)) := .unknown .const
  have diagonal := expressible_blockDiagonal (w := w) (v := v) hS
  -- The auxiliary matrices of all members make up four new unknowns for each term.
  refine (Expressible.exists_array₂ (ι := fun _ => Fin 4) (κ := fun _ => T) (P := fun γ y P =>
    Y' γ y = ∑ t, (P 0 t * Y t γ y + P 2 t * P 3 t) ∧ ∀ t,
      ((∀ ℓ, BlockDiagonal (S γ).κ (P 0 t ℓ)) ∧ (∀ ℓ, BlockDiagonal (S γ).κ (P 1 t ℓ)) ∧
        ∀ ℓ, BlockDiagonal (S γ).κ (P 2 t ℓ)) ∧
      X t γ y = A t γ y + X' γ y * P 0 t ∧ Y t γ y = A' t γ y + P 1 t * P 3 t ∧ A t γ y * P 1 t = X' γ y * P 2 t)
    (.and ?_ (.finite fun t => .and ?_ (.and ?_ (.and ?_ ?_))))).congr fun γ y => ?_
  · exact .eq hY'.weaken <| .sum hW _ (.zero hW) fun t =>
      ((new 0 t).mul hW (hY t).weaken).add hW ((new 2 t).mul hW (new 3 t))
  · exact (diagonal _).and ((diagonal _).and (diagonal _))
  · exact .eq (hX t).weaken ((hA t).weaken.add hW (hX'.weaken.mul hW (new 0 t)))
  · exact .eq (hY t).weaken ((hA' t).weaken.add hW ((new 1 t).mul hW (new 3 t)))
  · exact .eq ((hA t).weaken.mul hW (new 1 t)) (hX'.weaken.mul hW (new 2 t))
  · simp only [funext_iff, Finset.sum_apply, Pi.add_apply, Pi.mul_apply, ← forall_and]
    refine ⟨fun h => ?_, fun ⟨P, sum, each⟩ ℓ => ⟨(P 0 · ℓ), (P 1 · ℓ), (P 2 · ℓ), (P 3 · ℓ), sum ℓ, (each · ℓ)⟩⟩
    choose P P' P'' Z sum each using h
    exact ⟨fun i t ℓ => ![P, P', P'', Z] i ℓ t, sum, fun t ℓ => each ℓ t⟩

/-- The verifier has the entries of `G` in lists, with about `N ^ (1/4)` terms for each row. -/
abbrev Lists (G : ∀ γ, (S γ).OldFamily) : Prop :=
  Listed (fun x => logOrder x.1.1 / 4) fun x : Σ x : Σ γ, BitVec (S γ).κ, BitVec (S x.1).j => G x.1.1 x.1.2 x.2

/-- **Lowering the rank takes polylog(`k`) equations.** -/
theorem expressible_combines {G : ∀ γ, (S γ).OldFamily} {G' : ∀ γ, (S γ).SparsePart} {a b : Γ → ℕ}
    (hX : ∀ t, IsTerm 𝓛 (X t)) (hY : ∀ t, IsTerm 𝓛 (Y t)) (hG : Lists G := by checkable)
    (hS : Accessible S := by checkable) (hG' : Accessible G' := by checkable) (ha : Accessible a := by checkable)
    (hb : Accessible b := by checkable) :
    Expressible 𝓛 w v fun γ y => Combines (G γ) (X · γ y) (Y · γ y) ⟨G' γ, y (a γ), y (b γ)⟩ := by
  dsimp only [Combines]
  refine .exists_known (by checkable) (.exists_known (by checkable) (.and (expressible_known (by checkable)) ?_))
  refine expressible_merges (by checkable) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_
  exacts [isTerm_fst (isTerm_fst (hX t)), isTerm_fst (isTerm_fst (hY t)), isTerm_known _, isTerm_known _,
    .unknown (by checkable), .unknown (by checkable)]

end RigidMatrices.Round
