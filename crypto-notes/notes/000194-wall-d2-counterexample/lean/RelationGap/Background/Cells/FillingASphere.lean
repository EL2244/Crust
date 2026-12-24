import RelationGap.Background.Cells.PresentationComplex

/-!
# Filling a sphere in a presentation complex with a 3-cell
-/

noncomputable section

namespace RelationGap

variable {S J : Type} {r : J → FreeGroup S}

/-- The complex X made from a presentation complex by attaching one 3-cell. The sphere along which it is attached is given
as a square σ whose boundary is at the vertex. -/
structure Filling (P : PresentationComplex r) (σ : C(Disc 2, P.K)) where
  X : CWSpace
  isFinite : X.IsFinite
  dimLE : X.DimLE 3
  [oneVertex : Unique (X.Cell 0)]
  [oneBall : Unique (X.Cell 3)]
  spells : X.Spells r
  incl : C(P.K, X)
  incl_mem : ∀ n, ∀ k ∈ P.K.below n, incl k ∈ X.below n
  map_twoCell : ∀ j, X.map (spells.twoCell j) = incl.comp (P.K.map (P.spells.twoCell j))
  /-- One face of the 3-cell is σ, -/
  map_lid : ∀ (e : X.Cell 3) x, X.map e (Disc.lid x) = incl (σ x)
  /-- and the other five stay at the vertex. -/
  map_box : ∀ (e : X.Cell 3), ∀ x ∈ Disc.box 2, X.map e x = incl (P.incl P.base)

attribute [instance] Filling.oneVertex Filling.oneBall

theorem nonempty_filling (P : PresentationComplex r) (σ : C(Disc 2, P.K))
    (hσ : ∀ x ∈ Disc.sphere 2, σ x = P.incl P.base) : Nonempty (Filling P σ) := by
  obtain ⟨A⟩ := nonempty_adjunction P.isFinite P.dimLE _ (fun _ : Unit => σ) fun _ => hσ
  refine ⟨{
    X := A.X, isFinite := A.isFinite, dimLE := A.dimLE, oneBall := A.new.symm.unique
    spells := ⟨P.spells.oneCell.trans (A.old 1), P.spells.twoCell.trans (A.old 2), fun hc j => ?_⟩
    incl := A.incl, incl_mem := A.incl_mem
    map_twoCell := fun _ => A.map_old _ _ _
    map_lid := A.new.surjective.forall.2 A.map_lid
    map_box := A.new.surjective.forall.2 A.map_box }⟩
  simp only [Equiv.trans_apply, A.map_old]
  exact P.spells.spells (hc.comp A.incl (A.incl_mem 2)) j

/-- There is a cell for each generator and relator, and there are the vertex and the 3-cell. -/
theorem Filling.card_cells {P : PresentationComplex r} {σ : C(Disc 2, P.K)} (Q : Filling P σ) :
    Nat.card (Σ n, Q.X.Cell n) = Nat.card S + Nat.card J + 2 := by
  have : Finite (Σ n, Q.X.Cell n) := Topology.RelCWComplex.finite_iff_finite_cells.1 Q.isFinite
  have (n : ℕ) : Finite (Q.X.Cell n) := .of_injective _ (sigma_mk_injective (β := Q.X.Cell))
  let e : (Σ n, Q.X.Cell n) ≃ Σ n : Fin 4, Q.X.Cell n :=
    ⟨fun c => ⟨⟨c.1, not_le.1 fun h => (Q.dimLE c.1 h).false c.2⟩, c.2⟩, fun c => ⟨c.1, c.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma, Fin.sum_univ_four, Nat.card_congr Q.spells.oneCell,
    Nat.card_congr Q.spells.twoCell]
  show Nat.card (Q.X.Cell 0) + Nat.card (Q.X.Cell 1) + Nat.card (Q.X.Cell 2) + Nat.card (Q.X.Cell 3) = _
  rw [Nat.card_unique (α := Q.X.Cell 0), Nat.card_unique (α := Q.X.Cell 3)]
  omega

end RelationGap
