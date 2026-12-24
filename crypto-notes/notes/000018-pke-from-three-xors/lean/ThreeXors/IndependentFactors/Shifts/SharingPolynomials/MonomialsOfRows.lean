import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.IdentityOfOneStep

/-! # The monomials of a row

The bookkeeping for (Mask form) and (Mask identity) in Proposition 23.31. With split masks in place of its masks, a row
is a polynomial in symbols, and `row_mem` gives the windows and multidegrees of its monomials. From it follow those of
the new shares (`first_mem`) and of the new part of the remainder (`row_mul_mem`). The submasks have the classes `A`,
the new symbols `κ` and the cofactor `A'`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Twin

open Pke.Keys MvPolynomial

variable {X Cl Name Col Mask Sy J Cp N : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask]
  {T : PadTree X} {a : Twin T Name Col Mask} {f : a.Keyed} (k : ∀ e, (f e).K) {κ : DrawRole → Cl} {A A' : Set Cl}
  {D : DrawChild Name Col Mask → Draw X Cl Sy J Cp} {S : Symbols X N Cl} {u : DrawOwn Name Col T.Leaf → Poly X N}
  {b : Poly X N} {p : DrawChild Name Col Mask → Poly X N}

omit [Fintype Name] [Fintype Col] [Fintype Mask] in
/-- A monomial of a common factor has at most one symbol, a mask ζ of its own scheme. -/
theorem common_mem (hu : S.Stands (a.own κ) u) (e y) :
    common k u e y ∈ S.Mon ((a.G e).common y) ∅ (Distinct {κ (.col e)} 1) :=
  (f e).common_mem_Mon (k e) (fun w l => hu (.inr (e, w, l))) y

/-- The classes in the cofactor of a row. -/
def cofCls (κ : DrawRole → Cl) (A' : Set Cl) : Option (Bool × (Name ⊕ Col)) → Set Cl
  | none => A'
  | some (e, _) => {κ (.col e)}

omit [Fintype Name] [Fintype Col] [Fintype Mask] in
/-- The cofactor of a row has the form that (Mask identity) asks for, so the submasks can share their products with
it. -/
theorem cofactor_mem (hu : S.Stands (a.own κ) u) (hb : b ∈ S.Mon a.cof ∅ (Distinct A' 1)) :
    ∀ r, cofactor k u b r ∈ S.Mon (a.rowCof r) ∅ (Distinct (cofCls κ A' r) 1)
  | none => hb
  | some (e, y) => common_mem k hu e y

/-- Equation (23.2): a row is a sum of pieces with the windows `pieceWin` and `pieceCoefWin`, whose monomials have one
or two symbols of different classes. The masks ζ of the other scheme do not occur in it. -/
theorem row_mem (good : a.Good) (inj : Function.Injective κ) (hu : S.Stands (a.own κ) u) (dis : κ .left ∉ A')
    (hb : b ∈ S.Mon a.cof ∅ (Distinct A' 1))
    (hp : ∀ c, p c ∈ ⨆ i, S.Mon ((D c).maskF i) ((D c).maskG i) (Distinct₁ A 2)) (r) :
    row k u b p r ∈ ⨆ c, S.Mon (a.pieceWin D r c) (a.pieceCoefWin D r c)
      (Distinct₁ (A ∪ κ '' {ρ | ρ ≠ .col !rowLaw r} ∪ A') 2) := by
  have single (ρ) : {{κ ρ}} ⊆ Distinct₁ {κ ρ} 1 :=
    Set.singleton_subset_iff.2 (singleton_mem_distinct₁ (Set.mem_singleton _))
  refine add_mem (sum_mem fun m _ => SetLike.le_def.1 (iSup_le fun i => ?_) (hp (r, m)))
    (add_mem (sum_mem fun z _ => Submodule.mem_iSup_of_mem (.inl (some z)) ?_)
      (Submodule.mem_iSup_of_mem (.inl none) ?_))
  -- the submasks keep their pieces
  · exact le_iSup_of_le (.inr (some m, i)) (Symbols.Mon_mono subset_rfl subset_rfl (Distinct₁.mono (by grind) le_rfl))
  -- an own factor times a common factor: both are blind to the window of the row, and their classes differ
  · obtain ⟨ρ, hρ, e⟩ : ∃ ρ, (∀ e, ρ ≠ .col e) ∧ (a.own κ).cl (.inl (factor r z)) = κ ρ := by
      rcases r with _ | ⟨_ | _, y⟩ <;> exact ⟨_, by simp, rfl⟩
    refine Symbols.Mon_mono (Finset.subset_inter (rowWin_subset_factor r z) (good.rowWin_subset_common r z)) ?_ ?_
      (Symbols.mul_mem_Mon (hu (.inl (factor r z))) (common_mem k hu (rowLaw r) z))
    · have := good.rowWin_subset_common r z
      simp only [pieceCoefWin]
      grind
    · rw [e]
      refine (Set.add_subset_add_right (single _)).trans
        ((distinct₁_add_subset (by grind)).trans (Distinct₁.mono ?_ le_rfl))
      rintro _ (rfl | rfl)
      exacts [.inl (.inr ⟨_, hρ _, rfl⟩), .inl (.inr ⟨_, by simp, rfl⟩)]
  -- the summand R_y `b` of a row (+, y): the cofactor is blind to the window of that row
  · rcases r with _ | ⟨_ | _, y⟩
    · exact zero_mem _
    · exact zero_mem _
    have := good.own_cof y
    refine Symbols.Mon_mono (Finset.subset_inter Finset.subset_union_left this) ?_ ?_
      (Symbols.mul_mem_Mon (hu (.inl (none, y))) hb)
    · simp only [pieceCoefWin, rowWin]
      grind
    · refine (Set.add_subset_add_right (single _)).trans
        ((distinct₁_add_subset (by simpa using dis)).trans (Distinct₁.mono ?_ le_rfl))
      rintro c (rfl | hc)
      exacts [.inl (.inr ⟨_, by simp, rfl⟩), .inr hc]

variable (good : a.Good) (inj : Function.Injective κ) (new : Disjoint A (.range κ)) (hu : S.Stands (a.own κ) u)
  (dis : Disjoint (A ∪ .range κ) A') (hb : b ∈ S.Mon a.cof ∅ (Distinct A' 1))
  (hp : ∀ c, p c ∈ ⨆ i, S.Mon ((D c).maskF i) ((D c).maskG i) (Distinct₁ A 2))
include good inj hu dis hb hp

/-- The first factor of a new share has the windows that `Draw.step` gives it. -/
theorem first_mem (x) : first k u b p x ∈ ⨆ c, S.Mon
    (a.pieceWin D (some (x.1, Rows.row x.2)) c ∩ (a.G x.1).firstWin T (a.S x.1) x.2)
    (a.pieceCoefWin D (some (x.1, Rows.row x.2)) c ∩ (a.G x.1).firstBaseWin T x.2) (Distinct₁ (A ∪ .range κ ∪ A') 2) :=
  mul_mem_of_mem_iSup (row_mem k good inj hu (Set.disjoint_left.1 dis (.inr ⟨_, rfl⟩)) hb hp _) fun c _ h =>
    Submodule.mem_iSup_of_mem c (Symbols.Mon_mono subset_rfl subset_rfl (Distinct₁.mono (by grind) le_rfl)
      (Symbols.mul_C_mem_Mon h ((f x.1).first_mem (k x.1) x.2)))

include new in
/-- The new part of the remainder, a row times a mask ζ. That mask belongs to the other scheme, so each monomial has at
most three symbols and their classes are still different. -/
theorem row_mul_mem (e w l) : row k u b p (some (e, .inr w)) * u (.inr (e, w, l)) ∈ S.span fun F G t =>
    (∃ c, F = a.pieceWin D (some (e, .inr w)) c ∩ ((a.G e).common (.inr w) ∪ T.leaf l) ∧
      G = a.pieceCoefWin D (some (e, .inr w)) c) ∧ t ∈ Distinct₁ (A ∪ .range κ ∪ A') 3 := by
  refine mul_mem_of_mem_iSup (row_mem k good inj hu (Set.disjoint_left.1 dis (.inr ⟨_, rfl⟩)) hb hp _) fun c g h => ?_
  have := Symbols.mul_mem_Mon_inter h (hu (.inr (e, w, l)))
  rw [Finset.inter_univ] at this
  refine Symbols.Mon_le_span (fun t ht => ⟨⟨c, rfl, rfl⟩, ?_⟩) this
  have apart : Disjoint (A ∪ κ '' {ρ | ρ ≠ .col !rowLaw (some (e, (.inr w : Name ⊕ Col)))} ∪ A') {κ (.col e)} := by
    rw [Set.disjoint_singleton_right]
    rintro ((h | ⟨ρ, hρ, eq⟩) | h)
    exacts [Set.disjoint_left.1 new h ⟨_, rfl⟩, hρ (by simp [inj eq, rowLaw]),
      Set.disjoint_left.1 dis (.inr ⟨_, rfl⟩) h]
  exact Distinct₁.mono (by grind) le_rfl (distinct₁_add_subset apart (Set.add_subset_add_left
    (Set.singleton_subset_iff.2 (singleton_mem_distinct₁ (Set.mem_singleton _)).2) ht))

end Pke.IndependentFactors.Twin
