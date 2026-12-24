import EKEM.Straight.Elimination

/-! # Subspaces and linear maps in memory

A subspace is stored as its reduced echelon basis, with a row for each coordinate; the row is zero unless the coordinate
is a pivot. A linear map is stored as its matrix. In the echelon basis of a subspace of `U × V` one can read off its
projection to `U`, its intersection with `V`, and a map from `U` to `V` whose graph it contains. -/

noncomputable section
namespace EKEM
open Complexity Finset Submodule

/-- A vector space whose elements are stored as lists of field elements. -/
class Coordinates (V : Type) [AddCommGroup V] [Module F V] [Bits V] where
  dim : ℕ
  coords : V ≃ₗ[F] (Fin dim → F)
  len_eq : len V = dim * 6
  isProj_coords : IsProj fun v => coords v
  isProj_symm : IsProj fun v => coords.symm v

export Coordinates (dim coords)

variable {α U V W : Type} [Bits α] [AddCommGroup U] [Module F U] [Bits U] [Coordinates U]
  [AddCommGroup V] [Module F V] [Bits V] [Coordinates V] [AddCommGroup W] [Module F W] {m : ℕ}

instance : Coordinates (Fin m → F) := ⟨m, .refl _ _, by rw [len_fun, len_F, Fintype.card_fin], .id, .id⟩

instance : Coordinates F :=
  ⟨1, (LinearEquiv.funUnique (Fin 1) F F).symm, len_F, .pi fun _ => .id, IsProj.apply (δ := fun _ : Fin 1 => F) _⟩

/-- The coordinates of a pair are those of its first component and then those of its second. -/
def pairCoords : (U × V) ≃ₗ[F] (Fin (dim U + dim V) → F) :=
  (coords.prodCongr coords).trans <| LinearEquiv.symm
    { (Fin.appendEquiv (α := F) (dim U) (dim V)).symm with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

instance : Coordinates (U × V) where
  dim := dim U + dim V
  coords := pairCoords
  len_eq := by rw [len_prod, Coordinates.len_eq (V := U), Coordinates.len_eq (V := V), add_mul]
  isProj_coords := (Coordinates.isProj_coords.comp IsProj.id.fst).append (Coordinates.isProj_coords.comp IsProj.id.snd)
  isProj_symm :=
    (Coordinates.isProj_symm.comp (f := fun (v : Fin (dim U + dim V) → F) i => v (Fin.castAdd (dim V) i))
      (by fun_prop)).prodMk
      (Coordinates.isProj_symm.comp (f := fun (v : Fin (dim U + dim V) → F) i => v (Fin.natAdd (dim U) i))
        (by fun_prop))

theorem dim_vector : dim (Fin m → F) = m := rfl
theorem dim_F : dim F = 1 := rfl
theorem dim_prod : dim (U × V) = dim U + dim V := rfl

/-! ## Linear maps -/

def unit (i : Fin (dim V)) : V := coords.symm (Pi.single i 1)

theorem sum_unit (v : V) : ∑ i, coords v i • unit i = v :=
  coords.injective (funext fun j => by simp [unit, Finset.sum_apply, Pi.single_apply])

/-- The linear map with the given values on the unit vectors. -/
def ofRows (g : Fin (dim V) → W) : V →ₗ[F] W := Fintype.linearCombination F g ∘ₗ (coords (V := V)).toLinearMap

theorem ofRows_apply (g : Fin (dim V) → W) (v : V) : ofRows g v = ∑ i, coords v i • g i := rfl

@[simp] theorem ofRows_unit (g : Fin (dim V) → W) (i : Fin (dim V)) : ofRows g (unit i) = g i := by
  simp [ofRows_apply, unit, Pi.single_apply]

instance [Bits W] : Bits (V →ₗ[F] W) := .comap fun f i => f (unit i)

theorem len_linearMap [Bits W] : len (V →ₗ[F] W) = dim V * len W := len_fun.trans (by rw [Fintype.card_fin])

/-! ## Subspaces -/

/-- A subspace in coordinates. -/
def asCode (C : Submodule F V) : Code (dim V) := C.comap (coords (V := V)).symm.toLinearMap

theorem mem_asCode {C : Submodule F V} {c : Fin (dim V) → F} : c ∈ asCode C ↔ coords.symm c ∈ C := Iff.rfl

def generators (C : Submodule F V) (i : Fin (dim V)) : V := coords.symm (echelonRow (asCode C) i)

section
variable {C : Submodule F V} {c : V} {i j : Fin (dim V)}

theorem mem_pivots_asCode : i ∈ pivots (asCode C) ↔ ∃ c ∈ C, Leads (coords c) i := by
  simp [mem_pivots, mem_asCode, (coords (V := V)).surjective.exists]

theorem generators_mem (C : Submodule F V) (i : Fin (dim V)) : generators C i ∈ C := echelonRow_mem (asCode C) i

theorem generators_pivot (i : Fin (dim V)) (hj : j ∈ pivots (asCode C)) :
    coords (generators C i) j = if j = i then 1 else 0 := by
  simp [generators, echelonRow_pivot i hj]

theorem generators_eq (hc : c ∈ C) (h : ∀ j ∈ pivots (asCode C), coords c j = if j = i then 1 else 0) :
    generators C i = c := by
  rw [generators, echelonRow_eq (by simpa [mem_asCode] using hc) h, LinearEquiv.symm_apply_apply]

theorem sum_generators (hc : c ∈ C) : ∑ i, coords c i • generators C i = c :=
  coords.injective (by simpa [generators] using sum_echelonRow (C := asCode C) (c := coords c) (by simpa [mem_asCode]))

theorem span_generators (C : Submodule F V) : span F (Set.range (generators C)) = C :=
  le_antisymm (span_le.2 (Set.range_subset_iff.2 (generators_mem C))) fun _ hc =>
    sum_generators hc ▸ Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

end

instance : Bits (Submodule F V) := .comap generators

theorem len_subspace : len (Submodule F V) = dim V * (dim V * 6) :=
  len_fun.trans (by rw [Fintype.card_fin, Coordinates.len_eq])

instance [Faithful V] : Faithful (Submodule F V) :=
  ⟨fun C D h => by rw [← span_generators C, Faithful.inj (α := Fin (dim V) → V) h, span_generators]⟩

/-! ## Subspaces of a product -/

section Product
variable (X : Submodule F (U × V))

def left (i : Fin (dim U)) : Fin (dim (U × V)) := i.castAdd (dim V)
def right (j : Fin (dim V)) : Fin (dim (U × V)) := j.natAdd (dim U)

@[simp] theorem val_left (i : Fin (dim U)) : (left (V := V) i).val = i := rfl
@[simp] theorem val_right (j : Fin (dim V)) : (right (U := U) j).val = dim U + j := rfl
@[simp] theorem coords_left (p : U × V) (i) : coords p (left i) = coords p.1 i := Fin.append_left _ _ i
@[simp] theorem coords_right (p : U × V) (j) : coords p (right j) = coords p.2 j := Fin.append_right _ _ j

theorem forall_left_right {P : Fin (dim (U × V)) → Prop} : (∀ k, P k) ↔ (∀ i, P (left i)) ∧ ∀ j, P (right j) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h k => Fin.addCases (motive := P) h.1 h.2 k⟩

theorem leads_left (p : U × V) (i) : Leads (coords p) (left i) ↔ Leads (coords p.1) i := by
  have later (j : ℕ) : ¬ dim U + j < i := by omega
  simp only [Matrix.IsLeadingEntry, Matrix.replicateRow_apply, forall_left_right, Fin.lt_def, val_left, val_right,
    coords_left, later, false_imp_iff, implies_true, and_true]

theorem leads_right {p : U × V} {j} (h : Leads (coords p) (right j)) : p.1 = 0 ∧ Leads (coords p.2) j := by
  simp only [Matrix.IsLeadingEntry, Matrix.replicateRow_apply, forall_left_right, Fin.lt_def, val_left, val_right,
    coords_left, coords_right] at h
  exact ⟨coords.map_eq_zero_iff.1 (funext fun i => h.1.1 i (by omega)), fun k lt => h.1.2 k (by omega), h.2⟩

theorem generators_map_fst (i) : generators (X.map (.fst F U V)) i = (generators X (left i)).1 := by
  refine generators_eq ⟨_, generators_mem X _, rfl⟩ fun j hj => ?_
  obtain ⟨_, ⟨p, hp, rfl⟩, leads⟩ := mem_pivots_asCode.1 hj
  simpa [Fin.ext_iff] using generators_pivot (left i) (mem_pivots_asCode.2 ⟨p, hp, (leads_left p j).2 leads⟩)

theorem generators_right (j) : generators X (right j) = (0, generators (X.comap (.inr F U V)) j) := by
  refine generators_eq (generators_mem (X.comap (.inr F U V)) j) (forall_left_right.2 ⟨fun i _ => ?_, fun k hk => ?_⟩)
  · simp [Fin.ext_iff, show i.val ≠ dim U + j by omega]
  · obtain ⟨⟨u, v⟩, hp, leads⟩ := mem_pivots_asCode.1 hk
    obtain ⟨rfl, leads⟩ := leads_right leads
    simpa [Fin.ext_iff] using generators_pivot (C := X.comap (.inr F U V)) j (mem_pivots_asCode.2 ⟨v, hp, leads⟩)

/-- A linear map whose graph lies in `X`, wherever `X` has a value. -/
def asMap : U →ₗ[F] V := ofRows fun i => (generators X (left i)).2

theorem asMap_mem {X : Submodule F (U × V)} {u : U} {v : V} (h : (u, v) ∈ X) : (u, asMap X u) ∈ X := by
  suffices (u, asMap X u) = ∑ i, coords u i • generators X (left i) from
    this ▸ X.sum_mem fun i _ => X.smul_mem _ (generators_mem X _)
  refine Prod.ext ((sum_generators (C := X.map (.fst F U V)) (c := u) ⟨_, h, rfl⟩).symm.trans ?_) ?_
  · simp [Prod.fst_sum, generators_map_fst]
  · simp [Prod.snd_sum, asMap, ofRows_apply]

theorem asMap_eq {X : Submodule F (U × V)} {u : U} {v : V} (h : (u, v) ∈ X) (unique : ∀ v, (0, v) ∈ X → v = 0) :
    asMap X u = v :=
  sub_eq_zero.1 (unique _ (by simpa using X.sub_mem (asMap_mem h) h))

theorem left_mem_pivots {X : Submodule F (U × V)} {i} (h : i ∈ pivots (asCode (X.map (.fst F U V)))) :
    left i ∈ pivots (asCode X) := by
  obtain ⟨_, ⟨p, hp, rfl⟩, leads⟩ := mem_pivots_asCode.1 h
  exact mem_pivots_asCode.2 ⟨p, hp, (leads_left p i).2 leads⟩

/-- Of the values that `X` allows, `asMap` gives the reduced one. -/
theorem asMap_pivot {X : Submodule F (U × V)} {j} (h : j ∈ pivots (asCode (X.comap (.inr F U V)))) (u : U) :
    coords (asMap X u) j = 0 := by
  obtain ⟨v, hv, leads⟩ := mem_pivots_asCode.1 h
  have pivot : right j ∈ pivots (asCode X) := mem_pivots_asCode.2 ⟨(0, v), hv,
    forall_left_right.2 ⟨by simp, fun k lt => by simpa using leads.eq_zero (Nat.lt_of_add_lt_add_left lt)⟩,
    by simpa using leads.ne_zero⟩
  have zero (i) : coords (generators X (left i)).2 j = 0 := by
    simpa [Fin.ext_iff, show dim U + j ≠ i.val by omega] using generators_pivot (left i) pivot
  simp [asMap, ofRows_apply, Finset.sum_apply, zero]

end Product

/-! ## Reduction modulo a subspace -/

/-- Subtract the element of `C` that has the same entries at the pivots. -/
def reduce (C : Submodule F V) : V →ₗ[F] V := .id - ofRows (generators C)

theorem sub_reduce_mem (C : Submodule F V) (v : V) : v - reduce C v ∈ C := by
  simpa [reduce, ofRows_apply] using C.sum_mem (t := univ) fun i _ => C.smul_mem (coords v i) (generators_mem C i)

theorem reduce_eq_zero {C : Submodule F V} {v : V} : reduce C v = 0 ↔ v ∈ C :=
  ⟨fun h => by simpa [h] using sub_reduce_mem C v, fun h => by simp [reduce, ofRows_apply, sum_generators h]⟩

end EKEM
