import EKEM.Scheme.Lists
import EKEM.Background.Echelon
import Shared.LinearAlgebra.Subspaces

/-! # The first object of a ciphertext determines `V` and its orthogonal complement -/

noncomputable section
namespace EKEM
open Matrix Module Finset

theorem append_dotProduct_append {a b : ℕ} (u u' : Fin a → F) (v v' : Fin b → F) :
    Fin.append u v ⬝ᵥ Fin.append u' v' = u ⬝ᵥ u' + v ⬝ᵥ v' := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem append_eq_append {a b : ℕ} {u u' : Fin a → F} {v v' : Fin b → F} :
    Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v' :=
  ((Fin.appendEquiv a b).injective.eq_iff (a := (u, v)) (b := (u', v'))).trans Prod.ext_iff

theorem isLinear_append {V : Type} [AddCommGroup V] [Module F V] {a b : ℕ} {f : V → Fin a → F} {g : V → Fin b → F}
    (hf : IsLinearMap F f := by constructor <;> simp [add_comm])
    (hg : IsLinearMap F g := by constructor <;> simp [add_comm]) :
    IsLinearMap F fun v => Fin.append (f v) (g v) := by
  constructor <;> refine fun _ _ => funext (Fin.addCases (fun i => ?_) fun i => ?_) <;>
    simp only [Pi.add_apply, Pi.smul_apply, Fin.append_left, Fin.append_right, hf.1, hf.2, hg.1, hg.2]

theorem isLinear_pairRow : IsLinearMap F fun u : (Block × Block) × F => pairRow u.1 :=
  isLinear_append isLinear_append isLinear_append

theorem pairRow_injective : Function.Injective pairRow := fun u v h => by
  simp only [pairRow, append_eq_append, neg_inj] at h
  exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)

/-- The row whose dot product with `pairRow u` is `pairDot u v`. -/
def dualRow (v : Block × Block) : Fin (G + G) → F := Fin.append (Fin.append v.1.2 (-v.2.2)) (Fin.append v.1.1 v.2.1)

theorem isLinear_dualRow : IsLinearMap F fun u : (Block × Block) × F => dualRow u.1 :=
  isLinear_append isLinear_append isLinear_append

theorem dualRow_bijective : Function.Bijective dualRow := by
  refine ⟨fun u v h => ?_, fun y => ?_⟩
  · simp only [dualRow, append_eq_append, neg_inj] at h
    exact Prod.ext (Prod.ext h.2.1 h.1.1) (Prod.ext h.2.2 h.1.2)
  · obtain ⟨⟨z, x⟩, rfl⟩ := (Fin.appendEquiv G G).surjective y
    obtain ⟨⟨z, z'⟩, rfl⟩ := (Fin.appendEquiv w w).surjective z
    obtain ⟨⟨x, x'⟩, rfl⟩ := (Fin.appendEquiv w w).surjective x
    exact ⟨((x, z), x', -z'), by rw [dualRow, neg_neg]; rfl⟩

theorem pairDot_eq (u v : Block × Block) : pairDot u v = pairRow u ⬝ᵥ dualRow v := by
  simp only [pairDot, blockDot, pairRow, dualRow, append_dotProduct_append, dotProduct_neg, neg_dotProduct]
  ring

/-- A space of dimension `G` in which the number is a function of the two blocks. -/
def Relation.IsGraph (X : Relation) : Prop := finrank F X = G ∧ ∀ τ, (0, τ) ∈ X → τ = 0

theorem Relation.IsGraph.eq {X : Relation} (h : X.IsGraph) {u v} (hu : u ∈ X) (hv : v ∈ X) (eq : u.1 = v.1) : u = v :=
  Prod.ext eq (sub_eq_zero.1 (h.2 _ (sub_eq_zero.2 eq ▸ X.sub_mem hu hv)))

theorem finrank_image {V W : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] [AddCommGroup W] [Module F W]
    {f : V → W} (hf : IsLinearMap F f) {X : Submodule F V} (inj : Set.InjOn f X) :
    finrank F (image f X) = finrank F X := by
  have zero : X ⊓ LinearMap.ker (hf.mk' f) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun u hu => inj hu.1 X.zero_mem (Eq.trans hu.2 (map_zero (hf.mk' f)).symm)
  rw [← X.finrank_map_add_finrank_inf_ker (hf.mk' f), zero, finrank_bot, ← image_eq_map]
  rfl

variable {S S' : Spaces}

theorem Spaces.Valid.V (h : S.Valid) : S.V.IsGraph := h.isGraph _ (by simp)
theorem Spaces.Valid.Vperp (h : S.Valid) : S.Vperp.IsGraph := h.isGraph _ (by simp)
theorem Spaces.Valid.Γ (h : S.Valid) : S.Γ.IsGraph := h.isGraph _ (by simp)

namespace FirstObject

/-- The pairs of `V` as rows, without their numbers. -/
def rows (V : Relation) : Code (G + G) := image (fun u => pairRow u.1) V

def basis (V : Relation) (i : Fin (G + G)) : (Block × Block) × F :=
  Classical.epsilon fun u => u ∈ V ∧ ∀ j ∈ pivots (rows V), pairRow u.1 j = if j = i then 1 else 0

def θ (V Vperp : Relation) : Block × Block :=
  Classical.epsilon fun θ => (∀ j ∈ pivots (rows V), pairRow θ j = 0) ∧ ∀ u ∈ Vperp, pairDot u.1 θ = u.2

def symbols (V Vperp : Relation) : List F :=
  (pivots (rows V)).sort.flatMap (fun i => entries (pairRow (basis V i).1) (pivots (rows V))ᶜ ++ [(basis V i).2]) ++
    entries (pairRow (θ V Vperp)) (pivots (rows V))ᶜ

theorem encode_eq (V Vperp : Relation) :
    encodeV V Vperp = encodeSet (G + G) (pivots (rows V)) ++ encodeSymbols (symbols V Vperp) := rfl

variable {V : Relation}

theorem card_pivots_rows (h : V.IsGraph) : #(pivots (rows V)) = G := by
  rw [card_pivots, rows, finrank_image isLinear_pairRow fun u hu v hv eq => h.eq hu hv (pairRow_injective eq), h.1]

theorem exists_mem (V : Relation) (y : Fin (G + G) → F) : ∃ u ∈ V, ∀ j ∈ pivots (rows V), pairRow u.1 j = y j := by
  obtain ⟨_, hc, h⟩ := exists_of_pivots (rows V) y
  obtain ⟨u, hu, rfl⟩ := (mem_image isLinear_pairRow).1 hc
  exact ⟨u, hu, h⟩

/-- An element of `V` is determined by its entries at the pivots. -/
theorem eq_of_mem (h : V.IsGraph) {u v} (hu : u ∈ V) (hv : v ∈ V)
    (same : ∀ j ∈ pivots (rows V), pairRow u.1 j = pairRow v.1 j) : u = v :=
  h.eq hu hv <| pairRow_injective <|
    eq_of_pivots ((mem_image isLinear_pairRow).2 ⟨u, hu, rfl⟩) ((mem_image isLinear_pairRow).2 ⟨v, hv, rfl⟩) same

theorem basis_spec (V : Relation) (i : Fin (G + G)) :
    basis V i ∈ V ∧ ∀ j ∈ pivots (rows V), pairRow (basis V i).1 j = if j = i then 1 else 0 :=
  Classical.epsilon_spec (exists_mem V fun j => if j = i then 1 else 0)

theorem sum_basis (h : V.IsGraph) {u} (hu : u ∈ V) : ∑ i ∈ pivots (rows V), pairRow u.1 i • basis V i = u := by
  refine eq_of_mem h (V.sum_mem fun i _ => V.smul_mem _ (basis_spec V i).1) hu fun j hj => ?_
  have entry (i) : isLinear_pairRow.mk' _ (basis V i) j = if j = i then 1 else 0 := (basis_spec V i).2 j hj
  change isLinear_pairRow.mk' _ _ j = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, entry]
  simp [hj]

theorem θ_spec (h : S.Valid) :
    (∀ j ∈ pivots (rows S.V), pairRow (θ S.V S.Vperp) j = 0) ∧ ∀ u ∈ S.Vperp, pairDot u.1 (θ S.V S.Vperp) = u.2 := by
  -- The numbers on `Vperp` are given by some vector, from which we subtract an element of `V`.
  obtain ⟨y, hy⟩ := dualRow_bijective.2 fun i => if i ∈ pivots (rows S.Vperp) then (basis S.Vperp i).2 else 0
  have number (u) (hu : u ∈ S.Vperp) : pairDot u.1 y = u.2 := by
    refine .trans ?_ (congrArg (LinearMap.snd F _ _) (sum_basis h.Vperp hu))
    rw [map_sum]
    simp [pairDot_eq, hy, dotProduct]
  obtain ⟨v, hv, same⟩ := exists_mem S.V (pairRow y)
  refine Classical.epsilon_spec (p := fun θ => (∀ j ∈ _, pairRow θ j = 0) ∧ ∀ u ∈ S.Vperp, pairDot u.1 θ = u.2)
    ⟨y - v.1, fun j hj => ?_, fun u hu => ?_⟩
  · exact (congrFun (map_sub (isLinear_pairRow.mk' _) (y, 0) v) j).trans (sub_eq_zero.2 (same j hj).symm)
  · have zero := h.orthogonal v hv u hu
    rw [← number u hu]
    simp only [pairDot, blockDot, Prod.fst_sub, Prod.snd_sub, dotProduct_sub] at zero ⊢
    rw [dotProduct_comm v.1.1.1, dotProduct_comm v.1.1.2, dotProduct_comm v.1.2.1, dotProduct_comm v.1.2.2] at zero
    linear_combination -zero

/-- By its dimension, `Vperp` is the whole orthogonal complement. -/
theorem mem_Vperp (h : S.Valid) {u} :
    u ∈ S.Vperp ↔ (∀ v ∈ S.V, pairDot v.1 u.1 = 0) ∧ pairDot u.1 (θ S.V S.Vperp) = u.2 := by
  refine ⟨fun hu => ⟨fun v hv => h.orthogonal v hv u hu, (θ_spec h).2 u hu⟩, fun ⟨orthogonal, number⟩ => ?_⟩
  have perp {y} (hy : ∀ v ∈ S.V, pairDot v.1 y = 0) : dualRow y ∈ (rows S.V).perp :=
      Submodule.mem_perp.2 fun _ mem => by
    obtain ⟨v, hv, rfl⟩ := (mem_image isLinear_pairRow).1 mem
    exact pairDot_eq .. ▸ hy v hv
  have all : image (fun u => dualRow u.1) S.Vperp = (rows S.V).perp := by
    refine Submodule.eq_of_le_of_finrank_eq (fun _ mem => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := (mem_image isLinear_dualRow).1 mem
      exact perp fun v hv => h.orthogonal v hv y hy
    · rw [finrank_image isLinear_dualRow fun u hu v hv eq => h.Vperp.eq hu hv (dualRow_bijective.1 eq), h.Vperp.1,
        Submodule.finrank_perp, ← card_pivots, card_pivots_rows h.V, Fintype.card_fin, Nat.add_sub_cancel]
  obtain ⟨v, hv, eq⟩ := (mem_image isLinear_dualRow).1 (all ▸ perp orthogonal)
  have eq := dualRow_bijective.1 eq
  rwa [← Prod.ext eq (by rw [← number, ← (θ_spec h).2 v hv, eq])]

theorem length_symbols (h : V.IsGraph) (Vperp : Relation) : (symbols V Vperp).length = 10246400 := by
  simp only [symbols, List.length_append, length_flatMap_sort, length_entries, List.length_singleton, sum_const,
    card_compl, card_pivots_rows h, Fintype.card_fin, smul_eq_mul]
  rw [G_eq]

theorem length_encode (h : V.IsGraph) (Vperp : Relation) : (encodeV V Vperp).length = 8 * 6831734 := by
  rw [encode_eq, List.length_append, length_encodeSet, length_encodeSymbols, length_symbols h, G_eq]

theorem le_of_encode_eq (h : S.Valid) (h' : S'.Valid) (eq : encodeV S.V S.Vperp = encodeV S'.V S'.Vperp) :
    S.V ≤ S'.V ∧ θ S.V S.Vperp = θ S'.V S'.Vperp := by
  rw [encode_eq, encode_eq] at eq
  obtain ⟨set, eq⟩ := List.append_inj eq (by simp only [length_encodeSet])
  have hP := encodeSet_inj set (fun j _ => j.2) fun j _ => j.2
  have eq := encodeSymbols_inj eq (by rw [length_symbols h.V, length_symbols h'.V])
  rw [symbols, symbols, ← hP] at eq
  obtain ⟨eq, last⟩ := List.append_inj' eq (by simp only [length_entries])
  have glue {u v} (inside : ∀ j ∈ pivots (rows S.V), pairRow u j = pairRow v j)
      (outside : entries (pairRow u) (pivots (rows S.V))ᶜ = entries (pairRow v) (pivots (rows S.V))ᶜ) : u = v :=
    pairRow_injective (funext fun j => (em _).elim (inside j) fun hj => entries_inj.1 outside j (mem_compl.2 hj))
  refine ⟨fun u hu => ?_, glue (fun j hj => by rw [(θ_spec h).1 j hj, (θ_spec h').1 j (hP ▸ hj)]) last⟩
  rw [← sum_basis h.V hu]
  refine S'.V.sum_mem fun i hi => S'.V.smul_mem _ ?_
  obtain ⟨row, number⟩ := List.append_inj' (eq_of_flatMap_eq eq (by simp) i (by simpa)) rfl
  rw [Prod.ext (glue (fun j hj => by rw [(basis_spec _ i).2 j hj, (basis_spec _ i).2 j (hP ▸ hj)]) row)
    (List.cons.inj number).1]
  exact (basis_spec _ i).1

theorem encode_inj (h : S.Valid) (h' : S'.Valid) (eq : encodeV S.V S.Vperp = encodeV S'.V S'.Vperp) :
    S.V = S'.V ∧ S.Vperp = S'.Vperp := by
  obtain ⟨le, same⟩ := le_of_encode_eq h h' eq
  have hV := le_antisymm le (le_of_encode_eq h' h eq.symm).1
  exact ⟨hV, SetLike.ext fun u => by rw [mem_Vperp h, mem_Vperp h', same, hV]⟩

end FirstObject
end EKEM
