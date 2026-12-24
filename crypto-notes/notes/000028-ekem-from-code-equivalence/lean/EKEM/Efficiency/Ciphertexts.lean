import EKEM.Efficiency.Reading

/-! # Decoding a ciphertext -/

noncomputable section
namespace EKEM
open Complexity Finset
set_option synthInstance.maxSize 2048

variable {α : Type} [Bits α] {a : ℕ} {S : α → Spaces}

theorem injective_withNumber {m : ℕ} {f : (Block × Block) × F →ₗ[F] Fin m → F} (inj : ∀ u v, f u = f v → u.1 = v.1) :
    Function.Injective (f.prod (.snd F _ _)) :=
  fun u v h => Prod.ext (inj u v (Prod.mk.inj h).1) (Prod.mk.inj h).2

namespace FirstObject

theorem straight_read (valid : ∀ x, (S x).Valid) (h : StraightString (fun x => encodeV (S x).V (S x).Vperp) a 0) :
    Straight (fun x => ((S x).V, (S x).Vperp)) (2 ^ 54) := by
  obtain ⟨P, symbols⟩ := (h.congr fun _ => encode_eq _ _).split fun _ => length_encodeSet _
  have P := P.readSet fun _ i _ => i.2
  have card (x) := card_pivots_rows (valid x).V
  have card' (x) := card_compl_eq (card x) rfl
  let row (x) (i : Fin G) := basis (S x).V ((pivots (rows (S x).V)).orderEmbOfFin (card x) i)
  let e' (x) := (pivots (rows (S x).V))ᶜ.orderEmbOfFin (card' x)
  let places : List ((Fin G × Fin G ⊕ Fin G) ⊕ Fin G) :=
    (List.finRange G).flatMap (fun i => (List.finRange G).map (fun j => .inl (.inl (i, j))) ++ [.inl (.inr i)]) ++
      (List.finRange G).map .inr
  have data := StraightString.readSymbols (places := places)
    (v := fun x => Sum.elim (Sum.elim (fun p => pairRow (row x p.1).1 (e' x p.2)) fun i => (row x i).2)
      fun j => pairRow (θ (S x).V (S x).Vperp) (e' x j))
    (symbols.congr fun x => by
      simp only [places, FirstObject.symbols, entries, ← listMap_orderEmbOfFin_finRange _ (card x),
        ← listMap_orderEmbOfFin_finRange _ (card' x), List.flatMap_map, List.map_map, List.map_append, List.map_flatMap]
      rfl)
  have few : places.length = G * (G + 1) + G := by simp [places]
  have matrix := P.merge (fun x j i => pairRow (row x i).1 j) card card'
    ((Straight.const fun j i : Fin G => if j = i then (1 : F) else 0).congr fun x => funext₂ fun j i => by
      simp only [row, (basis_spec _ _).2 _ (orderEmbOfFin_mem _ _ _), OrderEmbedding.eq_iff_eq])
    ((data.then_free fun d j i => d (.inl (.inl (i, j)))).congr fun x => funext₂ fun _ _ => ite_eq_left (by simp [places]))
  have τ : Straight (fun x i => (row x i).2) _ :=
    (data.then_free fun d i => d (.inl (.inr i))).congr fun x => funext fun _ => ite_eq_left (by simp [places])
  have hθ := P.merge (fun x => pairRow (θ (S x).V (S x).Vperp)) card card'
    ((Straight.const 0).congr fun x => funext fun j => ((θ_spec (valid x)).1 _ (orderEmbOfFin_mem _ _ _)).symm)
    ((data.then_free fun d j => d (.inr j)).congr fun x => funext fun _ => ite_eq_left (by simp [places]))
  have spans (x) : Submodule.span F (Set.range (row x)) = (S x).V :=
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => (basis_spec _ _).1)) fun u hu =>
      sum_basis (valid x).V hu ▸ Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ <| Submodule.subset_span <|
        ((range_orderEmbOfFin _ (card x)).ge hi).imp fun _ eq => congrArg (basis (S x).V) eq
  have written : Straight (fun x => inRows isLinear_pairRow (S x).V) _ :=
    ((matrix.pair τ).then_free fun p i => (fun j => p.1 j i, p.2 i)).span.congr fun x => by
      conv_rhs => rw [inRows, ← spans, Submodule.map_span, ← Set.range_comp]
      rfl
  have V := (written.comap (.const _)).congr fun x =>
    Submodule.comap_map_eq_of_injective (injective_withNumber fun _ _ h => pairRow_injective h) _
  have code : Straight (fun x => rows (S x).V) _ :=
    written.map_fst.congr fun _ => (Submodule.map_comp _ _ _).symm.trans (image_eq_map _ _).symm
  have Vperp := ((code.dual (by add_up)).mapSubspace
      ((Straight.const .id).prodLinear (hθ.ofRows (V := Fin (G + G) → F)))).comap
    (.const ((isLinear_dualRow.mk' _).prod (.snd F _ _)))
  refine (V.pair (Vperp.congr fun x => Submodule.ext fun u => ?_)).mono (by add_up [few])
  have value : ofRows (V := Fin (G + G) → F) (pairRow (θ (S x).V (S x).Vperp)) (dualRow u.1) =
      pairDot u.1 (θ (S x).V (S x).Vperp) :=
    ((dotProduct_comm _ _).trans (pairDot_eq _ _).symm).trans (by simp [pairDot, blockDot, dotProduct_comm, add_comm])
  have perp : dualRow u.1 ∈ (rows (S x).V).dual ↔ ∀ v ∈ (S x).V, pairDot v.1 u.1 = 0 := by
    rw [rows, show image (fun u => pairRow u.1) (S x).V = _ from image_eq_map (isLinear_pairRow.mk' _) _]
    simp only [pairDot_eq]
    exact Set.forall_mem_image
  rw [mem_Vperp (valid x), ← value, ← perp]
  exact ⟨fun ⟨y, hy, eq⟩ => by obtain ⟨rfl, eq⟩ := Prod.mk.inj eq; exact ⟨hy, eq⟩, fun h => ⟨_, h.1, Prod.ext rfl h.2⟩⟩

end FirstObject

namespace SecondObject

theorem straight_read (valid : ∀ x, (S x).Valid) (h : StraightString (fun x => encodeΓ (S x).Γ) a 0) :
    Straight (fun x => (S x).Γ) (2 ^ 50) := by
  obtain ⟨P, symbols⟩ := (h.congr fun _ => encode_eq _).split fun _ => length_encodeSet _
  have P := (P.readSet fun _ i _ => i.2).compl.congr fun _ => compl_compl _
  let M (x) (i j : Fin G) := newZ (kept (S x).Γ) (basis (S x).Γ i) j
  let places : List (Fin G × Fin G ⊕ Fin G) :=
    (List.finRange G).flatMap (fun i => (Finset.sort {j | i ≤ j}).map fun j => .inl (i, j)) ++ .ofFn .inr
  have data := StraightString.readSymbols (places := places)
    (v := fun x => Sum.elim (fun p => M x p.1 p.2) fun i => (basis (S x).Γ i).2)
    (symbols.congr fun x => by
      simp only [places, SecondObject.symbols, entries, List.map_map, List.map_append, List.map_flatMap, List.map_ofFn]
      rfl)
  have few : places.length ≤ G * G + G := by
    simp only [places, List.length_append, length_flatMap_finRange, List.length_map, length_sort, List.length_ofFn]
    gcongr
    exact (sum_le_sum fun i _ => card_le_univ _).trans (by simp)
  have rows : Straight (fun x (i : Fin G) => (fun j => if j = i then (1 : F) else 0, M x i, (basis (S x).Γ i).2)) _ :=
    (data.then_free fun d i => (fun j => if j =
      i then (1 : F) else 0, fun j => d (.inl (min i j, max i j)), d (.inr i))).congr
      fun x => funext fun i => Prod.ext rfl <| Prod.ext (funext fun j => by
        rcases le_total i j with le | le <;> simp [places, le, M, symmetric (valid x) i j]) (ite_eq_left (by simp [places]))
  have L := straight_newCoordinates.comp P
  refine ((rows.span.comap L).congr fun x => ?_).mono (by simp only [G_eq] at few; add_up)
  have spans : Submodule.span F (Set.range (basis (S x).Γ)) = (S x).Γ :=
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => (basis_spec (valid x) _).1)) fun u hu =>
      (Submodule.mem_span_range_iff_exists_fun F).2 ⟨_, sum_basis (valid x) hu⟩
  refine (congrArg _ ?_).trans ((Submodule.comap_map_eq_of_injective (fun u v eq => ?_) _).trans spans)
  · rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (fun g => Submodule.span F (Set.range g))
      (funext fun i => Prod.ext (funext (basis_spec (valid x) i).2).symm rfl)
  · exact Prod.ext (eq_of_coordinates (congrArg (·.1) eq) (congrArg (·.2.1) eq)) (congrArg (·.2.2) eq)

end SecondObject

theorem straight_readSpaces (valid : ∀ x, (S x).Valid) (h : StraightString (fun x => (S x).encode) a 0) :
    Straight (fun x => (((S x).V, (S x).Vperp), (S x).Γ)) (2 ^ 54 + 2 ^ 50) :=
  have both := h.split fun x => FirstObject.length_encode (valid x).V _
  (FirstObject.straight_read valid both.1).pair (SecondObject.straight_read valid both.2)

end EKEM
