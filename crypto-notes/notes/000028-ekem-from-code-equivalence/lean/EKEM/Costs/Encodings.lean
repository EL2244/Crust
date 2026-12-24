import EKEM.Costs.Symbols
import EKEM.Scheme.KeyEncoding
import EKEM.Scheme.CiphertextEncoding

/-! # The cost of encoding a public key and a ciphertext -/

noncomputable section
namespace EKEM
open Complexity Finset
set_option synthInstance.maxSize 2048

variable {m k : ℕ}

theorem Straight.pivotSet {α : Type} [Bits α] {s : ℕ} {C : α → Code m} (hC : Straight C s) :
    Straight (fun x => EKEM.pivots (C x)) (s + (7 * m + 64)) :=
  hC.pivots

theorem card_compl_eq {S : Finset (Fin m)} {l : ℕ} (h : #S = k) (sum : m = k + l) : #Sᶜ = l := by
  rw [card_compl, Fintype.card_fin]; omega

theorem sort_filter (S : Finset (Fin m)) (p : Fin m → Prop) [DecidablePred p] :
    (S.filter p).sort = S.sort.filter (p ·) := by
  simp [sort_eq_filter, Bool.and_comm]

theorem straight_encodeKey :
    StraightString (fun pk : {pk : PublicKey // pk.Valid} => pk.1.encode) (8 * 26764026) (2 ^ 43) := by
  have key := Straight.free fun pk : {pk : PublicKey // pk.Valid} => pk.1
  have P := key.then_free (·.P)
  have T : Straight (β := Fin R → Fin R → F) _ _ := key.then_free (·.T)
  have t := key.then_free (·.t)
  have card (pk : {pk : PublicKey // pk.Valid}) := pk.2.card_pivots
  have card' (pk) := card_compl_eq (card pk) (add_assoc half w w)
  have data := ((T.submatrix P P card card).pair (T.submatrix P P.compl card card')).pair
    ((P.along t card).pair (P.compl.along t card'))
  have symbols := data.encodeSymbols (f := fun pk : {pk : PublicKey // pk.Valid} => pk.1.symbols)
    ((((Laid.flatMap (.finRange half) fun i => .map ((List.finRange half).filter (i < ·)) fun d j => d.1.1 i j).append
      (.flatMap (.finRange half) fun i => .map (.finRange G) fun d j => d.1.2 i j)).append
      (.map (.finRange half) fun d j => d.2.1 j)).append (.map (.finRange G) fun d j => d.2.2 j))
    (fun pk => by
      simp only [PublicKey.symbols, entries, sort_filter, ← listMap_orderEmbOfFin_finRange _ (card pk),
        ← listMap_orderEmbOfFin_finRange _ (card' pk), List.flatMap_map, List.filter_map, List.map_map,
        Function.comp_def, OrderEmbedding.lt_iff_lt])
    fun pk => PublicKey.length_symbols (card pk)
  have seed := (key.then_free fun pk (i : Fin 512) => padded pk.seed i).first.congr fun pk =>
      first_padded pk.2.length_seed
  have whole := ((((StraightString.const (binary 8 1 ++ setByte)).append seed).append
    (P.encodeSet (half + w) (by add_up))).append symbols).congr fun pk => pk.1.encode_eq.symm
  exact whole.cast (by add_up [List.length_append, setByte.eq_1, length_binary]) (by add_up)

/-! ## Ciphertexts -/

instance : Bits Spaces := .comap fun S => (S.V, S.Vperp, S.Γ)

theorem len_spaces : len Spaces = len (Relation × Relation × Relation) := rfl

abbrev ValidSpaces : Type := {S : Spaces // S.Valid}

theorem straight_spaces : Straight (fun S : ValidSpaces => (S.1.V, S.1.Vperp, S.1.Γ)) 0 :=
  .free _ fun j => bit_mem_inputs (α := ValidSpaces) j

namespace FirstObject
variable {S : Spaces}

/-- A space in the coordinates `f`, with its numbers. -/
abbrev inRows {f : (Block × Block) × F → Fin m → F} (hf : IsLinearMap F f) (X : Relation) :
    Submodule F ((Fin m → F) × F) :=
  X.map ((hf.mk' f).prod (.snd F _ _))

theorem asMap_inRows {f : (Block × Block) × F → Fin m → F} (hf : IsLinearMap F f) (inj : ∀ u, f u = f 0 → u.1 = 0)
    {X : Relation} (hX : X.IsGraph) {u} (hu : u ∈ X) : asMap (inRows hf X) (f u) = u.2 :=
  asMap_eq ⟨u, hu, rfl⟩ fun τ ⟨v, hv, eq⟩ => by
    obtain ⟨zero, rfl⟩ := Prod.mk.inj eq
    exact congrArg Prod.snd (hX.eq hv X.zero_mem (inj v (zero.trans (hf.mk' f).map_zero.symm)))

theorem echelonRow_rows (V : Relation) (i) : echelonRow (rows V) i = pairRow (basis V i).1 :=
  echelonRow_eq ((mem_image isLinear_pairRow).2 ⟨_, (basis_spec V i).1, rfl⟩) (basis_spec V i).2

/-- Each column of the echelon basis of `V` gives an element of `Vperp`, whose number is an entry of `θ`. -/
theorem pairRow_θ (h : S.Valid) (j) : asMap (inRows isLinear_dualRow S.Vperp)
    (Pi.single j 1 - fun i => echelonRow (rows S.V) i j) = pairRow (θ S.V S.Vperp) j := by
  obtain ⟨u, hu⟩ := dualRow_bijective.2 (Pi.single j 1 - fun i => echelonRow (rows S.V) i j)
  have dot (v) : pairDot v u = pairRow v j - (∑ i, pairRow v i • echelonRow (rows S.V) i) j := by
    rw [pairDot_eq, hu, dotProduct_sub, dotProduct_single, mul_one, Finset.sum_apply]
    rfl
  rw [← hu]
  refine asMap_inRows (u := (u, pairRow (θ S.V S.Vperp) j)) isLinear_dualRow (fun _ eq =>
    dualRow_bijective.1 eq) h.Vperp
    ((mem_Vperp h).2 ⟨fun v hv => ?_, ?_⟩)
  · rw [dot, sum_echelonRow (C := rows S.V) ((mem_image isLinear_pairRow).2 ⟨v, hv, rfl⟩), sub_self]
  · rw [show pairDot u (θ S.V S.Vperp) = pairDot (θ S.V S.Vperp) u
      by simp [pairDot, blockDot, dotProduct_comm, add_comm],
      dot, sum_eq_zero, Pi.zero_apply, sub_zero]
    intro i _
    by_cases hi : i ∈ pivots (rows S.V)
    · rw [(θ_spec h).1 i hi, zero_smul]
    · rw [echelonRow_of_notMem hi, smul_zero]

theorem straight_encode : StraightString (fun S : ValidSpaces => encodeV S.1.V S.1.Vperp) (8 * 6831734)
    (14 * 9514 ^ 3) := by
  let both (S : ValidSpaces) : Submodule F ((Fin (G + G) → F) × F) × Submodule F ((Fin (G + G) → F) × F) :=
    (inRows isLinear_pairRow S.1.V, inRows isLinear_dualRow S.1.Vperp)
  have first : Straight both _ := ((straight_spaces.then_free (·.1)).mapSmall (.const _) fun S => S.2.V.1.le).pair
    ((straight_spaces.then_free (·.2.1)).mapSmall (.const _) fun S => S.2.Vperp.1.le)
  refine (first.stageString (t := 2 ^ 39) fun _ input => ?_).mono (by add_up)
  have code : Straight (fun S : ValidSpaces => rows S.1.V) _ := (input.then_free (·.1)).map_fst.congr fun S =>
    (Submodule.map_comp _ _ _).symm.trans (image_eq_map _ _).symm
  have P := code.pivotSet
  have M : Straight (fun S : ValidSpaces => echelonRow (rows S.1.V)) _ := code.generators
  have τ := (input.then_free (·.1)).asMap.applyMany M
  have θ := (input.then_free (·.2)).asMap.applyMany <|
    (Straight.const fun j => (Pi.single j 1 : Fin (G + G) → F)).entrywise (M.then_free fun M j i => M i j)
      (h := fun S j => Pi.single j 1 - fun i => echelonRow (rows S.1.V) i j) (· - ·) fun _ _ _ => rfl
  have card (S : ValidSpaces) := card_pivots_rows S.2.V
  have card' (S) := card_compl_eq (card S) rfl
  have data := (M.submatrix P P.compl card card').pair ((P.along τ card).pair (P.compl.along θ card'))
  have encoded := data.encodeSymbols (f := fun S : ValidSpaces => symbols S.1.V S.1.Vperp)
    ((Laid.flatMap (.finRange G) fun i => (Laid.map (.finRange G) fun d j => d.1 i j).append
      (.map [i] fun d j => d.2.1 j)).append (.map (.finRange G) fun d j => d.2.2 j))
    (fun S => by
      simp only [both, pairRow_θ S.2]
      simp only [symbols, entries, ← listMap_orderEmbOfFin_finRange _ (card S),
        ← listMap_orderEmbOfFin_finRange _ (card' S), List.flatMap_map, List.map_map, Function.comp_def,
        echelonRow_rows, List.map_cons, List.map_nil,
        fun i => asMap_inRows isLinear_pairRow (fun _ eq => pairRow_injective eq) S.2.V (basis_spec _ i).1])
    fun S => length_symbols S.2.V _
  have whole := ((P.encodeSet _ le_rfl).append encoded).congr fun S => (encode_eq S.1.V S.1.Vperp).symm
  exact whole.cast (by add_up) (by add_up)

end FirstObject

namespace SecondObject

theorem isLinear_newZ (P : Finset (Fin G)) : IsLinearMap F (newZ P) := by
  constructor <;> intro x y <;> funext j <;> by_cases h : j ∈ P <;>
    simp [newZ, h, isLinear_X.map_add, isLinear_X.map_smul, isLinear_Z.map_add, isLinear_Z.map_smul, add_comm]

/-- The coordinates in which `Γ` is written, and its number. -/
def newCoordinates (P : Finset (Fin G)) : (Block × Block) × F →ₗ[F] (Fin G → F) × (Fin G → F) × F :=
  (newX P).prod (((isLinear_newZ P).mk' _).prod (.snd F _ _))

theorem newCoordinates_apply (P u) : newCoordinates P u = (newX P u, newZ P u, u.2) := rfl

theorem straight_newCoordinates : Straight newCoordinates (2 ^ 30) := by
  have P := Straight.free fun P : Finset (Fin G) => P
  have first := P.piecewise newX X Z newX_apply
  have second := P.piecewise (fun P => (isLinear_newZ P).mk' _) Z (fun u j => -X u j) newZ.eq_1
  have all := first.prodLinear (second.prodLinear (.const (.snd F (Block × Block) F)))
  exact (all.congr fun P => (newCoordinates.eq_1 P).symm).mono (by add_up)

theorem asMap_newCoordinates {S : Spaces} (h : S.Valid) (i : Fin G) :
    asMap (S.Γ.map (newCoordinates (kept S.Γ))) (unit (V := Fin G → F) i) =
      (newZ (kept S.Γ) (basis S.Γ i), (basis S.Γ i).2) := by
  refine asMap_eq ⟨_, (basis_spec h i).1, ?_⟩ fun v ⟨u, hu, eq⟩ => ?_
  · rw [newCoordinates_apply, unit_vector, show newX _ _ = Pi.single i 1 from
      funext fun j => ((basis_spec h i).2 j).trans (Pi.single_apply ..).symm]
  · rw [injOn_newX h hu S.Γ.zero_mem ((congrArg Prod.fst eq).trans (map_zero (newX _)).symm), map_zero] at eq
    exact (congrArg Prod.snd eq).symm

theorem straight_encode : StraightString (fun S : ValidSpaces => encodeΓ S.1.Γ) (8 * 3416934) (10 * 9514 ^ 3) := by
  have small (S : ValidSpaces) := S.2.Γ.1.le
  have Γ : Straight (fun S : ValidSpaces => S.1.Γ) 0 := (straight_spaces.then_free (·.2.2) :)
  have P := (Γ.mapSmall (.const (isLinear_X.mk' _)) small).pivotSet.congr (g := fun S : ValidSpaces => kept S.1.Γ)
    fun S => congrArg pivots (image_eq_map (isLinear_X.mk' _) S.1.Γ).symm
  refine ((Γ.pair P).stageString (t := 13 * 9514 ^ 3 / 2) fun _ input => ?_).mono (by add_up)
  have Γ := input.then_free (·.1)
  have P := input.then_free (·.2)
  dsimp only at Γ P
  have data : Straight (fun (S : ValidSpaces) (i : Fin G) =>
      (newZ (kept S.1.Γ) (basis S.1.Γ i), (basis S.1.Γ i).2)) _ :=
    (Γ.mapSmall (straight_newCoordinates.comp P) small).asMap.rows.congr fun S => funext (asMap_newCoordinates S.2)
  have encoded := data.encodeSymbols (f := fun S : ValidSpaces => symbols S.1.Γ)
    ((Laid.flatMap (.finRange G) fun i => .map (Finset.sort {j | i ≤ j}) fun d j => (d i).1 j).append
      (.map (.finRange G) fun d i => (d i).2)) (fun S => by simp only [symbols, entries, List.ofFn_eq_map])
    fun _ => length_symbols _
  have whole := ((P.compl.encodeSet _ le_rfl).append encoded).congr fun S => (encode_eq S.1.Γ).symm
  exact whole.cast (by add_up) (by add_up)

end SecondObject

theorem straight_encodeSpaces : StraightString (fun S : ValidSpaces => S.1.encode) (8 * 10248668) (24 * 9514 ^ 3) :=
  (FirstObject.straight_encode.append SecondObject.straight_encode).cast (by omega) (by omega)

end EKEM
