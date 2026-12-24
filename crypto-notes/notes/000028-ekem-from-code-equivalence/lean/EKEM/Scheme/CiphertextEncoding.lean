import EKEM.Scheme.FirstObject

/-! # A ciphertext can be read back from its 10 248 940 bytes

It remains to treat the second object. The space `Γ` is Lagrangian, so in suitable coordinates it is the graph of a
symmetric matrix, and half of that matrix suffices. -/

noncomputable section
namespace EKEM
open Matrix Module Finset

variable {S S' : Spaces}

namespace SecondObject

def X (u : (Block × Block) × F) : Fin G → F := Fin.append u.1.1.1 u.1.2.1
def Z (u : (Block × Block) × F) : Fin G → F := Fin.append u.1.2.2 (-u.1.1.2)

theorem isLinear_X : IsLinearMap F X := isLinear_append
theorem isLinear_Z : IsLinearMap F Z := isLinear_append

/-- The coordinates after `(Xᵢ, Zᵢ)` is replaced by `(Zᵢ, -Xᵢ)` outside `P`. -/
def newX (P : Finset (Fin G)) : (Block × Block) × F →ₗ[F] Fin G → F where
  toFun u j := if j ∈ P then X u j else Z u j
  map_add' _ _ := funext fun j => by by_cases h : j ∈ P <;> simp [h, isLinear_X.1, isLinear_Z.1]
  map_smul' _ _ := funext fun j => by by_cases h : j ∈ P <;> simp [h, isLinear_X.2, isLinear_Z.2]

@[inherit_doc newX] def newZ (P : Finset (Fin G)) (u : (Block × Block) × F) (j : Fin G) : F :=
  if j ∈ P then Z u j else -X u j

theorem newX_apply (P u j) : newX P u j = if j ∈ P then X u j else Z u j := rfl

theorem eq_of_coordinates {P u v} (hX : newX P u = newX P v) (hZ : newZ P u = newZ P v) : u.1 = v.1 := by
  have both (j) : X u j = X v j ∧ Z u j = Z v j := by
    have := congrFun hX j
    have := congrFun hZ j
    clear hX hZ
    by_cases h : j ∈ P <;> simp_all [newX_apply, newZ]
  have hX := append_eq_append.1 (funext fun j => (both j).1)
  have hZ := append_eq_append.1 (funext fun j => (both j).2)
  exact Prod.ext (Prod.ext hX.1 (neg_inj.1 hZ.2)) (Prod.ext hX.2 hZ.1)

/-- The replacement keeps the alternating form. -/
theorem pairDot_swap (P u v) : pairDot u.1 v.1.swap = newX P u ⬝ᵥ newZ P v - newZ P u ⬝ᵥ newX P v := by
  trans X u ⬝ᵥ Z v - Z u ⬝ᵥ X v
  · simp only [pairDot, blockDot, X, Z, append_dotProduct_append, dotProduct_neg, neg_dotProduct, Prod.swap]
    ring
  · simp only [dotProduct, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [newX_apply, newX_apply, newZ, newZ]; split_ifs <;> ring

def kept (Γ : Relation) : Finset (Fin G) := pivots (image X Γ)

def basis (Γ : Relation) (i : Fin G) : (Block × Block) × F :=
  Classical.epsilon fun u => u ∈ Γ ∧ ∀ j, newX (kept Γ) u j = if j = i then 1 else 0

def symbols (Γ : Relation) : List F :=
  (List.finRange G).flatMap (fun i => entries (newZ (kept Γ) (basis Γ i)) {j | i ≤ j}) ++ .ofFn fun i => (basis Γ i).2

theorem encode_eq (Γ : Relation) : encodeΓ Γ = encodeSet G (kept Γ)ᶜ ++ encodeSymbols (symbols Γ) := rfl

/-- The new coordinates `X` determine an element of `Γ`. -/
theorem injOn_newX (h : S.Valid) : Set.InjOn (newX (kept S.Γ)) S.Γ := by
  suffices ∀ u ∈ S.Γ, newX (kept S.Γ) u = 0 → u = 0 from fun u hu v hv eq =>
    sub_eq_zero.1 (this _ (S.Γ.sub_mem hu hv) (by rw [map_sub, eq, sub_self]))
  intro u hu zero
  have hX : X u = 0 :=
    eq_zero_of_pivots ((mem_image isLinear_X).2 ⟨u, hu, rfl⟩) fun j hj => (ite_eq_left hj).symm.trans (congrFun zero j)
  have hZ : newZ (kept S.Γ) u = 0 := dotProduct_eq_zero _ fun y => by
    obtain ⟨_, mem, same⟩ := exists_of_pivots (image X S.Γ) y
    obtain ⟨v, hv, rfl⟩ := (mem_image isLinear_X).1 mem
    have := h.lagrangian u hu v hv
    rw [pairDot_swap (kept S.Γ), zero, zero_dotProduct, zero_sub, neg_eq_zero] at this
    refine (sum_congr rfl fun j _ => ?_).trans this
    by_cases hj : j ∈ kept S.Γ
    · rw [newX_apply, ite_eq_left hj, same j hj]
    · simp [newZ, hj, hX]
  refine h.Γ.eq hu S.Γ.zero_mem (eq_of_coordinates (zero.trans (map_zero _).symm) (hZ.trans (funext fun j => ?_)))
  simp [newZ, show X 0 = 0 from map_zero (isLinear_X.mk' _), show Z 0 = 0 from map_zero (isLinear_Z.mk' _)]

theorem basis_spec (h : S.Valid) (i : Fin G) :
    basis S.Γ i ∈ S.Γ ∧ ∀ j, newX (kept S.Γ) (basis S.Γ i) j = if j = i then 1 else 0 := by
  have onto : image (newX (kept S.Γ)) S.Γ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_image (newX _).isLinear (injOn_newX h), h.Γ.1]; simp)
  obtain ⟨u, hu, eq⟩ := (mem_image (newX (kept S.Γ)).isLinear (y := fun j => if j = i then 1 else 0)).1
    (onto ▸ Submodule.mem_top)
  exact Classical.epsilon_spec (p := fun u => u ∈ S.Γ ∧ ∀ j, newX (kept S.Γ) u j = _) ⟨u, hu, congrFun eq⟩

theorem sum_basis (h : S.Valid) {u} (hu : u ∈ S.Γ) : ∑ i, newX (kept S.Γ) u i • basis S.Γ i = u :=
  injOn_newX h (S.Γ.sum_mem fun i _ => S.Γ.smul_mem _ (basis_spec h i).1) hu <| funext fun j => by
    simp [Finset.sum_apply, (basis_spec h _).2]

theorem symmetric (h : S.Valid) (i j : Fin G) : newZ (kept S.Γ) (basis S.Γ j) i = newZ (kept S.Γ) (basis S.Γ i) j := by
  simpa [pairDot_swap (kept S.Γ), dotProduct, (basis_spec h _).2, sub_eq_zero] using
    h.lagrangian _ (basis_spec h i).1 _ (basis_spec h j).1

theorem length_symbols (Γ : Relation) : (symbols Γ).length = 5124800 := by
  have above := sum_card_above (univ : Finset (Fin G))
  have card : #(univ : Finset (Fin G)) = 3200 := by rw [card_univ, Fintype.card_fin, G_eq]
  have row (i : Fin G) : #{j | i ≤ j} = #{j | i < j} + 1 := by
    rw [← card_insert_of_notMem (a := i) (by simp)]
    exact congrArg _ (by ext; simp only [mem_filter, mem_insert]; grind)
  rw [card] at above
  simp only [symbols, List.length_append, length_flatMap_finRange, length_entries, row, sum_add_distrib, sum_const,
    smul_eq_mul, card, List.length_ofFn]
  linarith [G_eq]

theorem length_encode (Γ : Relation) : (encodeΓ Γ).length = 8 * 3416934 := by
  rw [encode_eq, List.length_append, length_encodeSet, length_encodeSymbols, length_symbols, G_eq]

theorem le_of_encode_eq (h : S.Valid) (h' : S'.Valid) (eq : encodeΓ S.Γ = encodeΓ S'.Γ) : S.Γ ≤ S'.Γ := by
  rw [encode_eq, encode_eq] at eq
  obtain ⟨set, eq⟩ := List.append_inj eq (by simp only [length_encodeSet])
  have hP := compl_injective (encodeSet_inj set (fun j _ => j.2) fun j _ => j.2)
  have eq := encodeSymbols_inj eq (by rw [length_symbols, length_symbols])
  obtain ⟨matrix, numbers⟩ := List.append_inj' eq (by simp only [List.length_ofFn])
  have above {i j} (le : i ≤ j) := entries_inj.1 (eq_of_flatMap_eq matrix (by simp) i (by simp)) j (by simpa)
  have same (i) : basis S.Γ i = basis S'.Γ i := by
    refine Prod.ext (eq_of_coordinates (P := kept S.Γ) (funext fun j => ?_) (funext fun j => ?_))
      (congrFun (List.ofFn_injective numbers) i)
    · rw [(basis_spec h i).2, hP, (basis_spec h' i).2]
    · rcases le_total i j with le | le
      · rw [above le, hP]
      · rw [symmetric h, above le, symmetric h', hP]
  exact fun u hu => sum_basis h hu ▸ S'.Γ.sum_mem fun i _ => S'.Γ.smul_mem _ (same i ▸ (basis_spec h' i).1)

end SecondObject

theorem Spaces.length_encode (h : S.Valid) : S.encode.length = 8 * 10248668 := by
  rw [encode, List.length_append, FirstObject.length_encode h.V, SecondObject.length_encode]

theorem Spaces.encode_inj (h : S.Valid) (h' : S'.Valid) (eq : S.encode = S'.encode) : S = S' := by
  obtain ⟨first, second⟩ := List.append_inj' eq (by simp only [SecondObject.length_encode])
  obtain ⟨hV, hVperp⟩ := FirstObject.encode_inj h h' first
  exact Spaces.ext hV hVperp
    (le_antisymm (SecondObject.le_of_encode_eq h h' second) (SecondObject.le_of_encode_eq h' h second.symm))

theorem decodeCiphertext_encode (h : S.Valid) {tag : List Bool} (length : tag.length = 8 * 272) :
    decodeCiphertext (S.encode ++ tag) = some (S, tag) :=
  solution_eq_some ⟨h, length, rfl⟩ fun (_, _) ⟨h', length', eq⟩ =>
    have ⟨spaces, tags⟩ := List.append_inj' eq (length'.trans length.symm)
    Prod.ext (Spaces.encode_inj h' h spaces) tags

theorem decodeCiphertext_eq_some {x tag : List Bool} :
    decodeCiphertext x = some (S, tag) ↔ S.Valid ∧ tag.length = 8 * 272 ∧ S.encode ++ tag = x :=
  ⟨fun h => (solution_spec h :), fun h => h.2.2 ▸ decodeCiphertext_encode h.1 h.2.1⟩

end EKEM
