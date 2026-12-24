import DegreeFalls.Curve.Fibres

/-!
# The points (Lemma 6.3)

The points are the `N` conjugates of one element of the field with `2ᴺ` elements, chosen so that its three values on the
curve all generate that field.
-/

namespace DegreeFalls.Curve
open Finset Module Polynomial
open scoped IntermediateField

variable {K F : Type} [Field K] [Algebra 𝔽₂ K] [Field F] [Fintype F] {k : Colour → ℕ} {N κ : ℕ}

/-- What the proof uses of the set `Σ` of `N` conjugate points. -/
structure GoodPoints (k : Colour → ℕ) (N : ℕ) (P : Finset K) : Prop where
  card : #P = N
  algebraic : ∀ p ∈ P, IsAlgebraic 𝔽₂ p
  nonzero : ∀ p ∈ P, ∀ χ, phi k χ p ≠ 0
  /-- Each map takes `N` distinct values. -/
  distinct : ∀ χ, Set.InjOn (phi k χ) (P : Set K)
  /-- At all the points, a monomial in the first two values is one and the same binary polynomial in the third. -/
  expansion : ∀ i l : ℕ, ∃ c : Fin N → 𝔽₂, ∀ p ∈ P,
    phi k .x p ^ i * phi k .y p ^ l = ∑ j, algebraMap 𝔽₂ K (c j) * phi k .z p ^ j.val

/-! ## Counting the elements that fail -/

/-- A fibre has at most `k χ` points. We allow one more, because division by zero gives the pole a value. -/
private theorem card_fibre_le [DecidableEq F] [CharP F 2] {χ : Colour} (hk : 2 ≤ k χ) (t : F) :
    #{u | phi k χ u = t} ≤ k χ + 1 :=
  calc #{u | phi k χ u = t} ≤ #(insert 0 (psiFibre (k χ) t)) := by
        refine card_le_card_of_injOn (coord χ) (fun u hu => ?_) (coord_bijective χ).1.injOn
        rw [mem_coe, mem_insert, mem_psiFibre hk, or_iff_not_imp_left]
        exact fun nonzero => (psi_eq_iff hk nonzero).1 (mem_filter.1 hu).2
    _ ≤ k χ + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_psiFibre_le hk t))

variable [Algebra 𝔽₂ F]

open Classical in
/-- A proper subfield has a degree `d ≤ N / 2`, and its elements are roots of `X ^ 2 ^ d - X`. -/
private theorem card_subfields_lt : #{t : F | 𝔽₂⟮t⟯ ≠ ⊤} < 2 ^ (finrank 𝔽₂ F / 2 + 1) :=
  calc #{t : F | 𝔽₂⟮t⟯ ≠ ⊤}
      ≤ #((Ioc 0 (finrank 𝔽₂ F / 2)).biUnion fun d => (X ^ 2 ^ d - X : F[X]).roots.toFinset) := by
        refine card_le_card fun t proper => mem_biUnion.2 ⟨(minpoly 𝔽₂ t).natDegree, ?_⟩
        rw [mem_filter_univ, Ne, Field.primitive_element_iff_minpoly_natDegree_eq] at proper
        have integral := IsIntegral.of_finite 𝔽₂ t
        have pos := minpoly.natDegree_pos integral
        have half := mt (Nat.eq_of_dvd_of_lt_two_mul finrank_pos.ne' (minpoly.degree_dvd integral)) (Ne.symm proper)
        have fixed := (minpoly.irreducible integral).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl
        rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero F pos.ne' one_lt_two)]
        exact ⟨mem_Ioc.2 ⟨pos, by omega⟩, by simpa [minpoly.dvd_iff] using fixed⟩
    _ ≤ ∑ d ∈ Ioc 0 (finrank 𝔽₂ F / 2), 2 ^ d :=
        card_biUnion_le.trans <| sum_le_sum fun d hd => (Multiset.toFinset_card_le _).trans <|
          (card_roots' _).trans_eq (FiniteField.X_pow_card_pow_sub_X_natDegree_eq F (mem_Ioc.1 hd).1.ne' one_lt_two)
    _ < 2 ^ (finrank 𝔽₂ F / 2 + 1) := Nat.geomSum_lt le_rfl fun d hd => Nat.lt_succ_of_le (mem_Ioc.1 hd).2

/-- Some element has all three of its values outside the proper subfields. -/
private theorem exists_generic_element [CharP F 2] (rank : finrank 𝔽₂ F = N) (hk : ∀ χ, 2 ≤ k χ ∧ k χ ≤ κ)
    (large : 6 * (κ + 1) ≤ 2 ^ (N / 2)) : ∃ p : F, ∀ χ, 𝔽₂⟮phi k χ p⟯ = ⊤ := by
  classical
  let small : Finset F := {t | 𝔽₂⟮t⟯ ≠ ⊤}
  have few := calc
    #((univ ×ˢ small).biUnion fun c : Colour × F => {u | phi k c.1 u = c.2})
      ≤ #((univ : Finset Colour) ×ˢ small) * (κ + 1) :=
        card_biUnion_le_card_mul _ _ _ fun c _ => (card_fibre_le (hk c.1).1 c.2).trans (Nat.succ_le_succ (hk c.1).2)
    _ = 3 * (κ + 1) * #small := by rw [card_product, mul_right_comm]; rfl
    _ < 3 * (κ + 1) * 2 ^ (N / 2 + 1) := Nat.mul_lt_mul_of_pos_left (rank ▸ card_subfields_lt) (by omega)
    _ = 6 * (κ + 1) * 2 ^ (N / 2) := by ring
    _ ≤ 2 ^ (N / 2) * 2 ^ (N / 2) := Nat.mul_le_mul_right _ large
    _ ≤ #(univ : Finset F) := by
        rw [card_univ, card_eq_pow_finrank (K := 𝔽₂), ZMod.card, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨p, -, hp⟩ := exists_mem_notMem_of_card_lt_card few
  exact ⟨p, by simpa [small] using hp⟩

/-! ## The conjugates -/

variable [IsAlgClosed K]

/-- If each value of `p` generates a field of degree `N`, then the images of `p` under the `N` embeddings of that field
are good points. -/
private theorem goodPoints_conjugates [DecidableEq K] (rank : finrank 𝔽₂ F = N) (hN : N ≠ 1) {p : F}
    (generates : ∀ χ, 𝔽₂⟮phi k χ p⟯ = ⊤) : GoodPoints k N (univ.image fun σ : F →ₐ[𝔽₂] K => σ p) := by
  have value (σ : F →ₐ[𝔽₂] K) (χ : Colour) : phi k χ (σ p) = σ (phi k χ p) := (map_phi σ.toRingHom k χ p).symm
  have separate (χ : Colour) : Function.Injective fun σ : F →ₐ[𝔽₂] K => σ (phi k χ p) :=
    (Field.primitive_element_iff_algHom_eq_of_eval' 𝔽₂ K (fun _ => IsAlgClosed.splits _) _).1 (generates χ)
  refine ⟨?_, forall_mem_image.2 fun σ _ => .algHom σ (.of_finite 𝔽₂ p), forall_mem_image.2 fun σ _ χ zero => ?_,
    fun χ => ?_, fun i l => ?_⟩
  · rw [card_image_of_injective _ fun σ τ same => separate .x (by simp only [← value, same]), card_univ, AlgHom.card,
      rank]
  · rw [value, map_eq_zero] at zero
    simpa [zero, IntermediateField.bot_eq_top_iff_finrank_eq_one, rank, hN] using generates χ
  · rw [coe_image]
    exact .image_of_comp fun σ _ τ _ same => separate χ (by simpa [value] using same)
  · -- The first `N` powers of the third value are a basis.
    have independent := linearIndependent_pow (K := 𝔽₂) (phi k .z p)
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq 𝔽₂ _).1 (generates .z), rank] at independent
    obtain ⟨c, hc⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun 𝔽₂).1
      (independent.span_eq_top_of_card_eq_finrank' (by simp [rank])).ge (phi k .x p ^ i * phi k .y p ^ l)
    exact ⟨c, forall_mem_image.2 fun σ _ => by simpa [value, Algebra.smul_def] using congrArg σ hc.symm⟩

variable (K) in
/-- **Good points exist.** If `2ᴺ` is large compared with the degrees of the maps, then there are `N` good points. -/
theorem exists_goodPoints (hk : ∀ χ, 2 ≤ k χ ∧ k χ ≤ κ) (large : 6 * (κ + 1) ≤ 2 ^ (N / 2)) :
    ∃ P : Finset K, GoodPoints k N P := by
  classical
  have : N / 2 ≠ 0 := fun zero => by rw [zero] at large; omega
  have rank := GaloisField.finrank 2 (n := N) (by omega)
  have := Fintype.ofFinite (GaloisField 2 N)
  obtain ⟨p, generates⟩ := exists_generic_element rank hk large
  exact ⟨_, goodPoints_conjugates rank (by omega) generates⟩

end DegreeFalls.Curve
