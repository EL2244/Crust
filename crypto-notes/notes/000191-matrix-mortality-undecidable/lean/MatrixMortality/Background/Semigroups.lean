import MatrixMortality.Definitions

/-! # Products of generators, and mortality with one matrix of rank one -/

namespace MatrixMortality

open Matrix

section Monoid
variable {ι M N : Type} [Monoid M] [Monoid N] {S : Set M} {W : M}

/-- A member of the semigroup with the generators `f a` is spelled by a nonempty list of their names `a`. -/
theorem mem_closure_image {f : ι → M} {s : Set ι} :
    W ∈ Subsemigroup.closure (f '' s) ↔ ∃ l : List ι, l ≠ [] ∧ (∀ a ∈ l, a ∈ s) ∧ (l.map f).prod = W := by
  constructor
  · intro h
    induction h using Subsemigroup.closure_induction with
    | mem _ h =>
      obtain ⟨a, ha, rfl⟩ := h
      exact ⟨[a], by simpa⟩
    | mul _ _ _ _ ih ih' =>
      obtain ⟨l, nonempty, mem, rfl⟩ := ih
      obtain ⟨l', -, mem', rfl⟩ := ih'
      exact ⟨l ++ l', by simp [nonempty], List.forall_mem_append.2 ⟨mem, mem'⟩, by simp⟩
  · rintro ⟨l, nonempty, mem, rfl⟩
    exact List.prod_induction_nonempty (· ∈ Subsemigroup.closure (f '' s)) (fun _ _ => mul_mem) (by simpa)
      (List.forall_mem_map.2 fun a ha => Subsemigroup.subset_closure ⟨a, mem a ha, rfl⟩)

/-- A homomorphism takes the products of some generators to the products of their images. -/
theorem mem_closure_hom_image (φ : M →* N) {T : N} :
    T ∈ Subsemigroup.closure (φ '' S) ↔ ∃ W ∈ Subsemigroup.closure S, φ W = T :=
  SetLike.ext_iff.1 (φ.toMulHom.map_mclosure S).symm T

/-- Where a semigroup can take a point depends only on how its generators act. -/
theorem exists_smul_eq_congr {X : Type} [MulAction M X] {f : M → M} (same : ∀ A (x : X), f A • x = A • x) (x y : X) :
    (∃ W ∈ Subsemigroup.closure (f '' S), W • x = y) ↔ ∃ W ∈ Subsemigroup.closure S, W • x = y := by
  have (l : List M) : (l.map f).prod • x = (l.map id).prod • x := by induction l <;> simp [mul_smul, *]
  conv_rhs => rw [← S.image_id]
  simp only [mem_closure_image]
  grind

end Monoid

variable {n : ℕ} {R : Type} [CommRing R] [IsDomain R] {S : Set (Mat n R)}

/-- **Mortality asks whether one line can reach another** (Section 2.1). A set `S` together with `v uᵀ` is mortal if and
only if `uᵀ W v = 0` for some product `W` of members of `S`, which may be empty. -/
theorem mortal_iff_exists_product (u v : Fin n → R) :
    Mortal (S ∪ {vecMulVec v u}) ↔ ∃ W ∈ Submonoid.closure S, u ⬝ᵥ W *ᵥ v = 0 := by
  have flatten (w : Fin n → R) : vecMulVec v u *ᵥ w = (u ⬝ᵥ w) • v := by simp [vecMulVec_mulVec]
  constructor
  · intro mortal
    by_contra! never
    -- Up to nonzero factors, every product maps the orbit of `v` under `S` to itself.
    have keeps (A) (hA : A ∈ Subsemigroup.closure (S ∪ {vecMulVec v u})) :
        ∀ W ∈ Submonoid.closure S, ∃ c ≠ (0 : R), ∃ W' ∈ Submonoid.closure S, A *ᵥ W *ᵥ v = c • W' *ᵥ v := by
      induction hA using Subsemigroup.closure_induction with intro W hW
      | mem A hA =>
        rcases hA with hA | rfl
        · exact ⟨1, one_ne_zero, A * W, mul_mem (Submonoid.subset_closure hA) hW, by simp⟩
        · exact ⟨_, never W hW, 1, one_mem _, by rw [flatten, one_mulVec]⟩
      | mul A B _ _ hA hB =>
        obtain ⟨c, hc, W', hW', eq⟩ := hB W hW
        obtain ⟨d, hd, W'', hW'', eq'⟩ := hA W' hW'
        exact ⟨c * d, mul_ne_zero hc hd, W'', hW'', by rw [← mulVec_mulVec, eq, mulVec_smul, eq', mul_smul]⟩
    obtain ⟨c, hc, W, hW, eq⟩ := keeps 0 mortal 1 (one_mem _)
    apply mul_ne_zero hc (never W hW)
    rw [← smul_eq_mul, ← dotProduct_smul, ← eq, zero_mulVec, dotProduct_zero]
  · rintro ⟨W, hW, zero⟩
    have mem : vecMulVec v u ∈ Subsemigroup.closure (S ∪ {vecMulVec v u}) := Subsemigroup.subset_closure (.inr rfl)
    have mem' : W * vecMulVec v u ∈ Subsemigroup.closure (S ∪ {vecMulVec v u}) := by
      rcases (Submonoid.closure_eq_one_union S).le hW with rfl | hW
      · rwa [one_mul]
      · exact mul_mem (Subsemigroup.closure_mono Set.subset_union_left hW) mem
    have := mul_mem mem mem'
    rwa [mul_vecMulVec, mul_vecMulVec, flatten, zero, zero_smul, zero_vecMulVec] at this

end MatrixMortality
