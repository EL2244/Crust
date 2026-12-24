import AnyHardCode.Advice.Masks
import Shared.Algebra.Codes.Basic

/-! # An equivalence of two codes is a symmetry of their direct sum

The wreath product `H ≀ Z₂` acts on words of length `2n`. It applies an element of `H` to each half, and may swap the halves. If
some `h ∈ H` takes `x` to `y`, then some element of the stabilizer of `x ⊕ y` swaps the halves. So one of its generators does,
and the upper right block of that generator takes `x` to `y`. -/

noncomputable section
namespace AnyHardCode.Advice
open LinearCode Matrix RegularWreathProduct Subgroup
open scoped RightActions

variable {F : Type} [Field F] {n g : ℕ}

/-! ## Block matrices -/

section
variable {a b c d a' b' c' d' : Mat F n}

/-- The matrix with the blocks `a`, `b` above and `c`, `d` below. -/
def ofBlocks (a b c d : Mat F n) : Mat F (n + n) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks a b c d)

@[simp] theorem ofBlocks_mul : ofBlocks a b c d * ofBlocks a' b' c' d' =
    ofBlocks (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  simp [ofBlocks, fromBlocks_multiply]

theorem append_mem_ofBlocks {u v : Fin n → F} :
    Fin.append u v ∈ ofGenerator (ofBlocks a b c d) ↔ ∃ s t, s ᵥ* a + t ᵥ* c = u ∧ s ᵥ* b + t ᵥ* d = v := by
  simp [mem_ofGenerator, (Fin.appendEquiv n n).surjective.exists, funext_iff, Fin.forall_fin_add, vecMul, dotProduct,
    Fin.sum_univ_add, ofBlocks, -Fin.natAdd_eq_addNat]

/-- Two direct sums are equal if and only if their summands are. -/
theorem ofGenerator_ofBlocks_inj : ofGenerator (ofBlocks 0 b c 0) = ofGenerator (ofBlocks a 0 0 d) ↔
    ofGenerator c = ofGenerator a ∧ ofGenerator b = ofGenerator d := by
  trans ∀ u v, u ∈ ofGenerator c ∧ v ∈ ofGenerator b ↔ u ∈ ofGenerator a ∧ v ∈ ofGenerator d
  · rw [SetLike.ext_iff, (Fin.appendEquiv n n).surjective.forall, Prod.forall]
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, append_mem_ofBlocks]
    simp [mem_ofGenerator]
  · exact ⟨fun h => ⟨SetLike.ext fun u => by simpa using h u 0, SetLike.ext fun v => by simpa using h 0 v⟩, by simp +contextual⟩

end

/-! ## The wreath product, with `Z₂ = {1, -1}` -/

section
variable {D : Type} [Group D]

/-- The elements that do not swap. -/
def halves : D × D →* D ≀ᵣ ℤˣ := .mk' (fun h => ⟨fun s => if s = 1 then h.1 else h.2, 1⟩) fun _ _ => by aesop

theorem halves_mul_inl (w : D ≀ᵣ ℤˣ) : halves (w.left 1, w.left (-1)) * inl w.right = w := by
  ext s : 2
  · obtain rfl | rfl := Int.units_eq_one_or s <;> simp [halves]
  · simp [halves]

instance [Group.IsSolvable D] : Group.IsSolvable (D ≀ᵣ ℤˣ) :=
  Group.isSolvable_of_ker_le_range halves rightHom fun w (h : w.right = 1) => ⟨_, by simpa [h] using halves_mul_inl w⟩

/-- The swap and the first half generate the wreath product. -/
theorem eq_top_of_swap_mem {K : Subgroup (D ≀ᵣ ℤˣ)} (swap : inl (-1) ∈ K) (first : ∀ h, halves (h, 1) ∈ K) : K = ⊤ := by
  have both (h h' : D) : halves (h, h') = halves (h, 1) * inl (-1) * halves (h', 1) * inl (-1) := by
    ext s : 2
    · obtain rfl | rfl := Int.units_eq_one_or s <;> simp [halves]
    · simp [halves]
  refine (eq_top_iff' K).2 fun w => ?_
  rw [← halves_mul_inl w, both]
  obtain h | h := Int.units_eq_one_or w.right <;> simp [h, mul_mem_cancel_right, swap, first]

end

/-- The wreath product of a group of masks, as matrices. -/
def wreath (H : Subgroup (Mon F n)) : H ≀ᵣ ℤˣ →* GL (Fin (n + n)) F := MonoidHom.toHomUnits
  { toFun w :=
      let block (s : ℤˣ) := Mon.toMatrix (w.left s).val
      if w.right = 1 then ofBlocks (block 1) 0 0 (block (-1)) else ofBlocks 0 (block 1) (block (-1)) 0
    map_one' := by simp [ofBlocks]
    map_mul' w w' := by
      obtain h | h := Int.units_eq_one_or w.right <;> obtain h' | h' := Int.units_eq_one_or w'.right <;> simp [h, h'] }

/-- Its elements are masks on twice as many columns. -/
theorem range_wreath_le (H : Subgroup (Mon F n)) : (wreath H).range ≤ Mon F (n + n) := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨σ, first⟩ := Mon.isMask (w.left 1).val
  obtain ⟨τ, second⟩ := Mon.isMask (w.left (-1)).val
  refine mem_mon.2 ⟨finSumFinEquiv.permCongr ((σ.sumCongr τ).trans (if w.right = 1 then .refl _ else .sumComm _ _)),
    fun i j => ?_⟩
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
    by_cases h : w.right = 1 <;>
    simp [wreath, ofBlocks, h, first, second, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

/-- The swap, and each generator `γ i` on the first half. -/
def wreathGenerators (γ : Fin g → Mon F n) : Fin (g + 1) → GL (Fin (n + n)) F :=
  wreath (generated γ) ∘ Fin.cons (inl (-1)) fun i => halves (⟨γ i, subset_closure ⟨i, rfl⟩⟩, 1)

theorem generated_wreathGenerators (γ : Fin g → Mon F n) : generated (wreathGenerators γ) = (wreath (generated γ)).range := by
  rw [wreathGenerators, generated, Set.range_comp, ← MonoidHom.map_closure, MonoidHom.range_eq_map]
  refine congrArg _ (eq_top_of_swap_mem (subset_closure ⟨0, rfl⟩) fun h => (mem_comap (f := halves.comp (.inl _ _))).1 ?_)
  refine (closure_le _).2 ?_ (closure_closure_coe_preimage.ge (mem_top h))
  rintro ⟨_, _⟩ ⟨i, rfl⟩
  exact subset_closure ⟨i.succ, rfl⟩

/-! ## Reading a mask off the stabilizer -/

open Classical in
/-- The first of some matrices that is a mask. -/
def firstMask (M : Fin g → Mat F n) : Option (Mon F n) := ((List.ofFn M).find? (IsMask ·)).map (Function.invFun Mon.toMatrix)

open Classical in
theorem map_firstMask (M : Fin g → Mat F n) : (firstMask M).map Mon.toMatrix = (List.ofFn M).find? (IsMask ·) := by
  rw [firstMask, Option.map_map]
  exact (Option.map_congr fun _ found =>
    Function.invFun_eq (IsMask.exists_mon (by simpa using List.find?_some found))).trans Option.map_id'

/-- The upper right block. -/
def corner (k : GL (Fin (n + n)) F) : Mat F n := k.val.subUpRight

variable {H : Subgroup (Mon F n)}

theorem corner_wreath (w : H ≀ᵣ ℤˣ) : corner (wreath H w) = if w.right = 1 then 0 else Mon.toMatrix (w.left 1).val := by
  ext
  by_cases h : w.right = 1 <;> simp [corner, wreath, ofBlocks, h, -Fin.natAdd_eq_addNat]

theorem isMask_corner [NeZero n] (w : H ≀ᵣ ℤˣ) : IsMask (corner (wreath H w)) ↔ w.right ≠ 1 := by
  have zero : ¬IsMask (0 : Mat F n) := fun ⟨σ, h⟩ => (h 0 (σ 0)).2 rfl rfl
  by_cases h : w.right = 1 <;> simp [corner_wreath, h, zero]

/-- **Generators `κ` of the stabilizer of `x ⊕ y` in `H ≀ Z₂` answer the search problem in `H`.** -/
theorem answers_firstMask [NeZero n] {x y : Mat F n} {κ : Fin g → GL (Fin (n + n)) F}
    (stabilizer : ∀ k, k ∈ generated κ ↔
      k ∈ (wreath H).range ∧ ofGenerator (ofBlocks x 0 0 y * k.val) = ofGenerator (ofBlocks x 0 0 y)) :
    Answers H (ofGenerator x) (ofGenerator y) (firstMask fun j => corner (κ j)) := by
  have swaps {w : H ≀ᵣ ℤˣ} (swap : w.right ≠ 1) : wreath H w ∈ generated κ ↔
      ofGenerator y <• (w.left (-1)).val = ofGenerator x ∧ ofGenerator x <• (w.left 1).val = ofGenerator y := by
    rw [stabilizer, and_iff_right ⟨w, rfl⟩]
    simp [wreath, swap, ofGenerator_ofBlocks_inj, Mon.ofGenerator_mul]
  have mem (j) : κ j ∈ generated κ := subset_closure ⟨j, rfl⟩
  choose w eq using fun j => ((stabilizer _).1 (mem j)).1
  simp only [firstMask, ← eq] at mem ⊢
  cases found : List.find? .. with
  | some M =>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some found)
    have swap : (w j).right ≠ 1 := by simpa [isMask_corner] using List.find?_some found
    rw [Option.map_some, corner_wreath, ite_eq_right swap, Function.leftInverse_invFun Mon.toMatrix_injective]
    exact ⟨Subtype.prop _, ((swaps swap).1 (mem j)).2⟩
  | none =>
    -- No generator swaps the halves. But an `h` that takes `x` to `y` would give an element that does.
    intro h inGroup maps
    have keeps : generated κ ≤ rightHom.ker.map (wreath H) := (closure_le _).2 <| Set.range_subset_iff.2 fun j =>
      ⟨w j, by simpa [isMask_corner] using List.find?_eq_none.1 found _ (List.mem_ofFn.2 ⟨j, rfl⟩), eq j⟩
    obtain ⟨v, one, same⟩ := keeps ((swaps (w := ⟨fun s => ⟨h, inGroup⟩ ^ s.val, -1⟩) (by simp)).2 (by simp [← maps]))
    exact (isMask_corner v).1 (same ▸ (isMask_corner _).2 (by simp)) one

end AnyHardCode.Advice
