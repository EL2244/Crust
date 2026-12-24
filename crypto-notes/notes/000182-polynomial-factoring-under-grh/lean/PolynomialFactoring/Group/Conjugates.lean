import PolynomialFactoring.Group.HiddenGroup

/-!
# Some generic element has few conjugates (the first half of Lemma 13.2)

This is the second of the squaring arguments. Let `F` be the set of elements with few conjugates, and let `D` be the
subgroup of definable elements. When a generic element `a` is fixed, all products `h a h'` with `h, h' ∈ D` become
definable, and at most `|F|` of them coincide. If `F` lay in `D`, its index would square in every round.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω G : Type} [Fintype Ω] [Group G] [Fintype G]

variable (Ω) in
/-- The conjugacy class of `g` is small. -/
def FewConjugates (g : G) : Prop := #{c | IsConj g c} ≤ slack Ω

omit [Fintype G] in
/-- The paper conjugates from the right. -/
theorem isConj_iff_right {g c : G} : IsConj g c ↔ ∃ h, h⁻¹ * g * h = c := by
  rw [isConj_iff, inv_surjective.exists]
  simp only [inv_inv]

variable [Coding Ω G] (M : Coloring Ω) [hidden : M.HidesGroup G]

/-- Few means one: an element has few conjugates if it determines each of them. -/
theorem fewConjugates_iff {g : G} : FewConjugates Ω g ↔ ∀ h, M.Determines g (h⁻¹ * g * h) := by
  simp only [FewConjugates, isConj_iff_right]
  refine ⟨fun few h => Invariant.determines (S := {c | ∃ h, h⁻¹ * g * h = c}) (by invariant) (by simp) ?_,
    fun det => card_le_of_determines (M := M) (b := g) (by simpa using det)⟩
  exact (mul_le_mul_of_nonneg_left few M.slack_pos.le).trans_lt (by simpa only [sq] using M.slack_pow_lt_size 2)

variable {M} in
/-- If a generic element conjugates one definable element into another, then these have few conjugates. -/
theorem fewConjugates_of_generic {a g : G} (generic : M.rank a = 1) (hg : M.Determines () g)
    (conjugate : M.Determines () (a⁻¹ * g * a)) : FewConjugates Ω g := M.fewConjugates_iff.2 fun h => by
  -- Some `b` that is generic over `h` conjugates `g` as `a` does. The conjugate by `h` is then determined both by `h`
  -- and by `b⁻¹ * h`, which are independent.
  obtain ⟨b, e, further⟩ := M.exists_generic_with (fun b => b⁻¹ * g * b = a⁻¹ * g * a) () h a rfl
  have : M.Determines (b⁻¹ * h) (h⁻¹ * g * h) := by
    rw [show h⁻¹ * g * h = (b⁻¹ * h)⁻¹ * (a⁻¹ * g * a) * (b⁻¹ * h) by rw [← e]; simp [mul_assoc]]
    determined
  have : M.Determines (h, b⁻¹ * h) b := by simpa using show M.Determines (h, b⁻¹ * h) (h * (b⁻¹ * h)⁻¹) by determined
  ranks [hidden.rank_le (b⁻¹ * h), h⁻¹ * g * h]

variable (G) in
/-- The definable elements of the group. -/
def definableElements : Finset G := {g | M.Determines () g}

omit [Group G] hidden in
variable {M} in
@[simp] theorem mem_definableElements {g : G} : g ∈ definableElements G M ↔ M.Determines () g := by
  simp [definableElements]

/-! ## One round -/

variable (G) in
/-- A generic element can be fixed. -/
theorem exists_fix_generic (deep : 0 < M.depth) :
    ∃ (N : Coloring Ω) (a : G), N.Refines M ∧ N.depth + 1 = M.depth ∧ M.rank a = 1 ∧ N.Determines () a := by
  obtain ⟨a, generic⟩ := hidden.exists_rank_eq
  obtain ⟨W, codes⟩ := exists_code (Ω := Ω) a
  exact ⟨M.fix W deep, a, M.fix_refines W deep, M.depth_fix W deep, generic,
    determines_fix.2 (by determined [M.determines_of_codes codes])⟩

section
variable {M} {N : Coloring Ω} {a : G} (finer : N.Refines M) (generic : M.rank a = 1) (fixed : N.Determines () a)
include finer generic fixed

local notation "D" => definableElements G M

/-- Fixing a generic element `a` doubles the number of definable elements, as it adds the coset `a D`. -/
theorem definable_doubles : 2 * #D ≤ #(definableElements G N) := by
  have := finer.hidesGroup (G := G)
  have apart : Disjoint D (image (a * ·) D) := by
    simp only [disjoint_right, mem_image, mem_definableElements]
    rintro _ ⟨h, dh, rfl⟩ dah
    have : M.Determines () a := by simpa using show M.Determines () (a * h * h⁻¹) by determined
    ranks
  calc 2 * #D = #(D ∪ image (a * ·) D) := by
        rw [card_union_of_disjoint apart, card_image_of_injective _ (mul_right_injective a), two_mul]
    _ ≤ _ := card_le_card <| by
      simp only [subset_iff, mem_union, mem_image, mem_definableElements]
      rintro _ (dh | ⟨h, dh, rfl⟩) <;> determined [finer.determines dh]

/-- Fixing a generic element `a` squares the number of definable elements up to the factor `|F|`, as it adds the double
coset `D a D`. -/
theorem definable_squares : #D ^ 2 ≤ #{g : G | FewConjugates Ω g} * #(definableElements G N) := by
  have := finer.hidesGroup (G := G)
  rw [sq, ← card_product]
  refine card_le_mul_card_image_of_maps_to (f := fun p : G × G => p.1 * a * p.2) (fun p => ?_) _ fun z _ => ?_
  · simp only [mem_product, mem_definableElements]
    exact fun ⟨left, right⟩ => by determined [finer.determines left, finer.determines right]
  obtain empty | ⟨p, hp⟩ := eq_empty_or_nonempty {p ∈ D ×ˢ D | p.1 * a * p.2 = z}
  · simp [empty]
  -- If the pairs `p` and `q` give one product, then `a` conjugates `p.1⁻¹ * q.1` into `p.2 * q.2⁻¹`.
  refine card_le_card_of_injOn (fun q => p.1⁻¹ * q.1) (fun q hq => ?_) fun q hq r hr e => ?_
  · simp only [mem_coe, mem_filter, mem_product, mem_definableElements, mem_univ, true_and] at hp hq ⊢
    refine fewConjugates_of_generic generic (by determined) ?_
    rw [show q.1 = p.1 * a * p.2 * q.2⁻¹ * a⁻¹ by rw [hp.2, ← hq.2]; simp]
    simpa [mul_assoc] using show M.Determines () (p.2 * q.2⁻¹) by determined
  · have first : q.1 = r.1 := mul_left_cancel e
    exact Prod.ext first (by simpa [first] using (mem_filter.1 hq).2.trans (mem_filter.1 hr).2.symm)
end

/-! ## All the rounds -/

variable (G) in
/-- The elements with few conjugates are not all definable, or their index would keep squaring. -/
theorem exists_generic_fewConjugates (deep : rounds Ω ≤ M.depth) : ∃ g : G, FewConjugates Ω g ∧ M.rank g = 1 := by
  by_contra! none
  set f := #{g : G | FewConjugates Ω g}
  have positive : 0 < f := card_pos.2 ⟨1, by simpa [M.fewConjugates_iff] using Determines.refl M (1 : G)⟩
  have inside : f ≤ #(definableElements G M) := card_le_card fun g few =>
    mem_definableElements.2 (by ranks [none g (mem_filter.1 few).2, hidden.rank_le g])
  have squares (j : ℕ) (room : j < M.depth) :
      ∃ N : Coloring Ω, N.Refines M ∧ N.depth + j + 1 = M.depth ∧ 2 ^ 2 ^ j * f ≤ #(definableElements G N) := by
    induction j with
    | zero =>
      obtain ⟨N, a, finer, depth, generic, fixed⟩ := exists_fix_generic G M room
      have := definable_doubles finer generic fixed
      exact ⟨N, finer, depth, by omega⟩
    | succ j ih =>
      obtain ⟨N, finer, depth, many⟩ := ih (by omega)
      have := finer.hidesGroup (G := G)
      obtain ⟨N', a, finer', depth', generic, fixed⟩ := exists_fix_generic G N (by omega)
      refine ⟨N', finer'.trans finer, by omega, Nat.le_of_mul_le_mul_left ?_ positive⟩
      calc f * (2 ^ 2 ^ (j + 1) * f) = (2 ^ 2 ^ j * f) ^ 2 := by rw [pow_succ 2 j, pow_mul]; ring
        _ ≤ _ := (Nat.pow_le_pow_left many 2).trans (definable_squares finer' generic fixed)
  -- After `log log n` rounds there are `n` definable elements, but in any coloring there are few.
  obtain ⟨N, finer, -, many⟩ := squares (rounds Ω - 10) (by have := ten_le_rounds (Ω := Ω); omega)
  have := finer.short 300 G
  have all : size Ω ≤ #(definableElements G N) :=
    Nat.cast_le.2 (card_le_two_pow_two_pow.trans ((Nat.le_mul_of_pos_right _ positive).trans many))
  have few := card_le_of_determines (M := N) (b := ()) fun (g : G) => mem_definableElements.1
  linarith [M.slack_pow_lt_size 1]

end PolynomialFactoring.Coloring
