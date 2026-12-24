import RandomWiring.Comparison.EvenPermutations
import RandomWiring.Comparison.Pairs

/-!
# Sets of pairs that are invariant before and after a shear (Lemma 11.3)

If a set of pairs and its image under a shear are both invariant under the even permutations, then it contains each sign
class that it meets. We need this only for the two classes whose permutations have equal signs.

It is enough to look at the pairs that have the words `0` and `1` at `u = 0`. The two invariances move both components
of such a pair, but in different ways. By combining them we can move the second component alone, and because the
alternating group is simple, we can then move it in every way.
-/

noncomputable section
namespace RandomWiring
open Equiv Equiv.Perm MulAction Pointwise

variable {F : Type} [Words F] {A : Set (Pair F)} {l : F} {g g' : Perm F}

/-- The set is invariant under the even permutations. -/
def EvenInvariant (A : Set (Pair F)) : Prop := alternatingGroup F ≤ stabilizer (Perm F) A

theorem EvenInvariant.smul_mem_iff (invariant : EvenInvariant A) (even : sign g = 1) (P : Pair F) : g • P ∈ A ↔ P ∈ A :=
  mem_stabilizer_set.1 (invariant even) P

/-- The even permutations form a normal subgroup, so it makes no difference if the words are permuted first. -/
theorem EvenInvariant.of_smul (invariant : EvenInvariant (g • A)) : EvenInvariant A := fun k even => by
  simpa [mul_smul] using invariant (alternatingGroup.normal.conj_mem k even g)

/-- The hypotheses of Lemma 11.3. -/
structure TwiceInvariant (l : F) (A : Set (Pair F)) : Prop where
  eight_le : 8 ≤ Fintype.card F
  ne_zero : l ≠ 0
  ne_one : l ≠ 1
  before : EvenInvariant A
  after : EvenInvariant (Pair.shear l '' A)

/-- The paper's group `H`. Its elements act componentwise on the pairs with the words `0` and `1` at `u = 0`, and
preserve those in `A`. -/
def symmetries (A : Set (Pair F)) : Subgroup (Perm F × Perm F) :=
  (stabilizer _ (0 : F)).prod (stabilizer _ (1 : F)) ⊓
    stabilizer _ {(π, τ) : Perm F × Perm F | π 0 = 0 ∧ τ 0 = 1 ∧ Pair.of π τ ∈ A}

theorem mem_symmetries : (g, g') ∈ symmetries A ↔ (g 0 = 0 ∧ g' 1 = 1) ∧
    ∀ π τ : Perm F, π 0 = 0 → τ 0 = 1 → Pair.of π τ ∈ A → Pair.of (g * π) (g' * τ) ∈ A :=
  and_congr_right fun (fixes : g 0 = 0 ∧ g' 1 = 1) =>
    (mem_stabilizer_set' (Set.toFinite _)).trans (by simp +contextual [fixes])

/-- The permutation `g`, seen through the translation by `l`. -/
def shifted (l : F) (g : Perm F) : Perm F := Equiv.addRight l * g * Equiv.addRight l

theorem shifted_apply (l : F) (g : Perm F) (x : F) : shifted l g x = g (x + l) + l := rfl

theorem shifted_shifted (l : F) (g : Perm F) : shifted l (shifted l g) = g :=
  Equiv.ext fun x => by simp only [shifted_apply, CharTwo.add_cancel_right]

theorem sign_shifted (l : F) (even : sign g = 1) : sign (shifted l g) = 1 := by
  rw [shifted, Perm.sign_mul, Perm.sign_mul, even, mul_one, Int.units_mul_self]

namespace TwiceInvariant

/-- The invariance before the shear moves both components alike. -/
theorem same_mem (h : TwiceInvariant l A) (even : sign g = 1) (zero : g 0 = 0) (one : g 1 = 1) :
    (g, g) ∈ symmetries A :=
  mem_symmetries.2 ⟨⟨zero, one⟩, fun π τ _ _ mem => by rwa [← Pair.smul_of, h.before.smul_mem_iff even]⟩

/-- The invariance after the shear moves the second component by a shifted permutation. -/
theorem shifted_mem (h : TwiceInvariant l A) (even : sign g = 1) (zero : g 0 = 0) (one : g (1 + l) = 1 + l) :
    (g, shifted l g) ∈ symmetries A := by
  have fixes : shifted l g 1 = 1 := by rw [shifted_apply, one, CharTwo.add_cancel_right]
  refine mem_symmetries.2 ⟨⟨zero, fixes⟩, fun π τ first second mem => ?_⟩
  have sheared : Pair.shear l (.of (g * π) (shifted l g * τ)) = g • Pair.shear l (.of π τ) := by
    refine Pair.ext (fun u => by simp [CharTwo.add_self_eq_zero]) fun u => ?_
    simp [shifted_apply, first, second, zero, one, CharTwo.add_cancel_right]
  rw [← (Pair.shear_injective h.ne_one).mem_set_image] at mem ⊢
  rwa [sheared, h.after.smul_mem_iff even]

/-- Every even permutation that fixes `1` is the second component of a symmetry. -/
theorem exists_of_second (h : TwiceInvariant l A) (even : sign g = 1) (one : g 1 = 1) :
    ∃ symmetry ∈ symmetries A, symmetry.2 = g := by
  refine mem_of_two_stabilizers (K := (symmetries A).map (MonoidHom.snd _ _)) (x := 0) (y := l)
    (by have := h.eight_le; omega) zero_ne_one h.ne_one h.ne_zero.symm
    (fun _ even one zero => ⟨_, h.same_mem even zero one, rfl⟩) (fun g even one fixes => ?_) even one
  refine ⟨_, h.shifted_mem (sign_shifted l even) ?_ ?_, shifted_shifted l g⟩
  · rw [shifted_apply, zero_add, fixes, CharTwo.add_self_eq_zero]
  · rw [shifted_apply, CharTwo.add_cancel_right, one]

/-- The second component can be moved alone. Such moves form a normal subgroup, and the two kinds of symmetries differ
by a nontrivial one. -/
theorem second_alone (h : TwiceInvariant l A) (even : sign g = 1) (one : g 1 = 1) : (1, g) ∈ symmetries A := by
  have := h.eight_le
  -- Take an even permutation that fixes `0`, `1` and `1 + l` but not `l`. It differs from its shifted copy at `0`.
  obtain ⟨w, -, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {l, 0, 1, 1 + l}) (t := .univ)
    (Finset.card_le_four.trans_lt (by rw [Finset.card_univ]; omega))
  rw [Finset.mem_insert, not_or] at outside
  obtain ⟨k, k_even, fixes, moves⟩ := exists_even_fixing ({0, 1, 1 + l} : Finset F)
    ((Nat.add_le_add_right Finset.card_le_three 3).trans (by omega)) (x := l) (by simp [h.ne_zero, h.ne_one]) outside.2
  have difference : (k⁻¹ * k, k⁻¹ * shifted l k) ∈ symmetries A :=
    (symmetries A).mul_mem ((symmetries A).inv_mem (h.same_mem k_even (fixes 0 (by simp)) (fixes 1 (by simp))))
      (h.shifted_mem k_even (fixes 0 (by simp)) (fixes _ (by simp)))
  rw [inv_mul_cancel] at difference
  refine mem_of_normalized (K := (symmetries A).comap (MonoidHom.inr _ _)) (k := k⁻¹ * shifted l k) (by omega)
    (fun g even one k mem => ?normal) difference difference.1.2 (fun trivial => outside.1 ?nontrivial) even one
  case normal =>
    obtain ⟨s, symmetry, rfl⟩ := h.exists_of_second even one
    have conjugate : (s.1 * 1 * s.1⁻¹, s.2 * k * s.2⁻¹) ∈ symmetries A :=
      (symmetries A).mul_mem ((symmetries A).mul_mem symmetry mem) ((symmetries A).inv_mem symmetry)
    rwa [mul_one, mul_inv_cancel] at conjugate
  case nontrivial =>
    have at_zero : k 0 = shifted l k 0 := by rw [← inv_mul_eq_one.1 trivial]
    rw [shifted_apply, zero_add, moves, fixes 0 (by simp)] at at_zero
    exact CharTwo.add_eq_zero.1 at_zero.symm

/-- So the two components can be moved independently. -/
theorem pair_mem (h : TwiceInvariant l A) (even : sign g = 1) (even' : sign g' = 1) (zero : g 0 = 0) (one : g' 1 = 1) :
    (g, g') ∈ symmetries A := by
  have first_alone {g g' : Perm F} (even' : sign g' = 1) (mem : (g, g') ∈ symmetries A) : (g, 1) ∈ symmetries A := by
    simpa using (symmetries A).mul_mem mem ((symmetries A).inv_mem (h.second_alone even' mem.1.2))
  have first : (g, 1) ∈ symmetries A :=
    mem_of_two_stabilizers (K := (symmetries A).comap (MonoidHom.inl _ _)) (x := 1) (y := 1 + l)
      (by have := h.eight_le; omega) one_ne_zero (mt CharTwo.add_eq_zero.1 h.ne_one.symm) (by simpa using h.ne_zero)
      (fun _ even zero one => first_alone even (h.same_mem even zero one))
      (fun _ even zero one => first_alone (sign_shifted l even) (h.shifted_mem even zero one)) even zero
  simpa using (symmetries A).mul_mem first (h.second_alone even' one)

/-- **Lemma 11.3,** for the classes with equal signs. The set contains the whole class of each of its members. -/
theorem mem_of_inClass (h : TwiceInvariant l A) {ε : ℤˣ} {P Q : Pair F} (mem : P ∈ A) (hP : P.InClass ε)
    (hQ : Q.InClass ε) : Q ∈ A := by
  -- An even permutation gives any pair the words `0` and `1` at `u = 0`.
  have standard {R : Pair F} (inClass : R.InClass ε) :
      ∃ π τ : Perm F, sign π = ε ∧ sign τ = ε ∧ π 0 = 0 ∧ τ 0 = 1 ∧ (Pair.of π τ ∈ A ↔ R ∈ A) := by
    obtain ⟨⟨g, even : sign g = 1⟩, zero, one⟩ := is_two_pretransitive_iff.1
      (alternatingGroup.isMultiplyPretransitive_of_le (by have := h.eight_le; omega)) inClass.1 zero_ne_one
    have signs (B) : sign (g * R B) = ε := by rw [Perm.sign_mul, even, one_mul, inClass.2]
    have same : Pair.of (g * R 0) (g * R 1) = g • R := Pair.ext (fun _ => rfl) fun _ => rfl
    exact ⟨g * R 0, g * R 1, signs 0, signs 1, zero, one, by rw [same, h.before.smul_mem_iff even]⟩
  obtain ⟨π, τ, π_sign, τ_sign, zero, one, same⟩ := standard hP
  obtain ⟨π', τ', π'_sign, τ'_sign, zero', one', same'⟩ := standard hQ
  obtain ⟨-, preserves⟩ := mem_symmetries.1 <| h.pair_mem (g := π' * π⁻¹) (g' := τ' * τ⁻¹)
    (by rw [Perm.sign_mul, sign_inv, π_sign, π'_sign, Int.units_mul_self])
    (by rw [Perm.sign_mul, sign_inv, τ_sign, τ'_sign, Int.units_mul_self])
    ((congrArg π' (π.symm_apply_eq.2 zero.symm)).trans zero') ((congrArg τ' (τ.symm_apply_eq.2 one.symm)).trans one')
  simpa only [inv_mul_cancel_right, same'] using preserves π τ zero one (same.2 mem)

end TwiceInvariant
end RandomWiring
