import Tanner.Rate

/-!
# The coset complexes of Dinur, Liu and Zhang (Section 6)

A matrix with a single entry off the diagonal has square zero, so Theorem 3.2 applies with three parts. The group is
large because commutators multiply such entries, and going once round the three indices multiplies them by `z`.
-/

namespace Tanner

namespace CosetComplex
open Matrix

variable (F : Type) {K : Type} [Field F] [Field K] [Algebra F K] (c : Fin 3 → K)

theorem isSquareZero [Finite K] : IsSquareZero (steps F c) :=
  .of_algebra (SpecialLinearGroup.coeMonoidHom.comp (group F c).subtype) (fun i => single i (i + 1) (c i))
    (fun _ _ same => Subtype.ext (Subtype.ext same))
    (fun i => single_mul_single_of_ne _ _ _ _ (by revert i; decide) _)
    fun _ _ => by rw [smul_single]; rfl

/-- The group contains `1 + a E_{i, j}`. -/
def Contains (i j : Fin 3) (a : K) : Prop := ∃ g ∈ group F c, g.val = 1 + single i j a

theorem contains_step (i : Fin 3) (t : F) : Contains F c i (i + 1) (t • c i) := ⟨_, (steps F c i t).2, rfl⟩

variable {F c} {i j k : Fin 3} {a b : K}

theorem Contains.add (hji : j ≠ i) : Contains F c i j a → Contains F c i j b → Contains F c i j (a + b)
  | ⟨g, hg, ha⟩, ⟨g', hg', hb⟩ =>
    ⟨g * g', mul_mem hg hg', by simp [ha, hb, mul_add, add_mul, hji, single_add, add_assoc]⟩

theorem Contains.commutator (hki : k ≠ i) (hkj : k ≠ j) :
    Contains F c i j a → Contains F c j k b → Contains F c i k (a * b)
  | ⟨g, hg, ha⟩, ⟨g', hg', hb⟩ => by
    refine ⟨g * g' * (g' * g)⁻¹, mul_mem (mul_mem hg hg') (inv_mem (mul_mem hg' hg)), ?_⟩
    refine (Units.mul_inv_eq_iff_eq_mul (a := (g * g').val) (g' * g).toGL).2 ?_
    rw [SpecialLinearGroup.coe_GL_coe_matrix]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ha, hb, mul_add, add_mul, one_mul, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hki, single_mul_single_of_ne _ _ _ _ hkj, add_zero]
    abel

/-- Three commutators multiply an entry by `z`. -/
theorem Contains.round (ha : Contains F c 0 1 a) : Contains F c 0 1 (c 0 * c 1 * c 2 * a) := by
  have step (i : Fin 3) : Contains F c i (i + 1) (c i) := by simpa using contains_step F c i 1
  have out : Contains F c 0 2 (a * c 1) := ha.commutator (by decide) (by decide) (step 1)
  have back : Contains F c 2 1 (c 2 * c 0) := .commutator (j := 0) (by decide) (by decide) (step 2) (step 0)
  convert out.commutator (by decide) (by decide) back using 1
  ring

/-- The group contains `1 + x c₀ E_{0, 1}` for every `x` in `F (z)`. -/
theorem contains_of_mem_adjoin {x : K} (hx : x ∈ Algebra.adjoin F {c 0 * c 1 * c 2}) : Contains F c 0 1 (x * c 0) := by
  suffices ∀ a : K, (∀ t : F, Contains F c 0 1 (t • a)) → ∀ t : F, Contains F c 0 1 (t • (x * a)) by
    simpa using this _ (contains_step F c 0) 1
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact fun a ha t => by simpa only [Set.mem_singleton_iff.1 hx, mul_smul_comm] using (ha t).round
  | algebraMap r => exact fun a ha t => by simpa only [← Algebra.smul_def, smul_smul] using ha (t * r)
  | add x y _ _ hx hy =>
    exact fun a ha t => by simpa only [add_mul, smul_add] using (hx a ha t).add (by decide) (hy a ha t)
  | mul x y _ _ hx hy => exact fun a ha => mul_assoc x y a ▸ hx _ (hy a ha)

end CosetComplex

open CosetComplex

theorem rate_on_coset_complex : RateOnCosetComplex := by
  rintro F K _ _ _ _ _ h _ c hq hz generates rfl
  refine ⟨?_, rate_bound_equal_factors F _ (group F c) 3 _ h (isSquareZero F c) hq⟩
  choose g mem entry using fun x : K => contains_of_mem_adjoin (F := F) (c := c) (x := x) (generates ▸ Algebra.mem_top)
  refine Fintype.card_le_of_injective (fun x => ⟨g x, mem x⟩) fun x y same => ?_
  refine mul_right_cancel₀ (left_ne_zero_of_mul (left_ne_zero_of_mul hz)) ?_
  simpa only [entry, Matrix.add_apply, Matrix.single_apply_same, add_right_inj] using congrArg (·.1.val 0 1) same

end Tanner
