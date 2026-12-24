import Shared.Probability.Triangular
import TensorIsomorphism.Basic.LinearAlgebra

/-!
# Masks on lists hide from circuits with very few gates

This tests the definitions of the assumptions on tensors, forms and generator matrices: no trivial attacker refutes
them. A circuit with `S` gates looks at no more than `2 S + 1` slices. Those slices of `[x]` almost always contain
independent combinations of the other slices of `x`, and then they are exactly uniform.
-/

noncomputable section
namespace TensorIsomorphism.Sanity
open Complexity Cryptography Matrix Finset
open scoped Matrix.Module

/-- A circuit with `S` gates reads at most `2 S + 1` bits. -/
theorem exists_bits_read {X : Type} [Bits X] {D : X → F2} {S : ℕ} (h : HasCirc D S) :
    ∃ I : Finset (Idx X), #I ≤ 2 * S + 1 ∧ ∀ x y, (∀ i ∈ I, bit i x = bit i y) → D x = D y := by
  classical
  obtain ⟨s, le, wires, gates, output⟩ := h
  -- Each wire depends only on the bits that some gate reads, and one more.
  suffices ∃ I : Finset (Idx X), #I ≤ 2 * s ∧
      ∀ w ∈ wires, ∃ J : Finset (Idx X), #J ≤ 1 ∧ ∀ x y, (∀ i ∈ I ∪ J, bit i x = bit i y) → w x = w y by
    obtain ⟨I, few, reads⟩ := this
    obtain ⟨J, one, reads⟩ := reads _ (output ())
    exact ⟨I ∪ J, (card_union_le ..).trans (by omega), reads⟩
  clear le output
  induction gates with
  | start =>
    refine ⟨∅, le_rfl, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨{i}, by simp, by simp⟩, ⟨∅, by simp, by simp⟩]
  | gate op _ ha hb ih =>
    obtain ⟨I, few, reads⟩ := ih
    obtain ⟨A, oneA, readsA⟩ := reads _ ha
    obtain ⟨B, oneB, readsB⟩ := reads _ hb
    refine ⟨I ∪ A ∪ B, by have := card_union_le (I ∪ A) B; have := card_union_le I A; omega, ?_⟩
    rintro w (rfl | old)
    · exact ⟨∅, by simp, fun x y same =>
        congrArg₂ op (readsA x y fun i hi => same i (by grind)) (readsB x y fun i hi => same i (by grind))⟩
    · obtain ⟨J, one, reads⟩ := reads w old
      exact ⟨J, one, fun x y same => reads x y fun i hi => same i (by grind)⟩

variable {F : GF} {k : ℕ} (I : Finset (Fin k))

/-- The rows `I` of `R` are independent even without the columns `I`. -/
def Spreads (R : Mat F k k) : Prop :=
  (R.submatrix (Subtype.val : I → _) (Subtype.val : {j // j ∉ I} → _)).rank = Fintype.card I

theorem pr_not_spreads_le : (unif (GLn F k)).pr (fun R => ¬Spreads I R.val) ≤ 4 * F.q ^ (2 * #I) / F.q ^ k := by
  have quarter := quarter_lt_pr_isUnit (n := Fin k) (K := F)
  have : Nonempty {R : Mat F k k // IsUnit R} := ⟨⟨1, isUnit_one⟩⟩
  have units : (law fun R : GLn F k => (⟨R.val, R.isUnit⟩ : {R // IsUnit R})) = unif _ :=
    law_bijective ⟨fun _ _ eq => Units.ext (congrArg Subtype.val eq), fun R => ⟨R.2.unit, rfl⟩⟩
  have conditioned : (law fun R : GLn F k => R.val) = (unif _).cond IsUnit :=
    (law_comp units Subtype.val).trans (unif_cond_eq_law _).symm
  have anyMatrix : (unif (Mat F k k)).pr (¬Spreads I ·) ≤ F.q ^ (2 * #I) / F.q ^ k := by
    refine ((pr_unif_comp (law_submatrix Subtype.val_injective Subtype.val_injective) _).trans_le
      (pr_rank_ne_card_height_le (m := I) (n := {j // j ∉ I}) (K := F))).trans_eq ?_
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, GF.card,
      pow_sub₀ _ F.cast_pos.ne' (by simpa using card_le_univ I), ← div_eq_mul_inv, div_div_eq_mul_div, two_mul, pow_add]
  rw [← pr_law (fun R : GLn F k => R.val) (¬Spreads I ·), conditioned]
  exact (Law.pr_cond_le (by linarith) _).trans
    ((div_le_div₀ ((Law.pr_nonneg ..).trans anyMatrix) anyMatrix (by norm_num) quarter.le).trans_eq (by ring))

variable {V H : Type} [AddCommGroup V]

/-- The slices `I` of two lists. -/
def keep : (Fin k → V) × (Fin k → V) →+ (I → V) × (I → V) :=
  .mk' (fun p => (fun i => p.1 i, fun i => p.2 i)) fun _ _ => rfl

theorem keep_surjective : Function.Surjective (keep (V := V) I) := fun (a, b) =>
  ⟨(Function.extend Subtype.val a 0, Function.extend Subtype.val b 0),
    Prod.ext (funext (Subtype.val_injective.extend_apply a 0)) (funext (Subtype.val_injective.extend_apply b 0))⟩

variable [Module F V] (change : H → V →ₗ[F] V)

/-- A mask that applies one linear map to every slice, and mixes the list. -/
def maskList (g : GLn F k × H) (x : Fin k → V) : Fin k → V := g.1 • (change g.2).mapMatrixModule _ x

variable [Finite V] (onto : ∀ h, Function.Surjective (change h))
include onto

theorem law_keep_masked {g : GLn F k × H} (spreads : Spreads I g.1.val) :
    (law fun x => keep I (x, maskList change g x)) = unif _ := by
  obtain ⟨R, h⟩ := g
  obtain ⟨C, inverse⟩ := rank_eq_card_height_iff_exists_right_inverse.1 spreads
  obtain ⟨undo, undone⟩ := (onto h).hasRightInverse
  refine law_of_surjective ((keep I).comp (.mk' (fun x => (x, maskList change (R, h) x)) fun x x' => Prod.ext rfl
    (by simp [maskList]))) fun (a, b) => ?_
  -- The other slices make up what the slices in `I` fail to contribute.
  let missing (i : I) := b i - ∑ j : I, R.val i j • change h (a j)
  let x (j : Fin k) : V := if mem : j ∈ I then a ⟨j, mem⟩ else undo (∑ i, C ⟨j, mem⟩ i • missing i)
  have inside (j : I) : x j = a j := dite_eq_left j.2
  have outside (j : {j // j ∉ I}) : change h (x j) = ∑ i, C j i • missing i := by
    rw [show x j = _ from dite_eq_right j.2, undone]
  refine ⟨x, Prod.ext (funext inside) (funext fun i => ?_)⟩
  have made_up : ∑ j : {j // j ∉ I}, R.val i j • ∑ i', C j i' • missing i' = missing i := by
    have entry (i' : I) : ∑ j : {j // j ∉ I}, R.val i j * C j i' = if i = i' then 1 else 0 :=
      congrFun (congrFun inverse i) i'
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, entry]
  show ∑ j, R.val i j • change h (x j) = b i
  rw [← sum_add_sum_compl I, ← sum_coe_sort I, sum_subtype Iᶜ (p := (· ∉ I)) (by simp)]
  simp only [inside, outside]
  rw [made_up]
  exact add_sub_cancel ..

variable [Finite H] [Nonempty H]

/-- On a few slices, `(x, [x])` is statistically close to `(x, x')`. -/
theorem close_on_slices : Close (4 * F.q ^ (2 * #I) / F.q ^ k)
    ((maskedPair (unif (Fin k → V)) (maskList change)).map (keep I))
    (((unif (Fin k → V)).prod (unif (Fin k → V))).map (keep I)) := by
  have close := Close.of_bad (unif (GLn F k × H)) (bad := fun g => ¬Spreads I g.1.val)
    (f := fun g => law fun x => keep I (x, maskList change g x)) (g := fun _ => unif _)
    fun _ h => law_keep_masked I change onto (not_not.1 h)
  rw [Law.bind_const, pr_unif_fst fun R : GLn F k => ¬Spreads I R.val] at close
  have swap {X G Y : Type} [Finite G] [Nonempty G] (μ : Law X) (mask : G → X → X) (φ : X × X → Y) :
      (maskedPair μ mask).map φ = (unif G).bind fun g => μ.map fun x => φ (x, mask g x) :=
    μ.bind_comm (unif G) fun x g => .pure (φ (x, mask g x))
  rw [swap, unif_prod_unif, unif_map, law_of_surjective _ (keep_surjective I)]
  exact close.mono (pr_not_spreads_le I)

/-- **Circuits with far fewer gates than there are slices have exponentially small advantage.** -/
theorem lists_hide_from_few_gates [Bits V] (k S : ℕ) :
    MasksHide .classical (unif (Fin k → V)) (maskList change) S (4 * F.q ^ (4 * S + 2) / F.q ^ k) := by
  intro D circuit
  obtain ⟨J, few, reads⟩ := exists_bits_read circuit
  obtain ⟨I, fewer, covers⟩ : ∃ I : Finset (Fin k), #I ≤ #J ∧ ∀ i ∈ J, Sum.elim Sigma.fst Sigma.fst i ∈ I :=
    ⟨J.image (Sum.elim Sigma.fst Sigma.fst), card_image_le, fun _ => mem_image_of_mem _⟩
  have factors : D.FactorsThrough (keep I) := fun p p' same => reads _ _ <| by
    rintro (i | i) mem
    · exact congrArg (bit i.2) (congrFun (congrArg Prod.fst same) ⟨i.1, covers _ mem⟩)
    · exact congrArg (bit i.2) (congrFun (congrArg Prod.snd same) ⟨i.1, covers _ mem⟩)
  obtain ⟨E, rfl⟩ := (Function.factorsThrough_iff D).1 factors
  have close := close_on_slices I change onto (E · = 1)
  rw [Law.pr_map, Law.pr_map] at close
  exact close.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_two.trans F.two_le_cast) (by omega)) zero_le_four) (pow_pos F.cast_pos _).le)

end TensorIsomorphism.Sanity
