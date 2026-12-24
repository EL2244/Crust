import Shared.Complexity.Definitions.Bits

/-!
# Reading a table along lines (Section 3 and Lemma 11.2(a))

Extend a table to a polynomial of low degree over a field. The values of such a polynomial on a line sum to zero, so an
entry of the table is the sum of the values at the other points of *any* line through its address.

An address consists of `h` digits from a group `V`, and a field element consists of two digits. So a point of the larger
space is a pair of addresses, and the address `π` is the point `(π, 0)`.
-/

noncomputable section
namespace PlantedXor
open Complexity Finset Function

/-- All that a lookup uses of polynomials. Here `extension k` extends the table whose only 1 is at the address `k`, and
`scale ζ` is multiplication by a nonzero scalar. -/
structure SelfCorrects {G Z : Type} [AddCommGroup G] [DecidableEq G] [Fintype Z] (scale : Z → G × G → G × G)
    (extension : G → G × G → F2) : Prop where
  injective : ∀ ζ, Injective (scale ζ)
  sum_line : ∀ k π v, ∑ ζ, extension k ((π, 0) + scale ζ v) = if k = π then 1 else 0

/-- The addresses may be written in another way. -/
theorem SelfCorrects.rename {G G' Z : Type} [AddCommGroup G] [DecidableEq G] [AddCommGroup G'] [DecidableEq G'] [Fintype Z]
    {scale : Z → G × G → G × G} {extension : G → G × G → F2} (h : SelfCorrects scale extension) (e : G' ≃+ G) :
    SelfCorrects (fun ζ => (e.prodCongr e).symm ∘ scale ζ ∘ e.prodCongr e) fun k => extension (e k) ∘ e.prodCongr e where
  injective ζ := (e.prodCongr e).symm.injective.comp ((h.injective ζ).comp (e.prodCongr e).injective)
  sum_line k π v := by
    have address : e.prodCongr e (π, 0) = (e π, 0) := Prod.ext rfl e.map_zero
    simpa [-Prod.mk_add_mk, address] using h.sum_line (e k) (e π) (e.prodCongr e v)

variable {K V : Type} [Field K] [AddCommGroup V] {h : ℕ}

open Polynomial in
/-- A product of few affine functions sums to zero over the field, because each of its monomials does. -/
theorem sum_prod_affine [Fintype K] {ι : Type} [Fintype ι] (b c : ι → K) (few : Fintype.card ι < Fintype.card K - 1) :
    ∑ t : K, ∏ i, (c i * t + b i) = 0 := by
  have degree : (∏ i, (C (c i) * X + C (b i))).natDegree ≤ Fintype.card ι :=
    (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun _ _ => natDegree_linear_le).trans_eq (mul_one _))
  have expand := eval_eq_sum_range' (degree.trans_lt few)
  simp only [eval_prod, eval_add, eval_mul, eval_C, eval_X] at expand
  rw [sum_congr rfl fun t _ => expand t, sum_comm]
  exact sum_eq_zero fun j lt => by rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one K j (mem_range.1 lt), mul_zero]

variable (ε : V × V ≃+ K)

/-- Coordinate number `i` of a point, as a field element. -/
def coordinate (x : (Fin h → V) × (Fin h → V)) (i : Fin h) : K := ε (x.1 i, x.2 i)

/-- The point `ζ x`. -/
def rescale (ζ : {ζ : V × V // ζ ≠ 0}) (x : (Fin h → V) × (Fin h → V)) : (Fin h → V) × (Fin h → V) :=
  (fun i => (ε.symm (ε ζ.1 * coordinate ε x i)).1, fun i => (ε.symm (ε ζ.1 * coordinate ε x i)).2)

theorem coordinate_add (x y : (Fin h → V) × (Fin h → V)) (i : Fin h) :
    coordinate ε (x + y) i = coordinate ε x i + coordinate ε y i := map_add ε (x.1 i, x.2 i) (y.1 i, y.2 i)

theorem coordinate_rescale (ζ) (x : (Fin h → V) × (Fin h → V)) (i : Fin h) :
    coordinate ε (rescale ε ζ x) i = ε ζ.1 * coordinate ε x i := ε.apply_symm_apply _

theorem coordinate_injective : Injective (coordinate (h := h) ε) := fun x y eq => by
  simpa [coordinate, funext_iff, Prod.ext_iff, forall_and] using eq

theorem rescale_injective (ζ) : Injective (rescale (h := h) ε ζ) := fun x y eq =>
  coordinate_injective ε <| funext fun i => mul_left_cancel₀ (ε.map_ne_zero_iff.2 ζ.2) <| by
    rw [← coordinate_rescale, eq, coordinate_rescale]

variable [Fintype V] [DecidableEq V]

/-- Lagrange's polynomial, which is 1 at the address `k` and 0 at all other addresses. -/
def lagrange (k : Fin h → V) (x : Fin h → K) : K :=
  ∏ p : Fin h × {d : V // d ≠ 0}, (x p.1 + ε (p.2.1 - k p.1, 0)) * (ε (p.2.1, 0))⁻¹

theorem lagrange_address (k π : Fin h → V) : lagrange ε k (coordinate ε (π, 0)) = if k = π then 1 else 0 := by
  have factor (i : Fin h) (d : V) : coordinate ε (π, 0) i + ε (d - k i, 0) = ε (π i + (d - k i), 0) := by
    simp [coordinate, ← map_add]
  simp only [lagrange, factor]
  split_ifs with eq
  · exact prod_eq_one fun p _ => by simp [eq, p.2.2]
  · obtain ⟨i, ne⟩ := ne_iff.1 eq
    exact prod_eq_zero (mem_univ (i, ⟨k i - π i, sub_ne_zero.2 ne⟩)) (by simp)

/-- Its degree is below the size of the field, so it sums to zero on every line. -/
theorem sum_lagrange_line [Fintype K] [Nontrivial V] (few : h ≤ Fintype.card V) (k : Fin h → V) (x v : Fin h → K) :
    ∑ t : K, lagrange ε k (fun i => x i + t * v i) = 0 := by
  refine Eq.trans (sum_congr rfl fun t _ => prod_congr rfl fun p _ => by ring) (sum_prod_affine
    (fun p : Fin h × {d : V // d ≠ 0} => (x p.1 + ε (p.2.1 - k p.1, 0)) / ε (p.2.1, 0)) (fun p => v p.1 / ε (p.2.1, 0)) ?_)
  have two : 1 < Fintype.card V := Fintype.one_lt_card
  have nonzero : Fintype.card {d : V // d ≠ 0} < Fintype.card V := Fintype.card_subtype_lt (x := 0) (by simp)
  rw [Fintype.card_prod, Fintype.card_fin, ← Fintype.card_congr ε.toEquiv, Fintype.card_prod, Nat.lt_sub_iff_add_lt]
  nlinarith

/-- **Self-correction.** We return from the field to bits by an additive map `bit` that fixes 1. -/
theorem selfCorrects_lagrange [Fintype K] [Nontrivial V] (few : h ≤ Fintype.card V) (bit : K →+ F2) (one : bit 1 = 1) :
    SelfCorrects (rescale (h := h) ε) fun k x => bit (lagrange ε k (coordinate ε x)) where
  injective := rescale_injective ε
  sum_line k π v := by
    let F (ζ : V × V) := bit (lagrange ε k fun i => coordinate ε (π, 0) i + ε ζ * coordinate ε v i)
    have whole : ∑ ζ, F ζ = 0 := by
      rw [← map_sum, ← map_zero bit, ← sum_lagrange_line ε few k (coordinate ε (π, 0)) (coordinate ε v)]
      exact congrArg bit (Equiv.sum_comp ε.toEquiv fun t =>
        lagrange ε k fun i => coordinate ε (π, 0) i + t * coordinate ε v i)
    have centre : F 0 = if k = π then 1 else 0 := by
      simp only [F, map_zero, zero_mul, add_zero, lagrange_address, apply_ite bit, one]
    rw [Fintype.sum_eq_add_sum_subtype_ne F 0, CharTwo.add_eq_zero] at whole
    rw [← centre, whole]
    refine sum_congr rfl fun ζ _ => congrArg (fun x => bit (lagrange ε k x)) (funext fun i => ?_)
    rw [coordinate_add, coordinate_rescale]

end PlantedXor
