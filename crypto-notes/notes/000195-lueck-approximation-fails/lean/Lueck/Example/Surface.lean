import Lueck.Background.Lang
import Lueck.Background.PolynomialFunctions
import Lueck.Groups.Congruence

/-!
# The first cover with many solutions

The surface `w ^ q - w = x ^ h (y ^ q - y)` falls apart into straight lines above each row and column of the grid. These
lines form the congruence cover for `m = 3`, and polynomials in `x`, `y`, `w` and `v = w ^ h - x y ^ h` give solutions
on it.
-/

noncomputable section

open Module Polynomial

namespace Lueck

section Surface

variable (F : Type) {K : Type} [Field F] [Fintype F] [Field K] [Algebra F K] {q : ℕ} (hq : Fintype.card F = q)

include hq

/-- The solutions of `w ^ q - w = z` differ from one another by the elements of `F`. -/
theorem fibre_eq_range {z w₀ : K} (h : w₀ ^ q - w₀ = z) :
    {w | w ^ q - w = z} = Set.range fun c : F => algebraMap F K c + w₀ := by
  subst hq h
  ext w
  obtain ⟨w, rfl⟩ := add_right_surjective w₀ w
  have additive := FiniteField.add_pow_card_pow (K := F) w w₀ 1
  rw [pow_one] at additive
  simp [additive, add_sub_add_comm, sub_eq_zero, FiniteField.pow_card_eq_self_iff]

/-- Over an algebraically closed field there are always `q` of them, so the surface does not branch. -/
theorem card_fibre [IsAlgClosed K] (z : K) : Nat.card {w : K | w ^ q - w = z} = q := by
  obtain ⟨w₀, root⟩ := exists_pow_sub_self_eq (q := q) (hq ▸ Fintype.one_lt_card) z
  rw [fibre_eq_range F hq root,
    Nat.card_range_of_injective fun _ _ e => (algebraMap F K).injective (add_right_cancel e),
    Nat.card_eq_fintype_card, hq]

end Surface

/-- The functions `wⁱ (w ^ h - c)ʲ` with `i, j < h` are independent on a field with `h²` elements, since their degrees
differ. -/
theorem eq_zero_of_sum_eq_zero {F : Type} [Field F] [Fintype F] {h : ℕ} (card : Fintype.card F = h ^ 2) (c : F)
    {a : Fin h × Fin h → F} (zero : ∀ w : F, ∑ z, a z * (w ^ z.2.val * (w ^ h - c) ^ z.1.val) = 0) : a = 0 := by
  funext z
  have pos := z.1.pos
  let P : Sequence F := ⟨fun n => X ^ (n % h) * (X ^ h - C c) ^ (n / h), fun n => by
    rw [degree_mul, degree_X_pow, degree_pow, degree_X_pow_sub_C pos, nsmul_eq_mul]
    exact_mod_cast n.mod_add_div' h⟩
  have sum : ∑ z, a z • P (finProdFinEquiv z) = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero .univ
    (mem_degreeLT.1 <| Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ <| mem_degreeLT.2 <| by
      rw [P.degree_eq, Finset.card_univ, card, sq]; exact Nat.cast_lt.2 (Fin.isLt _))
    fun w _ => by
      simpa [eval_finsetSum, P, Nat.add_mul_div_left _ _ pos, Nat.mod_eq_of_lt, Nat.div_eq_of_lt] using zero w
  exact Fintype.linearIndependent_iff.1
    (P.linearIndependent.comp _ (Fin.val_injective.comp finProdFinEquiv.injective)) a sum z

namespace Setting

variable {S : Setting}

/-- The height of a walk on the surface. -/
def w (g : S.G) : S.F := term g 2 0 0

@[simp] theorem w_one : w (1 : S.G) = 0 := by simp [w]

/-- The rows are level. -/
@[simp] theorem w_mul_u₁ (g : S.G) (t : S.F) : w (g * S.u₁ t) = w g := by simp [w, term_mul_u₁, term_one]

/-- The column above `x` has slope `x ^ h`. -/
@[simp] theorem w_mul_u₂ (g : S.G) (t : S.F) : w (g * S.u₂ t) = w g + x g ^ S.h * t := by
  simp [w, term_mul_u₂, term_one]

theorem term_two (g : S.G) : term g 2 = !![w g, 0; 0, x g ^ S.h * y g - w g] := by
  induction g using walk_induction with
  | one => ext i j; fin_cases i <;> fin_cases j <;> simp
  | row g t ih => rw [term_mul_u₁, ih, term_one]; simp [add_pow_h]; ring
  | column g t ih => rw [term_mul_u₂, ih, term_one]; simp; ring

theorem mk_eq_mk_three {g g' : S.G} : (g : S.G ⧸ S.N 3) = g' ↔ (x g, y g, w g) = (x g', y g', w g') := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨ex, ey⟩ : x g = x g' ∧ y g = y g' := by
      simpa [mem_H, neg_add_eq_zero] using N_le_H (by decide) (QuotientGroup.eq.1 e)
    rw [ex, ey, w, w, reduction_eq_iff.1 (mk_eq_mk_iff.1 e) 2 (by decide)]
  · simp only [Prod.mk.injEq] at e
    refine mk_eq_mk_iff.2 (reduction_eq_iff.2 fun k hk => ?_)
    interval_cases k <;> simp [term_one, term_two, e]

variable (S) in
/-- The position and the height are coordinates on the cover. -/
theorem exists_coordinates : ∃ e : S.G ⧸ S.N 3 ≃ S.F × S.F × S.F, ∀ g : S.G, e g = (x g, y g, w g) := by
  refine ⟨.ofBijective (Quotient.lift (fun g => (x g, y g, w g)) fun _ _ e => mk_eq_mk_three.1 (Quotient.sound e))
    ⟨?_, ?_⟩, fun _ => rfl⟩
  · exact QuotientGroup.forall_mk.2 fun _ => QuotientGroup.forall_mk.2 fun _ => mk_eq_mk_three.2
  · refine fun (a, b, c) =>
      ⟨(1 * S.u₁ 1 * S.u₂ c * S.u₁ (-1) * S.u₂ (b - c) * S.u₁ a : S.G), (Quotient.lift_mk ..).trans ?_⟩
    simp only [w_mul_u₁, w_mul_u₂]
    simp [S.h_ne_zero]

theorem relIndex_N_three : (S.N 3).relIndex S.H = S.q := by
  obtain ⟨e, -⟩ := S.exists_coordinates
  refine Nat.eq_of_mul_eq_mul_right (m := S.H.index) (N_two (S := S) ▸ Subgroup.index_pos) ?_
  rw [Subgroup.relIndex_mul_index (N_le_H (by decide)), index_H, Subgroup.index, Nat.card_congr e]
  simp [card_F, q, sq]

/-- The mirror image of the height: it is linear along the rows and constant on the columns. -/
def v (g : S.G) : S.F := w g ^ S.h - x g * y g ^ S.h

theorem v_mul_u₁ (g : S.G) (t : S.F) : v (g * S.u₁ t) = v g + -y g ^ S.h * t := by simp [v]; ring

theorem v_mul_u₂ (g : S.G) (t : S.F) : v (g * S.u₂ t) = v g := by
  have twice : (x g ^ S.h) ^ S.h = x g := by rw [← pow_mul, ← sq, ← card_F, FiniteField.pow_card]
  simp [v, add_pow_h, mul_pow, twice]; ring

open degreeAtMost in
/-- The products `wⁱ vʲ xᵃ yᵇ` with `i, j < h` and `a, b ≤ h + 1` are independent solutions. -/
theorem le_finrank_solutions_three : S.h ^ 2 * (S.h + 2) ^ 2 ≤ finrank S.F (S.solutions (S.N 3)) := by
  obtain ⟨e, he⟩ := S.exists_coordinates
  have solution (z : (Fin S.h × Fin S.h) × Fin (S.h + 2) × Fin (S.h + 2)) : ∃ f : S.solutions (S.N 3),
      ∀ g : S.G, f.1 g = w g ^ z.1.2.val * v g ^ z.1.1.val * (x g ^ z.2.1.val * y g ^ z.2.2.val) := by
    obtain ⟨⟨j, i⟩, a, b⟩ := z
    let f (z : S.F × S.F × S.F) :=
      z.2.2 ^ i.val * (z.2.2 ^ S.h - z.1 * z.2.1 ^ S.h) ^ j.val * (z.1 ^ a.val * z.2.1 ^ b.val)
    have hf (g : S.G) : f (e g) = w g ^ i.val * v g ^ j.val * (x g ^ a.val * y g ^ b.val) := congrArg f (he g)
    refine ⟨⟨fun g => f (e g), QuotientGroup.forall_mk.2 fun g => ?_⟩, hf⟩
    simp only [← QuotientGroup.mk_mul, hf, v_mul_u₁, v_mul_u₂]
    have row := mul (mul (pow (const (w g)) i) (pow (affine (v g) (-y g ^ S.h)) j))
      (mul (pow (affine (x g) 1) a) (pow (const (y g)) b))
    have column := mul (mul (pow (affine (w g) (x g ^ S.h)) i) (pow (const (v g)) j))
      (mul (pow (const (x g)) a) (pow (affine (y g) 1) b))
    exact ⟨by simpa using mono row (e := S.d) (by rw [d]; omega),
      by simpa using mono column (e := S.d) (by rw [d]; omega)⟩
  choose f hf using solution
  suffices h : LinearIndependent S.F f by simpa [sq] using h.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.2 fun c zero (z, a, b) => ?_
  have few : S.h + 1 < (Finset.univ : Finset S.F).card :=
    lt_of_le_of_lt (by have := S.h_ne_zero; rw [d]; omega) d_lt_card
  -- Above each point `(s, t)` of the grid, the coefficient of `wⁱ vʲ` vanishes.
  have above (s t : S.F) : (fun z => ofCoeffs (fun a => ofCoeffs (fun b => c (z, a, b)) t) s) = 0 := by
    refine eq_zero_of_sum_eq_zero S.card_F (s * t ^ S.h) fun height => ?_
    obtain ⟨g, hg⟩ := QuotientGroup.exists_mk.1 (e.surjective (s, t, height))
    obtain ⟨rfl, rfl, rfl⟩ : x g = s ∧ y g = t ∧ w g = height := by simpa [he] using hg
    refine .trans ?_ (congrFun (congrArg Subtype.val zero) g)
    rw [Submodule.coe_sum, Finset.sum_apply, Fintype.sum_prod_type (α₁ := Fin S.h × Fin S.h)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ofCoeffs_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Submodule.coe_smul, Pi.smul_apply,
      hf, v, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact congrFun (eq_zero_of_ofCoeffs few fun t _ =>
    congrFun (eq_zero_of_ofCoeffs few fun s _ => congrFun (above s t) z) a) b

end Setting

end Lueck
