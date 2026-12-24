import AESIndependence.Rounds.Keyed
import AESIndependence.Word.GaussSums
import AESIndependence.Word.Scalings

/-!
# Inversion on any number of inputs

Inversion satisfies the relation of the Möbius transformations up to a transposition `(0 x)`. So what two keys leave of
a vector is governed by the sum of the `q - 1` vectors `(0 x) d_{x²} f`, and we show that these are nearly orthogonal.

The argument is the paper's, but it is carried out over the reals, with sums of operators in place of characters. The
inner product of two of the vectors involves a 3-cycle, and a key addition, which does not change it, rotates the three
points of the cycle. After that rotation the sum of the inner products is a Jacobi sum, which is bounded here through
Gauss sums (`Word/GaussSums`).
-/

noncomputable section
namespace AESIndependence.Word
open Equiv Finset
open scoped RealInnerProductSpace

variable {F E : Type} [Field F] [DecidableEq F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : OrthRep (Perm F) E) {f : E}

/-- The Möbius relation, corrected at the point zero. -/
theorem inversion_relation [CharP F 2] (c : Fˣ) : inversion F * addKey (c : F) * inversion F =
    addKey (c : F)⁻¹ * inversion F * swap 0 (c : F) * scale (c * c) * addKey (c : F)⁻¹ := by
  have := c.ne_zero
  ext x
  simp only [Perm.mul_apply, inversion_apply, addKey_apply, scale_apply, swap_apply_def, Units.val_mul]
  grind

/-- The vector `(0 a) d_b f`. -/
def swapped (f : E) (a b : Fˣ) : E := ρ (swap 0 (a : F)) (ρ (scale b) f)

@[simp] theorem norm_swapped (f : E) (a b : Fˣ) : ‖swapped ρ f a b‖ = ‖f‖ := by simp [swapped]

theorem scale_swapped (f : E) (a b c : Fˣ) : ρ (scale c) (swapped ρ f a b) = swapped ρ f (c * a) (c * b) := by
  rw [swapped, ← ρ.mul_apply, mul_swap_eq_swap_mul]
  simp [swapped, ρ.mul_apply]

/-- Adding the key `x` turns the 3-cycle on `0, x, y` into that on `x, 0, z`. -/
theorem inner_swapped_rotate [CharP F 2] (hT : ρ.Fixed (translations F) f) {x y z : Fˣ} (h : (x + y + z : F) = 0)
    (b b' : Fˣ) : ⟪swapped ρ f x b, swapped ρ f y b'⟫ = ⟪swapped ρ f z b, swapped ρ f x b'⟫ := by
  have fixed (b : Fˣ) : ρ.Fixed (translations F) (ρ (scale b) f) :=
    hT.map fun g hg => by simpa using (scalings_normalize (inv_mem (scale_mem b)) g).1 hg
  have rotate : swap 0 (x : F) * swap 0 (y : F) =
      addKey (x : F) * swap 0 (z : F) * swap 0 (x : F) * addKey (x : F) := by
    have := x.ne_zero; have := y.ne_zero; have := z.ne_zero
    ext w
    simp only [Perm.mul_apply, addKey_apply, swap_apply_def]
    grind
  simp only [swapped, ρ.inner_map_left (swap _ _), swap_inv]
  simpa only [ρ.mul_apply, fixed b' _ (addKey_mem _), real_inner_comm (ρ (scale b) f), ρ.inner_map_right (addKey _),
    fixed b _ (inv_mem (addKey_mem _))] using congrArg (⟪ρ (scale b) f, ρ · (ρ (scale b') f)⟫) rotate

variable [Fintype F]

/-- A torus acts on families of vectors, scaling the vectors by `α` and their indices by `β`. -/
def onFamilies {K : Type} [Group K] (α β : K →* Fˣ) : OrthRep K (PiLp 2 fun _ : Fˣ => E) where
  act.toFun k :=
    ⟨⟨fun Φ => .toLp 2 fun w => ρ (scale (α k)) (Φ (w * β k)), fun _ _ => PiLp.ext fun _ => map_add _ _ _⟩,
      fun _ _ => PiLp.ext fun _ => map_smul _ _ _⟩
  act.map_one' := by ext; simp
  act.map_mul' k l := by ext; simp [mul_assoc]
  inner_map_map k Φ Ψ := Fintype.sum_equiv (Equiv.mulRight (β k)) _ _ fun w => ρ.inner_map_map _ _ _
  finite := have := ρ.finite; inferInstance

theorem sum_triples {X M : Type} [Fintype X] [AddCommMonoid M] (φ : (Fin 3 → X) → M) :
    ∑ c, φ c = ∑ x, ∑ y, ∑ z, φ ![x, y, z] := by
  simp only [← Fintype.sum_prod_type']
  have eta (c : Fin 3 → X) : ![c 0, c 1, c 2] = c := funext fun i => by fin_cases i <;> rfl
  let e : (Fin 3 → X) ≃ X × X × X := ⟨fun c => (c 0, c 1, c 2), fun p => ![p.1, p.2.1, p.2.2], eta, fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ fun c => congrArg φ (eta c).symm

variable [CharP F 2]

/-- The solutions of `x + y + z = 0` are the pairs with `x ≠ y`. -/
theorem sum_torusSolutions_three (K : Fˣ → Fˣ → ℝ) :
    ∑ c ∈ torusSolutions fun _ : Fin 3 => (1 : F), K (c 0) (c 1) = ∑ x, ∑ y, K x y - ∑ x, K x x := by
  have third (x y : Fˣ) :
      ∑ z : Fˣ, (if (x + y + z : F) = 0 then K x y else 0) = K x y - if x = y then K x y else 0 := by
    have := sum_eq_add_sum_units fun z : F => if x + y + z = 0 then K x y else 0
    simp only [add_zero, CharTwo.add_eq_zero, sum_ite_eq, mem_univ, ite_true, Units.ext_iff] at this ⊢
    linarith
  rw [torusSolutions, sum_filter, sum_triples]
  simp [Fin.sum_univ_three, third, sum_sub_distrib]

/-- The vectors `(0 x) d_{x²} f` are nearly orthogonal. -/
theorem sq_norm_sum_swapped_le (hT : ρ.Fixed (translations F) f) (hD : ρ.avg (scalings F) f = 0) :
    ‖∑ x, swapped ρ f x (x * x)‖ ^ 2 ≤ (Fintype.card F - 1) * (1 + √(Fintype.card F : ℝ)) * ‖f‖ ^ 2 := by
  let e (i : Fin 3) : (Fin 3 → Fˣ) →* Fˣ := Pi.evalMonoidHom _ i
  let σ := onFamilies ρ (e 0 / e 2) (e 2 / (e 0 * e 0 * e 0) * (e 1 * e 1))
  let Φ : PiLp 2 fun _ : Fˣ => E := .toLp 2 (swapped ρ f 1)
  have act (c : Fin 3 → Fˣ) (w : Fˣ) :
      σ c Φ w = ρ (scale (c 0 / c 2)) (swapped ρ f 1 (w * (c 2 / (c 0 * c 0 * c 0) * (c 1 * c 1)))) := rfl
  -- The whole torus averages the family to zero, because `c 1` runs through all scalings of `f`.
  have mean : ∑ c, σ c Φ = 0 := PiLp.ext fun w => by
    have squares (b : Fˣ) : ∑ y : Fˣ, swapped ρ f 1 (b * (y * y)) = 0 := by
      have : ∑ y : Fˣ, ρ (scale y) f = 0 := by simpa [scalings, ρ.avg_range] using hD
      rw [mul_self_bijective.sum_comp fun y => swapped ρ f 1 (b * y)]
      simp only [swapped, map_mul, Module.End.mul_apply, ← map_sum, this, map_zero]
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_triples]
    refine sum_eq_zero fun x _ => sum_comm.trans (sum_eq_zero fun z _ => ?_)
    simp [act, ← map_sum, ← mul_assoc w, squares]
  -- After the rotation, the inner products of distinct vectors are matrix entries of `σ`.
  have entry (c) (hc : c ∈ torusSolutions fun _ : Fin 3 => (1 : F)) : ⟪Φ, σ c Φ⟫ =
      ∑ l : Fˣ, ⟪swapped ρ f (l * c 0) (l * c 0 * (l * c 0)), swapped ρ f (l * c 1) (l * c 1 * (l * c 1))⟫ := by
    have sum : (c 0 + c 1 + c 2 : F) = 0 := by simpa [torusSolutions, Fin.sum_univ_three] using hc
    refine (Fintype.sum_equiv (Equiv.mulRight (c 0 * c 0 / c 2)) _ _ fun l => ?_).symm
    rw [inner_swapped_rotate ρ hT (z := l * c 2) (by push_cast; linear_combination (l : F) * sum), act,
      ← ρ.inner_map_map (scale (l * c 2)) (Φ _)]
    simp only [Φ, scale_swapped, Equiv.coe_mulRight]
    have := (c 0).ne_zero; have := (c 2).ne_zero
    congr 2 <;> ext <;> simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_one] <;> field_simp
  have offDiagonal : ⟪Φ, ∑ c ∈ torusSolutions fun _ : Fin 3 => (1 : F), σ c Φ⟫ =
      (Fintype.card F - 1) * (‖∑ x, swapped ρ f x (x * x)‖ ^ 2 - (Fintype.card F - 1) * ‖f‖ ^ 2) := by
    have shifted (l : Fˣ) : ∑ x, swapped ρ f (l * x) (l * x * (l * x)) = ∑ x, swapped ρ f x (x * x) :=
      Equiv.sum_comp (Equiv.mulLeft l) fun x => swapped ρ f x (x * x)
    rw [inner_sum, sum_congr rfl entry, sum_comm, sum_congr rfl fun l _ => sum_torusSolutions_three fun x y =>
      ⟪swapped ρ f (l * x) (l * x * (l * x)), swapped ρ f (l * y) (l * y * (l * y))⟫]
    simp only [← inner_sum, ← sum_inner, shifted, real_inner_self_eq_norm_sq, norm_swapped, sum_const, card_univ,
      nsmul_eq_mul, cast_card_units]
  have length : ‖Φ‖ ^ 2 = (Fintype.card F - 1) * ‖f‖ ^ 2 := by simp [Φ, PiLp.norm_sq_eq_of_L2, cast_card_units]
  have q : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.2 Fintype.one_lt_card
  have jacobi : ‖∑ c ∈ torusSolutions fun _ : Fin 3 => (1 : F), σ c Φ‖ ≤
      (Fintype.card F - 1) * √(Fintype.card F : ℝ) * ‖Φ‖ := by
    refine le_of_mul_le_mul_left ((norm_sum_torusSolutions_le σ (fun _ => one_ne_zero) mean).trans_eq ?_) cast_card_pos
    rw [Fintype.card_fin, pow_succ, Real.sq_sqrt cast_card_pos.le]; ring
  have := offDiagonal.ge.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left jacobi (norm_nonneg _)))
  rw [mul_left_comm, ← sq, length] at this
  exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 q)

theorem sq_norm_avg_inversion_le (hT : ρ.Fixed (translations F) f) (hD : ρ.avg (scalings F) f = 0) :
    Fintype.card F * ‖ρ.avg (translations F) (ρ (inversion F) f)‖ ^ 2 ≤
      (1 + √((Fintype.card F - 1) * (1 + √(Fintype.card F : ℝ)))) * ‖f‖ ^ 2 := by
  have square : Fintype.card F * ‖ρ.avg (translations F) (ρ (inversion F) f)‖ ^ 2 =
      ‖f‖ ^ 2 + ⟪∑ x, swapped ρ f x (x * x), ρ (inversion F) f⟫ := by
    have term (c : Fˣ) : ⟪ρ (addKey (c : F)) (ρ (inversion F) f), ρ (inversion F) f⟫ =
        ⟪swapped ρ f c (c * c), ρ (inversion F) f⟫ := by
      simpa only [ρ.mul_apply, hT _ (addKey_mem _), hT.inner_map (addKey_mem _), ρ.inner_map_right, inversion_inv,
        swapped] using congrArg (⟪ρ · f, f⟫) (inversion_relation c)
    rw [← (ρ.isProjection _).inner_self, real_inner_comm, ρ.avg_translations, real_inner_smul_left,
      mul_inv_cancel_left₀ cast_card_pos.ne', sum_inner, sum_eq_add_sum_units]
    simp [term, sum_inner]
  have short := Real.le_sqrt_of_sq_le (sq_norm_sum_swapped_le ρ hT hD)
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg f)] at short
  have := (real_inner_le_norm _ (ρ (inversion F) f)).trans (mul_le_mul_of_nonneg_right short (norm_nonneg _))
  rw [ρ.norm_map] at this
  linarith

/-- **Lemma 10.1(c).** In every representation, inversion between two keys shrinks what the scalings average to zero. -/
theorem sq_norm_keyed_le_of_avg_eq_zero {c : ℝ}
    (hc : 1 + √((Fintype.card F - 1) * (1 + √(Fintype.card F : ℝ))) ≤ c * Fintype.card F)
    (hD : ρ.avg (scalings F) f = 0) : ‖ρ.keyed [inversion F] f‖ ^ 2 ≤ c * ‖f‖ ^ 2 := by
  have bound := sq_norm_avg_inversion_le ρ (ρ.fixed_avg (translations F) f)
    (by rw [← ρ.avg_comm scalings_normalize, hD, map_zero])
  have := mul_le_mul hc ((ρ.isProjection (translations F)).sq_norm_le f) (sq_nonneg _) (hc.trans' (by positivity))
  rw [ρ.keyed_single]
  exact le_of_mul_le_mul_left (by linarith) (cast_card_pos (F := F))

end AESIndependence.Word
