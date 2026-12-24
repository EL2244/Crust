import TriangleKeys.Appendix.Blocks
import TriangleKeys.Appendix.Exponent

/-!
# Schönhage's asymptotic sum inequality (Lemma A.1)

An algorithm for `t` independent products can carry out the `t` multiplications of a bilinear algorithm on block matrices,
and so computes one larger product. The lemma is stated for rank. Border rank is turned into rank beforehand, when the power
of the tensor is taken.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Filter Finset Real Shared

/-! ## Independent copies of a matrix product -/

section
variable {I J K I' J' K' : Type} [Fintype I] [Fintype J] [Fintype K] [Finite I'] [Finite J'] [Finite K']
  {t t' l m n l' m' n' : ℕ}

/-- The direct sum of `t` copies of a tensor. -/
def copies (t : ℕ) (T : I → J → K → ZMod 2) (x : Fin t × I) (y : Fin t × J) (z : Fin t × K) : ZMod 2 :=
  if y.1 = x.1 ∧ z.1 = x.1 then T x.2 y.2 z.2 else 0

/-- If `S` has rank at most `t`, then `S ⊗ T` reduces to `t` independent copies of `T`. -/
theorem tensorRank_kronecker_le_copies {S : I' → J' → K' → ZMod 2} (le : tensorRank S ≤ t) (T : I → J → K → ZMod 2) :
    tensorRank (fun (x : I' × I) (y : J' × J) (z : K' × K) => S x.1 y.1 z.1 * T x.2 y.2 z.2) ≤ tensorRank (copies t T) := by
  classical
  obtain ⟨u, v, w, decomposition⟩ := tensorRank_le_iff.1 le
  refine le_of_eq_of_le (congrArg tensorRank ?_) (tensorRank_restrict_le (copies t T)
    (.of fun (x : I' × I) p => if p.2 = x.2 then u p.1 x.1 else 0)
    (.of fun (y : J' × J) p => if p.2 = y.2 then v p.1 y.1 else 0)
    (.of fun (z : K' × K) p => if p.2 = z.2 then w p.1 z.1 else 0))
  funext x y z
  simp [copies, Fintype.sum_prod_type, ite_and, decomposition, sum_mul]

/-- The rank of the direct sum of `t` copies of a matrix product. -/
def copiesRank (t l m n : ℕ) : ℕ := tensorRank (copies t (matMulTensor (ZMod 2) l m n))

/-- The block of an entry in a matrix of blocks. -/
private def outer (x : Fin (l * l') × Fin (m * m')) : Fin l × Fin m := (x.1.divNat, x.2.divNat)

/-- The place of an entry in its block. -/
private def inner (x : Fin (l * l') × Fin (m * m')) : Fin l' × Fin m' := (x.1.modNat, x.2.modNat)

private theorem eq_iff_digits (i j : Fin (l * l')) : i = j ↔ i.divNat = j.divNat ∧ i.modNat = j.modNat :=
  finProdFinEquiv.symm.injective.eq_iff.symm.trans Prod.ext_iff

private theorem matMulTensor_mul (x y z) : matMulTensor (ZMod 2) (l * l') (m * m') (n * n') x y z =
    matMulTensor _ l m n (outer x) (outer y) (outer z) * matMulTensor _ l' m' n' (inner x) (inner y) (inner z) := by
  simp only [matMulTensor, ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by simp only [eq_iff_digits, outer, inner]; tauto) rfl rfl

theorem matMulRank_mul_le_copiesRank (le : matMulRank (ZMod 2) l m n ≤ t) :
    matMulRank (ZMod 2) (l * l') (m * m') (n * n') ≤ copiesRank t l' m' n' :=
  le_trans (tensorRank_le_of_eq_comp (fun x => (outer x, inner x)) (fun y => (outer y, inner y))
    (fun z => (outer z, inner z)) (by exact matMulTensor_mul)) (tensorRank_kronecker_le_copies le _)

theorem copiesRank_mul_le :
    copiesRank (t * t') (l * l') (m * m') (n * n') ≤ copiesRank t l m n * copiesRank t' l' m' n' := by
  let split {l l' m m'} (x : Fin (t * t') × Fin (l * l') × Fin (m * m')) := ((x.1.divNat, outer x.2), x.1.modNat, inner x.2)
  refine (tensorRank_le_of_eq_comp split split split fun x y z => ?_).trans (tensorRank_kronecker_le _ _)
  simp only [copies, ite_zero_mul_ite_zero]
  exact if_congr (by simp only [eq_iff_digits, split]; tauto) (matMulTensor_mul ..) rfl

theorem copiesRank_pow_le (k : ℕ) : copiesRank (t ^ k) (l ^ k) (m ^ k) (n ^ k) ≤ copiesRank t l m n ^ k := by
  induction k with
  | zero => exact (tensorRank_le_card_mul_card _).trans_eq (by simp)
  | succ k ih => exact copiesRank_mul_le.trans (Nat.mul_le_mul_right _ ih)

end

/-! ## The inequality -/

section
variable {a b c x : ℝ} {t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

/-- If `G ^ ω < t`, then `Π(G ^ k)` has rank at most `t ^ k` for some `k`. -/
theorem exists_shapeRank_le_pow (pos : 0 < t) (lt : bilinearExponent a b c * x < logb 2 t) :
    ∃ k : ℕ, 0 < k ∧ shapeRank a b c (x * k) ≤ t ^ k := by
  rcases le_or_gt x 0 with nonpos | grows
  · have short {a : ℝ} (ha : 0 < a) : side (a * x) ≤ 1 :=
      (side_mono (mul_nonpos_of_nonneg_of_nonpos ha.le nonpos)).trans (side_le.2 (by simp))
    refine ⟨1, one_pos, ?_⟩
    rw [Nat.cast_one, mul_one, pow_one]
    exact (matMulRank_mono _ (short ha) (short hb) (short hc)).trans ((matMulRank_le _ 1 1 1).trans pos)
  obtain ⟨k, rank, large⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop grows).eventually
    (eventually_shapeRank_le ha.le hb.le hc.le ((lt_div_iff₀ grows).2 lt))).and (eventually_gt_atTop 0)).exists
  rw [← mul_assoc, div_mul_cancel₀ _ grows.ne', rpow_mul_natCast zero_le_two, two_rpow_logb (Nat.cast_pos.2 pos)] at rank
  exact ⟨k, large, by exact_mod_cast rank⟩

/-- **Lemma A.1.** The direct sum of `t` copies of `Π(G)` has rank at least `t G ^ ω`. -/
theorem sum_inequality (pos : 0 < t) (g : ℝ) :
    logb 2 t + bilinearExponent a b c * g ≤ logb 2 (copiesRank t (side (a * g)) (side (b * g)) (side (c * g))) := by
  set r := copiesRank t (side (a * g)) (side (b * g)) (side (c * g))
  have exponent : 0 < bilinearExponent a b c := (add_pos ha hb).trans_le (add_le_bilinearExponent ha.le hb.le hc.le)
  refine le_of_forall_lt_imp_le_of_dense fun θ lt => ?_
  obtain ⟨x, rfl⟩ : ∃ x, θ = bilinearExponent a b c * (x + g) := ⟨θ / bilinearExponent a b c - g, by field_simp; ring⟩
  obtain ⟨k, large, outer⟩ := exists_shapeRank_le_pow ha hb hc pos (x := x) (by linarith)
  have sides (a : ℝ) : side (a * ((x + g) * k)) ≤ side (a * (x * k)) * side (a * g) ^ k :=
    (side_mono (by linarith)).trans ((side_add_le _ (a * g * k)).trans (Nat.mul_le_mul_left _ (side_mul_le ..)))
  have rank : shapeRank a b c ((x + g) * k) ≤ r ^ k := (matMulRank_mono _ (sides a) (sides b) (sides c)).trans
    ((matMulRank_mul_le_copiesRank outer).trans (copiesRank_pow_le k))
  have logs := logb_two_le_logb_two (by positivity)
    ((rpow_le_shapeRank ha.le hb.le hc.le ((x + g) * k)).trans (Nat.cast_le.2 rank))
  rw [logb_two_two_rpow, Nat.cast_pow, logb_pow] at logs
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 large)

end

/-! ## The form in which it is used -/

namespace Tensor
variable {V : Type} [Finite V] {T : Tensor V} {η g : ℝ} {ℓ shape : Fin 3 → ℝ}

/-- Setting variables to zero does not increase the rank. -/
theorem Yields.exists_copiesRank_le (yields : T.Yields η ℓ) :
    ∃ t : ℕ, (2 : ℝ) ^ η ≤ t ∧ copiesRank t (side (ℓ 1)) (side (ℓ 2)) (side (ℓ 0)) ≤ T.rank := by
  obtain ⟨σ, _, block, many, products, direct⟩ := yields
  let copy := (Fintype.equivFin σ).symm
  choose I sides entry long monomials using fun s => products (copy s)
  choose name mem using fun s j => Function.Embedding.exists_of_card_le_finset (α := Fin (side (ℓ j))) (s := sides s j)
    ((Fintype.card_fin _).trans_le (side_le.2 (long s j)))
  let var (j : Fin 3) (x : Fin (Fintype.card σ) × Fin (side (ℓ (j + 1))) × Fin (side (ℓ (j + 2)))) : V :=
    entry x.1 j (name x.1 (j + 1) x.2.1) (name x.1 (j + 2) x.2.2)
  have monomial_iff (s : Fin 3 → Fin (Fintype.card σ)) (row column : ∀ j, Fin (side (ℓ j))) :
      T (fun j => var j (s j, row (j + 1), column (j + 2))) ↔ (∀ j, s j = s 0) ∧ ∀ j, row j = column j := by
    have one (s : Fin (Fintype.card σ)) := monomials s (fun j => name s j (row j)) (fun j => name s j (column j))
      (fun j => mem s j ⟨_, rfl⟩) fun j => mem s j ⟨_, rfl⟩
    by_cases same : ∀ j, s j = s 0
    · rw [and_iff_right same, funext fun j => congrArg (fun s => var j (s, row (j + 1), column (j + 2))) (same j)]
      exact (one (s 0)).2.trans (funext_iff.trans (forall_congr' fun j => (name _ j).injective.eq_iff))
    · exact iff_of_false (fun monomial => same fun j =>
        copy.injective (direct _ monomial (fun j => copy (s j)) (fun j => (one (s j)).1 j) j)) fun both => same both.1
  refine ⟨_, many, tensorRank_le_of_eq_comp (var 0) (var 1) (var 2) fun x y z => ?_⟩
  have here : T ![var 0 x, var 1 y, var 2 z] ↔
      (x.1 = x.1 ∧ y.1 = x.1 ∧ z.1 = x.1) ∧ z.2.1 = y.2.2 ∧ x.2.1 = z.2.2 ∧ y.2.1 = x.2.2 := by
    refine .trans (iff_of_eq (congrArg T ?_)) ((monomial_iff ![x.1, y.1, z.1] (fun | 0 => z.2.1 | 1 => x.2.1 | 2 => y.2.1)
      fun | 0 => y.2.2 | 1 => z.2.2 | 2 => x.2.2).trans (and_congr (forall_directions 0) (forall_directions 0)))
    exact funext ((forall_directions 0).2 ⟨rfl, rfl, rfl⟩)
  classical
  simp only [copies, matMulTensor, coefficient, ← ite_and]
  exact if_congr (by rw [here]; grind) rfl rfl

/-- **Lemma A.1,** for a tensor that contains the direct sum. -/
theorem Yields.le_logb_rank (yields : T.Yields η fun j => shape j * g) (pos : ∀ j, 0 < shape j) :
    η + bilinearExponent (shape 0) (shape 1) (shape 2) * g ≤ logb 2 T.rank := by
  obtain ⟨t, many, rank⟩ := yields.exists_copiesRank_le
  have positive : (0 : ℝ) < t := (rpow_pos_of_pos two_pos η).trans_le many
  have inequality := sum_inequality (pos 1) (pos 2) (pos 0) (Nat.cast_pos.1 positive) g
  rw [bilinearExponent_rotate] at inequality
  linarith [(le_logb_iff_rpow_le one_lt_two positive).2 many, logb_natCast_le_logb_natCast one_le_two rank]

end TriangleKeys.Appendix.Tensor
