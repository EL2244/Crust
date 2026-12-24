import WorstCaseEquivalence.Scheme.Correctness
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear
import Shared.LinearAlgebra.Numerical
import Shared.LinearAlgebra.GrowthTactic

/-!
# Two uses of the leftover hash lemma

These are the two statistical facts behind Lemma 6.3. A real public key is nearly uniform, and under a lossy key the pad is nearly
uniform, even given the rest of the ciphertext.
-/

noncomputable section
namespace WorstCaseEquivalence.Scheme
open Complexity Cryptography Filter Finset Matrix

variable {n : ℕ}

theorem one_div_two_pow_eq_rpow (j : ℕ) : (1 / 2 ^ j : ℝ) = 2 ^ (-j : ℝ) := by
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div]

/-! ## A real key -/

/-- A uniform vector of zeros and ones, modulo `Q`. -/
private def bitVector (n : ℕ) : Law (Fin (m n) → ZMod (Q n)) := law fun (y : Str (m n)) j => ((y j).val : ZMod (Q n))

private theorem collision_bitVector : (bitVector n).collision ≤ 1 / 2 ^ m n := by
  have injective : Function.Injective fun (y : Str (m n)) j => ((y j).val : ZMod (Q n)) := fun y y' h => funext fun j => by
    have lt (b : F2) : b.val < Q n := b.val_lt.trans_le (Fact.out : (Q n).Prime).two_le
    exact ZMod.val_injective 2 (CharP.natCast_injOn_Iio _ (Q n) (lt _) (lt _) (congrFun h j))
  refine Law.ex_le_const (unif (Str (m n))) fun y => ((Law.mass_map_of_injective _ injective y).trans ?_).le
  simp [mass_unif]

/-- Given `A`, the rows of `P` are independent, and each is a shifted hash of a row of `Y₂`. -/
private theorem close_secondMatrix (A : KeyMatrix n) (Y₁ : Matrix (Fin n) (Fin (k n)) F2) :
    Close (n * statDist ((bitVector n).map (A *ᵥ ·)) (unif _))
      (law fun Y₂ : SecretKey n => ofBits n Y₁ + ofBits n Y₂ * Aᵀ) (unif _) := by
  have rows := ((close_statDist ((bitVector n).map (A *ᵥ ·)) (unif _)).iid (Fin n)).map fun R => ofBits n Y₁ + Matrix.of R
  rw [Fintype.card_fin] at rows
  convert rows using 1
  · rw [bitVector, law_map, Law.iid, ← law_pi_eq_pi, law_map]
    exact law_congr fun Y₂ => congrArg _ (Matrix.ext fun i j => dotProduct_comm (ofBits n Y₂ i) (A j))
  · rw [← unif_fun]
    exact (law_add_left (ofBits n Y₁)).symm

theorem close_publicKey (n : ℕ) :
    Close (n * (√(Q n ^ k n * (1 / 2 ^ m n)) / 2)) ((scheme n).gen.map Prod.fst) (unif (PublicKey n)) := by
  rw [unif_prod]
  have mixed := Close.bind_ex (unif (KeyMatrix n)) fun A =>
    Close.bind (unif _) fun Y₁ => (close_secondMatrix A Y₁).map (Prod.mk A)
  simp only [Law.bind_const] at mixed
  refine Close.mono mixed ?_
  rw [Law.ex_const_mul]
  gcongr
  refine (Law.IsUniversalHash.ex_statDist_le (κ := unif (KeyMatrix n)) isUniversalHash_mulVec (bitVector n)).trans ?_
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  gcongr
  exact collision_bitVector

/-- **A real public key is within `2 ^ (-n²)` of uniform.** -/
theorem publicKey_nearly_uniform : ∀ᶠ n in atTop, Close (1 / 2 ^ n ^ 2) ((scheme n).gen.map Prod.fst) (unif (PublicKey n)) := by
  have small : ∀ᶠ n : ℕ in atTop, n * (√((64 * n ^ 13 + 4 : ℝ) ^ k n * (1 / 2 ^ m n)) / 2) ≤ 1 / 2 ^ n ^ 2 := by
    simp only [one_div_two_pow_eq_rpow]
    growth
  refine small.mono fun n h => (close_publicKey n).mono (le_trans ?_ h)
  gcongr
  exact_mod_cast Q_le n

/-! ## A lossy key -/

private theorem syndrome_add_sum {A : KeyMatrix n} {x : Fin (n ^ 2) → _} (hx : ∀ r, IsSmallRelation A (x r))
    (e : Fin (k n) ⊕ Fin (m n) → ℤ) (c : Fin (n ^ 2) → ℤ) : syndrome A (e + ∑ r, c r • x r) = syndrome A e := by
  funext j
  simp only [syndrome, firstPart, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    transpose_apply, Int.cast_add, Int.cast_sum, Int.cast_mul, (hx _).relation, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm, add_sub_add_right_eq_sub]

/-- **Equation (6.1): `c` takes few values.** Adding any subset of the relations to `e` keeps `c`, and leaves the range of `e` by
at most `2 n⁵`. -/
theorem _root_.WorstCaseEquivalence.IsLossy.card_le {A : KeyMatrix n} (lossy : IsLossy A) {S : Finset (Errors n)}
    (distinct : ∀ e ∈ S, ∀ e' ∈ S, syndrome A (centered e) = syndrome A (centered e') → e = e') :
    #S * 2 ^ n ^ 2 ≤ (2 * w n + 1 + 4 * n ^ 5) ^ n ^ 5 := by
  obtain ⟨x, relation, independent⟩ := lossy
  let shift (c : Fin (n ^ 2) → Fin 2) := ∑ r, ((c r).val : ℤ) • x r
  have small (c i) : |shift c i| ≤ (2 * n ^ 5 : ℕ) := by
    simp only [shift, Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * n ^ 3 : ℤ) fun r _ => ?_).trans_eq (by simp; ring))
    obtain h | h : (c r).val = 0 ∨ (c r).val = 1 := by omega
    all_goals simp [h, (relation r).small]
  have count := card_le_card_of_injOn (s := S ×ˢ (univ : Finset (Fin (n ^ 2) → Fin 2)))
    (t := Fintype.piFinset fun _ => Icc (-(w n + 2 * n ^ 5 : ℕ) : ℤ) (w n + 2 * n ^ 5 : ℕ))
    (fun p => centered p.1 + shift p.2) (fun p _ => ?_) ?_
  · rw [card_product, Fintype.card_piFinset, prod_const, Int.card_Icc] at count
    convert count using 2
    · simp
    · omega
    · simp [k_add_m]
  · refine Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 ?_)
    exact (abs_add_le _ _).trans (add_le_add (abs_centered_le _ _) (small _ _))
  · rintro ⟨e, c⟩ he ⟨e', c'⟩ he' (h : centered e + shift c = centered e' + shift c')
    obtain rfl : e = e' := distinct e (mem_product.1 he).1 e' (mem_product.1 he').1
      (by simpa only [shift, syndrome_add_sum relation] using congrArg (syndrome A) h)
    exact congrArg _ (funext fun r => Fin.ext (Int.ofNat_inj.1 (independent.eq_coords_of_eq (add_left_cancel h) r)))

/-- So `e₁` can hardly be guessed from `c`. -/
theorem _root_.WorstCaseEquivalence.IsLossy.pr_guess_le {A : KeyMatrix n} (lossy : IsLossy A)
    (guess : (Fin (m n) → ZMod (Q n)) → Fin (k n) → ZMod (Q n)) :
    ((unif (Errors n)).pr fun e => guess (syndrome A (centered e)) = firstPart (centered e)) ≤
      Real.exp (n ^ 2 / 4) / 2 ^ n ^ 2 := by
  have narrow : 2 * w n + 1 ≤ Q n := by
    rcases n.eq_zero_or_pos with rfl | pos
    · exact (Fact.out : (Q 0).Prime).pos
    · nlinarith [lt_Q n, Nat.pow_pos (n := 5) pos]
  have count := lossy.card_le (S := {e | guess (syndrome A (centered e)) = firstPart (centered e)}) fun e he e' he' h => by
    have first : firstPart (centered e) = firstPart (centered e') := by rw [← (mem_filter.1 he).2, h, (mem_filter.1 he').2]
    rw [syndrome, syndrome, first, sub_left_inj] at h
    have same (i) : (centered e i : ZMod (Q n)) = centered e' i := i.rec (congrFun first) (congrFun h)
    exact funext fun i => Fin.ext <| CharP.natCast_injOn_Iio (ZMod (Q n)) (Q n) ((e i).isLt.trans_le narrow)
      ((e' i).isLt.trans_le narrow) (by simpa [centered] using same i)
  have wider : (2 * w n + 1 + 4 * n ^ 5 : ℝ) ^ n ^ 5 ≤ Real.exp (n ^ 2 / 4) * (2 * w n + 1) ^ n ^ 5 := calc
    _ = (4 * n ^ 5 / (2 * w n + 1) + 1 : ℝ) ^ n ^ 5 * (2 * w n + 1) ^ n ^ 5 := by rw [← mul_pow]; congr 1; field_simp; ring
    _ ≤ Real.exp (4 * n ^ 5 / (2 * w n + 1)) ^ n ^ 5 * (2 * w n + 1) ^ n ^ 5 := by gcongr; exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      gcongr
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), w]
      push_cast
      linarith [sq_nonneg (n : ℝ)]
  rw [pr_unif, show Fintype.card (Errors n) = (2 * w n + 1) ^ n ^ 5 by simp [k_add_m],
    div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  exact le_trans (by exact_mod_cast count) wider

/-- A blank whose pad is replaced by a uniform vector. -/
def idealBlank (A : KeyMatrix n) : Law (Ciphertext n) := (law fun e : Errors n => syndrome A (centered e)).prod (unif _)

/-- **Under a lossy key with a uniform `P`, the pad is within `2 ^ (-n²/4)` of uniform,** given `P` and `c`. -/
theorem pad_nearly_uniform : ∀ᶠ n : ℕ in atTop, ∀ A : KeyMatrix n, IsLossy A → Close (2 ^ (-(n ^ 2 / 4) : ℝ))
    ((unif _).bind fun P => (blank (A, P)).map (Prod.mk P)) ((unif _).prod (idealBlank A)) := by
  have small : ∀ᶠ n : ℕ in atTop, √((64 * n ^ 13 + 4 : ℝ) ^ n * 2 ^ (-(3 / 5 * n ^ 2) : ℝ)) / 2 ≤ 2 ^ (-(n ^ 2 / 4) : ℝ) := by
    growth
  refine small.mono fun n h A lossy => ?_
  refine Close.mono (leftover_hash_given (κ := unif (Matrix (Fin n) _ _)) isUniversalHash_mulVec (unif (Errors n)) _ _
    lossy.pr_guess_le) (le_trans ?_ h)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  gcongr
  · exact_mod_cast Q_le n
  · rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast 2, ← Real.rpow_add two_pos, Real.rpow_def_of_pos two_pos]
    gcongr
    push_cast
    nlinarith [sq_nonneg (n : ℝ), Real.log_two_gt_d9]

end WorstCaseEquivalence.Scheme
