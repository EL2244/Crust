import PermutedCodes.AllCodes
import PermutedCodes.Binary.TupleTest

/-!
# Binary images of AG codes (Theorem 8.1(b) and Corollary 8.3)

Trying all `b`-tuples of columns multiplies the number of candidates by a power of `N`, and a larger multiple of `log N`
rows pays for it. The test works for every fixed key, so it also recognizes a scrambled generator matrix with noise added.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset TupleTest
open scoped Classical

variable (K : Type) [Field K] [Fintype K]

/-- The algorithm `A'`: the test on `b`-tuples, with the polynomials of part (a) and errors in one bit out of `r`. -/
def imageTest (b k u r : ℕ) : Test (ZMod 2) := fun Y =>
  let T := height k Y.2.1
  let τ := T + T / u
  Accepts (forms K T τ) b T (τ / Fintype.card K + 1) (b * T / r) (columns T Y.2.2)

theorem polyTime_imageTest {b : ℕ} (card : Fintype.card K = 2 ^ b) (k u r : ℕ) : PolyTime (imageTest K b k u r) := by
  let _ : Coded K := .comap (Fintype.equivFin K) (Equiv.injective _)
  have short : PBound enc fun Y : Input (ZMod 2) => 2 ^ height k Y.2.1 := pbound_two_pow_height (by polytime) k
  have monomials := pbound_monomials (τ := fun Y : Input (ZMod 2) => height k Y.2.1 + height k Y.2.1 / u) short 2 fun Y => by
    linarith [Nat.div_le_self (height k Y.2.1) u]
  refine PTime.polyTime <| PTime.decide <| pdec_accepts (K := fun _ => K) (.const K) (.const K) (fun _ => card) (.const b)
    ?_ ?_ ?_ (.const _) (.pow ?_ b) (short.two_pow_of_le_mul b fun _ => le_rfl) ?_
  all_goals polytime [pdec_commonZeros_forms]

variable {K} {N T b u r : ℕ}

/-- **The structured case.** -/
theorem image_accepted [Algebra (ZMod 2) K] {C : LinearCode K (Fin N)} {κ η : ℝ} (hC : IsAGCode κ C) (six : 6 ≤ u)
    (slack : κ * u ≤ u - 6) (hN : u ≤ N) (hT : 0 < T) (hr : 0 < r) (hη : η ∈ Set.Icc 0 (1 / r : ℝ))
    {B : Fin N → Module.Basis (Fin b) (ZMod 2) K} {bits : Fin T → Fin (N * b) → ZMod 2}
    (hbits : ∀ t, bits t ∈ binaryImage B C) (σ : Equiv.Perm (Fin (N * b))) (π : Fin (N * b) → Equiv.Perm (ZMod 2)) :
    1 - u * r ^ 2 / b / T ≤ (Law.pi fun i => Law.pi fun t => resample η (π i (bits t (σ i)))).pr
      (Accepts (forms K T (T + T / u)) b T ((T + T / u) / Fintype.card K + 1) (b * T / r)) := by
  choose w hw written using hbits
  have r1 : (1 : ℝ) ≤ r := mod_cast hr
  have u1 : (1 : ℝ) < u := mod_cast (by omega : 1 < u)
  have radius : (η / 2 + 1 / r / 2) * (b * T) < (b * T / r : ℕ) + 1 :=
    calc _ ≤ (1 / r : ℝ) * (b * T) := mul_le_mul_of_nonneg_right (by linarith [hη.2]) (by positivity)
      _ = (b * T : ℕ) / r := by push_cast; ring
      _ < _ := lt_natCast_div_add_one (b * T) r
  refine le_of_eq_of_le ?_ <| le_pr_structured (ζ := fun i => B i)
    (fun i => fromBits_basis (B i) ▸ (B i).equivFun.symm.bijective) (fun t => written t ▸ spells_toBits B (w t))
    (hC.forces six slack hN hT hw) (by omega) (by positivity) ((div_lt_one (by positivity)).2 u1) hη.1
    (hη.2.trans ((div_le_one (by positivity)).2 r1)) (by positivity) radius σ π
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow, inv_inv]
  ring

/-- **The uniform case.** The tuples and their error patterns cost `2 b` factors of `ξ ^ T`, and are counted twice. -/
theorem uniform_rejected {ξ : ℝ} (card : Fintype.card K = 2 ^ b) (hu : 0 < u) (hT : u ≤ T) (hξ : 1 ≤ ξ) (columns : N ≤ ξ ^ T)
    (patterns : #(errors (ZMod 2) (Fin b × Fin T) (b * T / r)) ≤ ξ ^ (b * T)) :
    (unif (Fin N → Fin T → ZMod 2)).pr (Accepts (forms K T (T + T / u)) b T ((T + T / u) / Fintype.card K + 1) (b * T / r)) ≤
      4 * ((2 * 2 ^ b) ^ b) ^ 2 * (T * Real.log (Fintype.card K) + 1) * (ξ ^ (4 * b) * share u) ^ T := by
  have one : 1 ≤ (ξ ^ T) ^ b * ((2 * 2 ^ b) ^ b * ξ ^ (b * T)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hξ))
      (one_le_mul_of_one_le_of_one_le (mod_cast Nat.one_le_pow _ _ (by positivity)) (one_le_pow₀ hξ))
  exact (pr_uniform_le (fewZeros_share hu hT) one (candidates_le card columns patterns)).trans_eq (by ring)

/-- **Theorem 8.1(b).** -/
theorem all_binary_images : AllBinaryImages := fun K _ _ _ b card κ hκ => by
  have hb : 0 < b := Nat.pos_of_ne_zero fun zero => Fintype.one_lt_card.ne' (zero ▸ card)
  obtain ⟨u, six, slack⟩ := exists_slack hκ.2
  have hu : 0 < u := by omega
  obtain ⟨ξ, r, k, hξ, hr, hk, small, columns, patterns⟩ := exists_noise_rate (ZMod 2) hu (n := 4 * b) (by omega)
  obtain ⟨c, hc⟩ := exists_error_constant K (u * r ^ 2 / b) (b := 4 * ((2 * 2 ^ b) ^ b) ^ 2) (by positivity)
    (mul_pos (pow_pos (by linarith) _) (share_pos hu)) small u
  refine ⟨1 / r, by positivity, k, c, imageTest K b k u r, polyTime_imageTest K card k u r,
    fun N two C B hC η hη Q hQ => (and_iff_right_of_imp le_adv_permutedCode).2 fun σ π bits hbits => ?_⟩
  refine hc two ((Nat.le_mul_of_pos_right N hb).trans (le_two_pow_height hk _)) (neg_one_le_adv ..) fun hN hT => ?_
  rw [adv_disguise (accepts := Accepts (forms K _ _) b _ _ _) (fun Y => by simp only [imageTest, decide_eq_true_iff]; rfl)
    (height_le hQ)]
  exact sub_le_sub (image_accepted hC six slack hN (by omega) hr hη (fun _ => hbits _) σ π)
    (uniform_rejected card hu hT hξ (columns _) (by simpa using patterns (Fin b × Fin (height k (N * b)))))

/-- Adding Bernoulli noise to shuffled words is a disguise with no relabeling. -/
theorem noisyKey_eq {N Q : ℕ} {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1) (σ : Equiv.Perm (Fin N))
    (M : Matrix (Fin N) (Fin Q) (ZMod 2)) : noisyKey (η / 2) σ M = disguise η σ (fun _ => 1) fun t i => M i t := by
  simp only [disguise, resample_bit η0 η1, Law.pi_map]
  rfl

/-- **Corollary 8.3.** -/
theorem noisy_McEliece_keys : NoisyMcElieceKeys := fun K _ _ _ b card κ hκ => by
  obtain ⟨η₀, pos, k, c, A, fast, recognizes⟩ := all_binary_images K b card κ hκ
  refine ⟨min η₀ 1, lt_min pos one_pos, k, c, A, fast, fun N two C B hC d Q M spans hQ σ S η hη => ?_⟩
  rw [noisyKey_eq hη.1 (le_min_iff.1 hη.2).2]
  refine (recognizes N two C B hC η ⟨hη.1, (le_min_iff.1 hη.2).1⟩ Q (mod_cast hQ)).2 _ _ _ fun t => spans ▸ ?_
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun l => S l t, funext fun i => by simp [Matrix.mul_apply, mul_comm]⟩

end PermutedCodes
