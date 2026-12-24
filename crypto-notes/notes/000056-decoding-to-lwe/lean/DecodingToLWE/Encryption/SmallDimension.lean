import DecodingToLWE.Encryption.Parameters
import DecodingToLWE.Gaussians.Convolution
import DecodingToLWE.Tools.UniformMatrix.LinearEquations
import DecodingToLWE.Translation.RegularSecrets
import Shared.Probability.LeftoverHash

/-! # From LWE in dimension w / 2 to a regular secret (Theorem 12.4, second proof)

Corollary 7.9 turns any hard instance into one with a uniform matrix and a regular secret, provided that sparse subset sum is
hard with as many rows as there are unknowns and error-free samples. Here these are at most 3 w / 4. With so few rows the sum is
statistically close to uniform, and no assumption on decoding is needed. Lists of length `q` are enough. -/

noncomputable section
namespace DecodingToLWE.Scheme
open Classical Matrix
open Fintype (card)

/-- The sum of one element from each list is a universal hash of the choice, so the leftover hash lemma applies. -/
theorem subsetSum_close (G I J : Type) [AddCommGroup G] [Fintype G] [Fintype I] [Fintype J] [Nonempty J] :
    Close (√(card G * ((card J ^ card I : ℕ) : ℝ)⁻¹) / 2) (subsetSumIn G I J).real (subsetSumIn G I J).random := by
  have universal : (law fun (h : I × J → G) (b : I → J) => ∑ i, h (i, b i)).IsUniversalHash :=
    isUniversalHash_of_law_sub fun b b' ne => by
      obtain ⟨k, differ⟩ := Function.ne_iff.1 ne
      refine law_of_surjective (AddMonoidHom.mk' (fun h : I × J → G => ∑ i, h (i, b i) - ∑ i, h (i, b' i))
        fun _ _ => by simp only [Pi.add_apply, Finset.sum_add_distrib]; abel)
        fun y => ⟨fun p => if p = (k, b k) then y else 0, ?_⟩
      show ∑ i, (if (i, b i) = (k, b k) then y else 0) - ∑ i, (if (i, b' i) = (k, b k) then y else 0) = y
      rw [Finset.sum_eq_single k (fun i _ e => ite_eq_right fun x => e (Prod.mk.inj x).1) (by simp), ite_eq_left rfl,
        Finset.sum_eq_zero, sub_zero]
      exact fun i _ => ite_eq_right fun x => differ (by obtain ⟨rfl, x⟩ := Prod.mk.inj x; exact x.symm)
  have close := leftover_hash (κ := unif _) universal ((unif (I → J)).collision_le fun b => (unif_mass b).le)
  rw [unif_prod_unif, Nat.card_eq_fintype_card, Fintype.card_fun] at close
  simp only [← sum_pick_smul] at close
  exact close

variable {q n w l K L : ℕ} [NeZero q]

/-- So sparse subset sum with `w` lists and at most 3 w / 4 rows is hard for all attackers. -/
theorem few_rows_hard [Subroutines] (two : 2 ≤ q) (few : 4 * l ≤ w) (pos : 0 < L) (many : L ^ 8 ≤ 2 ^ w) :
    ProgramHard (subsetSumIn (Fin (w / 2) ⊕ Fin l → ZMod q) (Fin w) (Fin q)).adv L := fun D _ => by
  refine (Decision.adv_le_statDist _ D).trans
    ((subsetSum_close _ _ _).statDist_le.trans ((half_le_self (Real.sqrt_nonneg _)).trans ?_))
  have slack : q ^ (w / 2 + l) * L ^ 2 ≤ q ^ w := (Nat.pow_le_pow_iff_left four_ne_zero).1 <| by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    exact (Nat.mul_le_mul_left _ (many.trans (Nat.pow_le_pow_left two w))).trans
      ((pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [Real.sqrt_le_left (by positivity), inv_pow]
  simpa [ZMod.card] using mul_inv_le_inv (Nat.pow_pos pos) slack

/-- If LWE with ⌊w / 2⌋ unknowns and errors from `χ` is hard, then so is LWE with a regular secret of weight `w`, errors that are
sums of `w` samples of `χ`, and `l` ≤ w / 4 error-free samples. -/
theorem regular_of_small_dimension [Subroutines] {χ : Law (ZMod q)} (two : 2 ≤ q) (pos : 0 < w) (few : 4 * l ≤ w) (hq : q ≤ K)
    (hn : n ≤ K) (hw : w ≤ K) (many : (K ^ 100) ^ 8 ≤ 2 ^ w)
    (hard : ProgramHard (uniformEquations (ZMod q) (Fin n) (Fin (w / 2)) (χ.iid (Fin n))).adv (K ^ 100)) :
    ProgramHard (noisyKnapsack ((oneFromEach (Fin w) (Fin q)).prod
      (((total fun _ : Fin w => χ).iid (Fin n)).map fun e => Sum.elim e (0 : Fin l → ZMod q)))).adv K := by
  have k : 2 ≤ K := two.trans hq
  have hl : l ≤ K := by omega
  have : Nonempty (Fin w) := ⟨⟨0, pos⟩⟩
  have size {m : ℕ} (le : m ≤ K) : card (Fin m) ≤ K := (Fintype.card_fin m).trans_le le
  have regular := ProgramHard.uniform_matrix (a := 70) hard (few_rows_hard two few (by positivity) many) k hq (size hn)
    (size (by omega)) (size hl) (size hw) (size hq)
  rw [total_iid] at regular
  exact regular.mono (by omega) (by poly)

/-- **The same for Gaussian errors,** and for circuits. A sum of `w` Gaussians of width `s` is close to one of width s √w. -/
theorem regularLWE_of_small_dimension {𝒜 : Attackers} {ε s : ℝ} (h : Sizes ε n q w l s) (rows : n + l ≤ K) (hK : K ^ 2000 ≤ L)
    (many : (L ^ 100) ^ 8 ≤ 2 ^ w)
    (hard : 𝒜.DecisionHard (gaussianLWE q (w / 2) n s) ((L ^ 100) ^ 100) (1 / ((L ^ 100) ^ 100 : ℕ))) :
    𝒜.DecisionHard (regularLWE q n n (s * √w) w l) K (n * (w * (2 * Real.exp (-(s / 2) ^ 2))) + 1 / K) := by
  letI := 𝒜.subroutines
  obtain ⟨two, hq, hn, hw⟩ : 2 ≤ K ∧ q ≤ K ∧ n ≤ K ∧ w ≤ K := by have := h.le_dimension; clear hK many; omega
  have le : K ≤ L := (Nat.le_self_pow (by decide) K).trans hK
  have : Nonempty (Fin w) := ⟨⟨0, h.weight_pos⟩⟩
  -- The hypothesis, against programs.
  have lwe : ProgramHard (uniformEquations (ZMod q) (Fin n) (Fin (w / 2)) ((discreteGaussianMod q s).iid _)).adv (L ^ 100) := by
    clear hK many
    obtain ⟨_, _, _, _⟩ : 2 ≤ L ∧ q ≤ L ∧ n ≤ L ∧ w ≤ L := by omega
    exact Attackers.programHard_of_indist ((UnarySize.zmod q).samples ..) (by poly) (by poly) hard
  have lists :=
    regular_of_small_dimension h.two_le_modulus h.weight_pos h.message (hq.trans le) (hn.trans le) (hw.trans le) many lwe
  -- The `w` lists of length `q` fit into the blocks of a secret of length `n`.
  have fits : w * card (Fin q) ≤ n :=
    (Nat.mul_le_mul ((Nat.le_mul_of_pos_left w two_pos).trans h.weight_le_modulus) (Fintype.card_fin q).le).trans h.modulus_sq_le
  have sums := Attackers.decisionHard_regular (.zmod q) h.weight_pos fits two hq (by simpa using rows) hn
    (lists.mono (Nat.pow_pos (two_pos.trans_le two)) hK)
  have close := (close_sum_gaussians (q := q) (Fin w) h.two_le_width).iid (Fin n)
  rw [Fintype.card_fin, Fintype.card_fin] at close
  exact sums.close_errors (close.map _)

end DecodingToLWE.Scheme
