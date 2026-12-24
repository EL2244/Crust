import EquivalenceEncryption.Statements
import EquivalenceEncryption.Rigidity.Estimates
import EquivalenceEncryption.Rigidity.InvariantCodes.Count
import EquivalenceEncryption.Rigidity.Pigeonhole
import EquivalenceEncryption.Rigidity.SmallMatrices.Classes
import EquivalenceEncryption.Rigidity.Symmetrizing

/-! # Almost every self-dual code is rigid (Theorem 9.2 and Section 10)

A code that is not rigid is preserved by a *suspect*: a small matrix `N` with `Nᵀ = ±N` that is not scalar. The proof is a union
bound over the suspects, sorted by conjugacy class. A class is named by its Weyr characteristic `μ`. It has the dimension `Δ`, and
`r` is the least rank of `N - λ`. With `s = 4 B + 1` values for each entry:

* large eigenspaces make `N` rare, so a class has about `s ^ (Δ / 2)` suspects at most (`card_class_le`);
* they help `N` to preserve a code, but only with probability about `p ^ (-Δ / 8)` (`pr_preserves_le`);
* there are few classes for each `r` (`card_classes_le`), and their `Δ` is about `r n` or more (`le_Δ`).

The first two bounds multiply to `(s⁴ / p) ^ (Δ / 8)`, so the sum is small if `p` is well above `B⁴`. -/

noncomputable section
namespace EquivalenceEncryption
open Finset Rigidity
open scoped Classical
variable {p : OddPrime} {n B : ℕ} {ε : 𝔽 p}

section
variable (four : 4 ∣ n) (long : 24 ≤ n) (large : (16 * B + 4) ^ 4 ≤ p.val)
include four long large

/-- What the suspects of one conjugacy class contribute to the union bound. -/
theorem Rigidity.sum_over_class_le (hε : ε ≠ 0) (μ : Index (𝔽 p) →₀ ℕ) (T : Finset (Table p n))
    (hT : ∀ N ∈ T, Suspect B ε N ∧ weyrOf N = μ) :
    ∑ N ∈ T, (uniformSelfDual p n).pr (fun C => C ⬝ N ≤ C) ≤
      n ^ (2 * minRank μ) * ((4 * B + 1 : ℕ) : ℝ) ^ (Δ μ / 2 + minRank μ : ℝ) *
        (√3 ^ n * (2 * n * p.val) ^ minRank μ * (p.val : ℝ) ^ (-Δ μ / 8 : ℝ)) := by
  have eight : 8 ≤ p.val := le_trans (by norm_num) ((Nat.pow_le_pow_left (Nat.le_add_left 4 _) 4).trans large)
  have rare := card_class_le (card_smallResidues_le p B) (Nat.succ_pos _) μ T fun N hN => (hT N hN).imp_left Suspect.mirrored
  refine le_trans ?_ (mul_le_mul_of_nonneg_right rare (by positivity))
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun N hN => (hT N hN).2 ▸ pr_preserves_le four (by omega) eight hε (hT N hN).1.symmetric

/-- What the suspects with one value of `r` contribute. -/
theorem Rigidity.sum_over_classes_le (hε : ε ≠ 0) (r : ℕ) (T : Finset (Table p n))
    (hT : ∀ N ∈ T, Suspect B ε N ∧ minRank (weyrOf N) = r) :
    ∑ N ∈ T, (uniformSelfDual p n).pr (fun C => C ⬝ N ≤ C) ≤ 2 * √3 ^ n * γ n (4 * B + 1) ^ max 2 r := by
  have dimension := Module.finrank_fin_fun (𝔽 p) (n := n)
  have pos : (0 : ℝ) < (2 * p.val) ^ (r + 1) := by have := p.prime.pos; positivity
  have few : (#(T.image weyrOf) : ℝ) ≤ (2 * p.val) ^ (r + 1) := by
    have count := card_classes_le (V := Fin n → 𝔽 p) (by omega) r (T.image weyrOf)
      (forall_mem_image.2 fun N hN => ⟨⟨_, rfl⟩, (hT N hN).2⟩)
    rw [ZMod.card] at count
    exact_mod_cast count
  have each : ∀ μ ∈ T.image weyrOf, ∑ N ∈ T with weyrOf N = μ, (uniformSelfDual p n).pr (fun C => C ⬝ N ≤ C) ≤
      2 * √3 ^ n * γ n (4 * B + 1) ^ max 2 r / (2 * p.val) ^ (r + 1) := forall_mem_image.2 fun N hN => by
    obtain ⟨suspect, rfl⟩ := hT N hN
    have wide := le_Δ N.vecMulLinear (suspect.minRank_ne_zero (by omega))
    rw [dimension] at wide
    refine (sum_over_class_le four long large hε (weyrOf N) _ fun N' h => (mem_filter.1 h).imp_left fun h => (hT N' h).1).trans ?_
    exact (le_div_iff₀' pos).2 (product_le long (Nat.succ_pos _) (le_of_eq_of_le (by ring) large) wide)
  rw [← sum_fiberwise_of_maps_to fun N => mem_image_of_mem weyrOf (s := T)]
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [nsmul_eq_mul, mul_div_left_comm]
  exact mul_le_of_le_one_right (by unfold γ; positivity) ((div_le_one pos).2 few)

/-- **The union bound,** over the symmetric suspects or over the skew-symmetric ones. -/
theorem Rigidity.pr_exists_suspect_le (hε : ε ≠ 0) :
    ((uniformSelfDual p n).pr fun C => ∃ N, Suspect B ε N ∧ C ⬝ N ≤ C) ≤ n * √3 ^ n * γ n (4 * B + 1) ^ 2 := by
  obtain vacuous | nontrivial := le_total 1 (n * √3 ^ n * γ n (4 * B + 1) ^ 2)
  · exact (Law.pr_le_one ..).trans vacuous
  let suspects : Finset (Table p n) := {N | Suspect B ε N}
  have below (N : Table p n) : minRank (weyrOf N) ∈ range n := by simpa using minRank_lt N.vecMulLinear (by simp; omega)
  calc _ = (uniformSelfDual p n).pr fun C => ∃ N ∈ suspects, C ⬝ N ≤ C := by simp [suspects]
    _ ≤ ∑ N ∈ suspects, (uniformSelfDual p n).pr fun C => C ⬝ N ≤ C := Law.pr_exists_mem_le ..
    _ = ∑ r ∈ range n, ∑ N ∈ suspects with minRank (weyrOf N) = r, (uniformSelfDual p n).pr fun C => C ⬝ N ≤ C :=
      (sum_fiberwise_of_maps_to (fun N _ => below N) _).symm
    _ ≤ ∑ r ∈ range n, 2 * √3 ^ n * γ n (4 * B + 1) ^ max 2 r :=
      sum_le_sum fun r _ => sum_over_classes_le four long large hε r _ fun N hN => by simpa [suspects] using hN
    _ ≤ n * √3 ^ n * γ n (4 * B + 1) ^ 2 := sum_over_minRank_le long nontrivial

/-- The first bound of Theorem 9.2. -/
theorem pr_not_rigid_le : (uniformSelfDual p n).pr (¬Rigid B ·) ≤ 8 * n ^ 7 * (16 * B + 4) ^ 22 * (√3 / 4) ^ n := by
  have room : 2 * B < p.val := lt_of_lt_of_le (by omega) ((Nat.le_self_pow four_ne_zero (16 * B + 4)).trans large)
  calc _ ≤ (uniformSelfDual p n).pr fun C => (∃ N, Suspect B 1 N ∧ C ⬝ N ≤ C) ∨ ∃ N, Suspect B (-1) N ∧ C ⬝ N ≤ C :=
        Law.pr_mono_support _ fun C hC => exists_suspect room (by omega) ((mem_support_uniformSelfDual four).1 hC)
    _ ≤ n * √3 ^ n * γ n (4 * B + 1) ^ 2 + n * √3 ^ n * γ n (4 * B + 1) ^ 2 :=
        (Law.pr_or_le ..).trans (add_le_add (pr_exists_suspect_le four long large one_ne_zero)
          (pr_exists_suspect_le four long large (neg_ne_zero.2 one_ne_zero)))
    _ = 8 * n ^ 7 * (16 * B + 4) ^ 22 * (√3 / 4) ^ n := by
        rw [γ, div_pow √3, show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [pow_right_comm]; norm_num]
        push_cast
        generalize (2 : ℝ) ^ n = x
        ring

end

/-- For long codes, that bound is at most `2⁻ⁿ`. -/
theorem rigidity_bound_le (long : 2 ^ 11 ≤ n) (narrow : B ≤ n) :
    8 * (n : ℝ) ^ 7 * (16 * B + 4) ^ 22 * (√3 / 4) ^ n ≤ 1 / 2 ^ n := by
  have entries : (16 * B + 4 : ℝ) ≤ 17 * n := by exact_mod_cast (by omega : 16 * B + 4 ≤ 17 * n)
  have root : √3 / 4 ≤ 13 / 15 / 2 := by numerical
  calc _ ≤ 8 * (n : ℝ) ^ 7 * (17 * n) ^ 22 * (13 / 15 / 2) ^ n := by gcongr _ * ?_ ^ _ * ?_ ^ _
    _ = 8 * (n : ℝ) ^ 7 * (17 * n) ^ 22 * (13 / 15) ^ n / 2 ^ n := by rw [div_pow _ 2, mul_div_assoc]
    _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right (polynomial_mul_exponential_le long) (by positivity)

/-- **Theorem 9.2.** -/
theorem most_codes_are_rigid : MostCodesAreRigid := fun _ _ _ four long _ large =>
  ⟨pr_not_rigid_le four long large, fun longer narrow => (pr_not_rigid_le four long large).trans (rigidity_bound_le longer narrow)⟩

/-- **Proposition 9.7.** The threshold `B⁴` is right: a little below it, the pigeonhole principle gives a small symmetry. -/
theorem small_primes_have_no_rigid_codes : SmallPrimesHaveNoRigidCodes := fun _ _ _ _ pos small selfDual =>
  not_rigid_of_pow_lt selfDual pos (pow_lt_pow_of_lt_rpow selfDual.two_mul_dim pos small)

end EquivalenceEncryption
