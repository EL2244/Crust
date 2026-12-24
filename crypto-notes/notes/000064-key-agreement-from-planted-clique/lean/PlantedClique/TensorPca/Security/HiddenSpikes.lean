import PlantedClique.TensorPca.OneRun.RealRun
import PlantedClique.TensorPca.LowDegrees
import PlantedClique.TensorPca.Spikes

/-!
# A test on spikes with hidden directions

A party's *spike* at a node is its secret direction times its tensor. Alice's first message is her spike in noise, and
Bob's reply can be made from his. Steps 1 and 3 of Proposition 14.14 both ask what a test can make of such spikes, and
this file answers for both.

The directions are unknown except for what the turns have revealed. So the spikes are tame, and only the low terms of a
test matter (`spikes_remainder`). The first that parity leaves is linear in every spike. Averaging it replaces each
direction by its mean, which lies on the last line, and the signal by the contraction (`ex_linearTerm`).
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {I J : Type} [Fintype I] [Fintype J] {k m n t C : ℕ}

/-! ## Spikes in any directions -/

/-- The inner product of the spikes with some matrices is linear in the signs. -/
theorem spikes_dotProduct (σ : Fin k → Bool) (a : ℝ) (c : Fin k → I → ℝ) (φ : Fin k → J → ℝ) (G : Fin k × I × J → ℝ) :
    spikes σ a c φ ⬝ᵥ G = ∑ u, sgn (σ u) * (a * φ u ⬝ᵥ c u ᵥ* slice G u) := by
  simp only [dotProduct, vecMul, Fintype.sum_prod_type, mul_sum, spikes, slice, of_apply]
  exact sum_congr rfl fun u _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

/-- Their length does not depend on the signs. -/
theorem spikes_self (σ : Fin k → Bool) (a : ℝ) (c : Fin k → I → ℝ) (φ : Fin k → J → ℝ) :
    spikes σ a c φ ⬝ᵥ spikes σ a c φ = ∑ u, a ^ 2 * l2Norm (c u) ^ 2 * l2Norm (φ u) ^ 2 := by
  simp only [dotProduct, Fintype.sum_prod_type, spikes, ← sq, mul_pow, sgn_sq, one_mul, l2Norm_sq_real, ← mul_sum,
    ← sum_mul]

/-- A crude bound on the terms of degree `D` or more of a test. It holds for all unit directions, hidden or not. -/
theorem abs_remainder_spikes_le (k D : ℕ) : ∃ K : ℕ, ∀ {I J : Type} [Fintype I] [Fintype J] {m C : ℕ}
    {F : (Fin k × I × J → ℝ) → ℝ} {r : ℝ}, RealTest m C F → 0 ≤ r → r ≤ 1 → ∀ σ a {c φ},
    (∀ u, l2Norm (c u) = 1) → (∀ u, l2Norm (φ u) = 1) → |taylorRemainder F D r (spikes σ a c φ)| ≤ K * |a| ^ D := by
  obtain ⟨K, small⟩ := abs_taylorRemainder_le D
  obtain ⟨K', large⟩ := exists_nat_ge (K * √k ^ D)
  refine ⟨K', fun test low high σ a c φ hc hφ => (small _ _ test.measurable test.bounded _ _ low).trans ?_⟩
  have length : l2Norm (spikes σ a c φ) = √k * |a| := by
    rw [← Real.sqrt_sq (l2Norm_nonneg _), ← dotProduct_self_eq_l2Norm_sq, spikes_self]
    simp [hc, hφ, Real.sqrt_sq_eq_abs]
  calc _ ≤ K * (1 * (√k * |a|)) ^ D := by rw [length]; gcongr
    _ ≤ _ := by rw [one_mul, mul_pow, ← mul_assoc]; gcongr

/-! ## Hidden directions -/

/-- What Eve does not know of a party: its directions `x`, redrawn given the turns `Us`, and its signal. -/
abbrev unknowns (H : Network k) (m : ℕ) (Us : Fin k → Bases n t) (x : Fin k → Vec n t) :
    Random ((Fin k → Vec n t) × (Fin k → Triple m → ℝ)) :=
  (Random.pi fun u => redraw (Us u) (x u)).prod (signal H m)

/-- The fourth root of the number of entries of a matrix with `n ^ t` rows and `M` columns. For tensor PCA with as many
entries, this length of the spike is the threshold. -/
def amplitude (k n t : ℕ) : ℝ := √(√n) ^ t * threshold (side k n)

theorem amplitude_pos (k n t : ℕ) [NeZero n] : 0 < amplitude k n t :=
  mul_pos (by have := NeZero.pos n; positivity) (threshold_pos _)

positivity_lemma amplitude_pos

/-- For Alice's square matrix it is `√M`. -/
theorem amplitude_square (k n : ℕ) [NeZero k] : amplitude k n (turnCount k + 1) = sqrtM k n := by
  rw [amplitude, ← threshold_side, ← sq, sqrtM]

variable {H : Network k} {Us : Fin k → Bases n t} {x : Fin k → Vec n t}

/-- The redrawn directions and the tensors are unit vectors, and the last numbers have not changed. -/
theorem ae_unknowns [NeZero m] (orthonormal : ∀ u, (Us u).Orthonormal) (unit : ∀ u, l2Norm (x u) = 1) :
    ∀ᵐ p ∂(unknowns H m Us x).toMeasure, (∀ u, l2Norm (p.1 u) = 1) ∧ (∀ u, l2Norm (p.2 u) = 1) ∧
      ∀ u, p.1 u ⬝ᵥ (Us u).line = x u ⬝ᵥ (Us u).line := by
  filter_upwards [Random.ae_prod (Random.ae_pi fun u => (orthonormal u).ae_redraw (x u)) (ae_signal H)]
    with p ⟨same, tensors⟩
  exact ⟨fun u => (same u).1.trans (unit u), tensors, fun u => (same u).2⟩

/-- **The second half of Lemma 14.8(c).** If the turns have left the directions hidden, then spikes of this amplitude
are tame. Their weight, in the sense of `Tame.lean`, is `O(n)`. -/
theorem tame_unknowns [NeZero k] (hn : 2 ≤ n) (hides : ∀ u, Hides (Us u) (x u)) (σ : Fin k → Bool) :
    Tame n (t + 3 * (15 * k ^ 2)) ((8 * k ^ 5 : ℕ) * n)
      ((unknowns H (side k n) Us x).map fun (c, φ) => spikes σ (amplitude k n t) c φ) := by
  have : NeZero n := ⟨by omega⟩
  have pos := threshold_pos (side k n)
  have root : 0 < √(√n) := by have := NeZero.pos n; positivity
  -- Scaled by the amplitude, a hidden direction has the weight `n M ^ (1/4)`.
  have scaled (u) : |sgn (σ u) * amplitude k n t| * (n / √(√n) ^ t) = threshold (side k n) * n := by
    rw [abs_mul, abs_sgn, abs_of_pos (amplitude_pos k n t), amplitude]
    field_simp
  have direction (u) := (((hides u).tame hn).smul (sgn (σ u) * amplitude k n t)).mono le_rfl (scaled u).le
  -- The product with the signal divides the weight by `M ^ (1/4)`.
  have divisor : √n ^ (3 * (15 * k ^ 2)) = threshold (side k n) := by
    rw [threshold_side, turnCount_succ, show 90 * k ^ 2 = 2 * (3 * (15 * k ^ 2)) by ring, pow_mul _ 2,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
  have large : n ^ (2 * (15 * k ^ 2)) ≤ side k n := le_of_eq (by rw [side]; ring)
  have tame := tame_spikes H (NeZero.pos n) large direction
  rw [divisor, Random.pi_map _] at tame
  rw [unknowns]
  flatten at tame ⊢
  exact tame.mono le_rfl (le_of_eq (by push_cast; field_simp))

/-- The spikes of all nodes have polynomially many entries. -/
private theorem card_entries_le [NeZero k] (large : k ≤ n) (t : ℕ) :
    Fintype.card (Fin k × Fin (n ^ t) × Triple (side k n)) ≤ n ^ (t + (turnCount k + 1) + 1) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_cells, Fintype.card_fin, Fintype.card_fin, ← pow_add,
    pow_succ' n (t + _)]
  exact Nat.mul_le_mul_right _ large

/-- **Lemma 14.9,** for such spikes. On average, the terms of degree `D` or more of a test are at most `(n² r) ^ D`,
plus an error that is below every power of `1 / n`. -/
theorem spikes_remainder (odd : HardAtOddOrders) (k t C A : ℕ) [NeZero k] {D : ℕ} (hD : 1 ≤ D) : ∀ᶠ n : ℕ in atTop,
    ∀ (H : Network k) {Us : Fin k → Bases n t} {x F r}, (∀ u, Hides (Us u) (x u)) → (∀ u, l2Norm (x u) = 1) →
      RealTest (side k n) C F → Weak n r → ∀ σ, (unknowns H (side k n) Us x).MeanLE
        (fun (c, φ) => taylorRemainder F D r (spikes σ (amplitude k n t) c φ)) ((n ^ 2 * r) ^ D + 1 / (n : ℝ) ^ A) := by
  obtain ⟨K, crude⟩ := abs_remainder_spikes_le k D
  -- The lemma has one exponent for its accuracy, for the size of the test and for the number of inputs.
  obtain ⟨B, accuracy, size, inputs⟩ : ∃ B, A ≤ B ∧ (30 * k ^ 2 + 1) * C ≤ B ∧ t + (turnCount k + 1) + 1 ≤ B :=
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  filter_upwards [low_degrees odd (t + 3 * (15 * k ^ 2)) (8 * k ^ 5) B hD, eventually_ge_atTop k, eventually_ge_atTop 2]
    with n low large hn H Us x F r hides unit test weak σ
  have : NeZero n := ⟨by omega⟩
  have hF := test.measurable
  have few := (card_entries_le large t).trans (Nat.pow_le_pow_right (NeZero.pos n) inputs)
  have efficient : RealTest n B F :=
    (test.mono (Nat.pow_le_pow_right (NeZero.pos n) (Nat.le_succ _)) le_rfl).of_pow.mono le_rfl size
  have small := low _ _ F few (tame_unknowns (H := H) hn hides σ) efficient r weak.nonneg weak.le
  rw [Random.ex_map _] at small
  -- The crude bound shows that the mean exists.
  have bounded := Random.MeanLE.of_bounded <| (ae_unknowns (H := H) (fun u => (hides u).1) unit).mono
    fun p ⟨hc, hφ, _⟩ => crude test weak.nonneg weak.le_one σ (amplitude k n t) hc hφ
  exact ⟨bounded.measurable, bounded.integrable, small.trans (add_le_add le_rfl (inverse_pow_le n accuracy))⟩

/-! ## The term that is linear in every spike -/

/-- The product, over the nodes, of the inner products of the spikes `M ^ (1/4) c φᵀ` with the matrices `Y`. -/
abbrev spikeProduct (c : Fin k → I → ℝ) (φ : Fin k → Triple m → ℝ) (Y : Fin k → Matrix I (Triple m) ℝ) : ℝ :=
  ∏ u, threshold m * φ u ⬝ᵥ c u ᵥ* Y u

/-- The correlation of a test `F` of the noise with this product, where `Y` is the noise plus fixed matrices `A`. For
`A = 0` it is the term of the power series of `F` that is linear in every spike. -/
def linearTerm (F : (Fin k × I × Triple m → ℝ) → ℝ) (A : Fin k → Matrix I (Triple m) ℝ) (c : Fin k → I → ℝ)
    (φ : Fin k → Triple m → ℝ) : ℝ :=
  (gaussian _).ex fun G => spikeProduct c φ (fun u => slice G u + A u) * F G

variable [NeZero m] (orthonormal : ∀ u, (Us u).Orthonormal) (unit : ∀ u, l2Norm (x u) = 1)
include orthonormal unit

/-- A crude bound on the product, which lets us exchange means. -/
private theorem ae_abs_spikeProduct_le : ∀ᵐ p ∂(unknowns H m Us x).toMeasure, ∀ Y : Fin k → Matrix _ _ ℝ,
    |spikeProduct p.1 p.2 Y| ≤ ∏ u, threshold m * ∑ j, ∑ i, |Y u i j| := by
  have crude {I : Type} [Fintype I] {v : I → ℝ} (unit : l2Norm v = 1) (w : I → ℝ) : |v ⬝ᵥ w| ≤ ∑ i, |w i| :=
    (abs_dotProduct_le v w).trans (by simpa [unit] using l2Norm_le_sum_norm w)
  have pos := threshold_pos m
  filter_upwards [ae_unknowns orthonormal unit] with p ⟨hc, hφ, _⟩ Y
  simp only [spikeProduct, abs_prod, abs_mul, abs_of_pos pos]
  gcongr with u
  exact (crude (hφ u) _).trans (sum_le_sum fun j _ => crude (hc u) _)

/-- For fixed matrices `Y`, the mean of the product is the contraction of the tensors `Yᵀ e`, where `e` is the last
line, times the last numbers. -/
theorem ex_spikeProduct (Y : Fin k → Matrix (Fin (n ^ t)) (Triple m) ℝ) :
    ((unknowns H m Us x).ex fun (c, φ) => spikeProduct c φ Y)
      = (∏ u, x u ⬝ᵥ (Us u).line) * H.contraction fun q => ((Us q.1).line ᵥ* Y q.1) q.2 := by
  -- The directions are independent, and the mean of each is its last number times `e`.
  have directions (φ) : ((Random.pi fun u => redraw (Us u) (x u)).ex fun c => spikeProduct c φ Y)
      = (∏ u, x u ⬝ᵥ (Us u).line) * spikeProduct (fun u => (Us u).line) φ Y := by
    have linear (c : Vec n t) (u) : φ u ⬝ᵥ c ᵥ* Y u = c ⬝ᵥ Y u *ᵥ φ u := by rw [dotProduct_comm, dotProduct_mulVec]
    simp only [spikeProduct, linear, ← prod_mul_distrib]
    refine (integral_fintype_prod_eq_prod fun u c => threshold m * c ⬝ᵥ Y u *ᵥ φ u).trans ?_
    exact prod_congr rfl fun u _ => (Random.ex_const_mul _ _ _).trans (by rw [(orthonormal u).ex_redraw, mul_left_comm])
  -- Then (Averaging) turns the mean over the signal into the contraction.
  have bounded := Random.MeanLE.of_bounded ((ae_abs_spikeProduct_le (H := H) orthonormal unit).mono fun _ h => h Y)
  rw [Random.ex_prod_symm bounded.integrable, Random.ex_congr _ directions, Random.ex_const_mul, ex_signal]

/-- So on average the linear term is the correlation of the test with a contraction. -/
theorem ex_linearTerm {F : (Fin k × Fin (n ^ t) × Triple m → ℝ) → ℝ} (test : RealTest m C F) (A) :
    ((unknowns H m Us x).ex fun (c, φ) => linearTerm F A c φ) = (∏ u, x u ⬝ᵥ (Us u).line)
      * (gaussian _).ex fun G => F G * H.contraction fun q => ((Us q.1).line ᵥ* (slice G q.1 + A q.1)) q.2 := by
  have hF := test.measurable
  have integrable : Integrable (fun G : Fin k × Fin (n ^ t) × Triple m → ℝ =>
      ∏ u, threshold m * ∑ j, ∑ i, |G (u, i, j) + A u i j|) (gaussian _).toMeasure := by integrable_by_growth
  calc _ = (gaussian _).ex fun G =>
          (unknowns H m Us x).ex fun (c, φ) => spikeProduct c φ (fun u => slice G u + A u) * F G := by
        refine Random.ex_comm_of_le integrable ((ae_abs_spikeProduct_le orthonormal unit).mono fun p size G => ?_)
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (test.bounded G)).trans (size _)
    _ = _ := by
        rw [← Random.ex_const_mul]
        refine Random.ex_congr _ fun G => ?_
        rw [Random.ex_mul_const, ex_spikeProduct orthonormal unit, mul_assoc, mul_comm (F G)]

end PlantedClique.Pca
