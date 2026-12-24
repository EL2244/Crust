import MinRankToLPN.Conventions.Coarser
import MinRankToLPN.Factors
import MinRankToLPN.Merging
import MinRankToLPN.Garbling
import MinRankToLPN.Garbling.Block
import MinRankToLPN.Garbling.Inputs
import MinRankToLPN.Garbling.Labels
import MinRankToLPN.Ending
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# The reduction

Support learning gives pads whose noise is a sum of many long products (`tablesExist`). These merge into few (`few_products`). Garbling
makes the equations random, and repeats those few products once for each layer of a circuit (`garbling`). Their total number is still
polynomial in their length `g`, while each is nonzero with probability `2⁻ᵍ`. So the noise is as sparse as we like (`exponential_wins`), and
sparse noise can be made independent (`fieldLPN_of_randomEquations`).

Two steps take a square root of the advantage: the labels of the garbled circuit, and the last step. They lead from the regime `l` to `l'`,
and from there to `l''`.
-/

noncomputable section
namespace MinRankToLPN
open PlainMinRank Filter Shared

variable {l l' l'' : Filter Scale} [Regime l] [Regime l'] [Robust l']

/-- The garbled circuit at its sizes. Its degree is about `2 ^ j`, which is enough to decrypt the secrets of the input pads. -/
theorem randomEquations (root : SquareRoot l l') (hard : SupportLearningIsHard l) (tables : TablesExist l') {g a b H j : ℕ} {η : ℝ}
    (merge : CanMerge (g + 1) (20 * (g + 1)) a b H) (ha : 20 * (g + 1) ≤ a) (hj : 20 * (g + 1) * a ≤ 2 ^ j)
    (sparse : ((1 + (g + 1) * (j + 2)) * H : ℕ) / 2 ^ g ≤ η) (F : ℕ) :
    ∀ᶠ s in l', ∀ K : BinaryField, K.degree ≤ s.q ^ F →
      HasRandomEquations K (s.q ^ (a * b)) (s.q ^ (4 * a)) s.tests s.ε (s.q ^ (800 * (g + 1) * 2 ^ j + 1)) (s.q ^ (3 * a)) η := by
  apply Regime.absorb_one
  filter_upwards [hasLabels root hard j, hasInputPads tables merge le_rfl ha F,
    hasBlock tables merge (by omega) ha F (n := 10 * 2 ^ (j + 2)) (by rw [pow_add]; nlinarith),
    Regime.large (2 * ((g + 1) * (j + 2)) + 5)] with s ⟨M, pos, small, labels⟩ inputs block large K hK
  have monomials (d : ℕ) : (M + 1) ^ d ≤ s.q ^ (10 * d) := pow_mul s.q 10 d ▸ Nat.pow_le_pow_left small d
  obtain ⟨ι, _, ν, card, few, near⟩ := garbling (labels _ (Nat.pow_le_pow_right (by omega) hj)) (inputs K hK M small.le pos)
    ((block K hK).layers (j + 2) (monomials _)) (by rw [pow_succ _ (j + 1)]; nlinarith [Nat.two_pow_pos (j + 1)])
  refine ⟨ι, inferInstance, ν, card.trans ?_, few.trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ sparse) (by positivity)),
    near.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast large) ((block K hK).elim fun _ h => h.1.nonneg))⟩
  · have wires := (monomials ((g + 1) * 2 ^ (j + 2))).trans
      (Nat.pow_le_pow_right (j := 800 * (g + 1) * 2 ^ j) (by omega) (by rw [pow_add]; nlinarith [Nat.zero_le ((g + 1) * 2 ^ j)]))
    rw [show 20 * (g + 1) * (10 * 2 ^ (j + 2)) = 800 * (g + 1) * 2 ^ j by ring]
    calc _ ≤ s.q ^ (800 * (g + 1) * 2 ^ j) * (1 + (g + 1) * (j + 2)) := by linarith
      _ ≤ _ := Nat.mul_le_mul_left _ (show _ ≤ s.q by omega)
  · push_cast
    ring

/-- **The race of Section 4.3.** -/
theorem exponential_wins {products : ℕ → ℕ} (poly : PolyBounded products) {η : ℝ} (pos : 0 < η) :
    ∃ g ≥ 1, products g / 2 ^ g ≤ η :=
  Eventually.exists (f := atTop) (by growth)

variable [Regime l'']

/-- **The reduction,** once there are pads with long products. -/
theorem fieldLPN_of_tables (root : SquareRoot l l') (root' : SquareRoot l' l'') (hard : SupportLearningIsHard l)
    (tables : TablesExist l') (b : ℕ) {π : ℝ} (pos : 0 < π) (lt : π < 1) :
    ∃ c > 0, ∀ᶠ s in l'', ∀ K : BinaryField, K.degree ≤ s.q ^ (c * b) → ∀ k ≥ s.q ^ c, ∀ D ≤ s.q ^ (c * b),
      s.tests.Near s.ε (fieldLPN K k D π) (unif _) := by
  obtain ⟨η, hη, ending⟩ := fieldLPN_of_randomEquations root' pos lt
  obtain ⟨C, merging⟩ := few_products
  -- After garbling, the number of unknowns is the size of a slice to a power of order `g`. So we merge for that many more equations.
  let B (g : ℕ) := 40000 * (g + 1) * (b + 1)
  let T (g : ℕ) := ((g + 1) * B g) ^ C
  obtain ⟨g, hg, sparse⟩ := exponential_wins (products := fun g => (1 + (g + 1) * (800 * (g + 1) ^ 2 + T g + 2)) * T g)
    (by simp only [T, B]; fun_prop) hη
  have big : 4 ≤ B g := le_mul_of_le_of_one_le (le_mul_of_le_of_one_le (by norm_num) g.succ_pos) b.succ_pos
  have big' : 4 ≤ (g + 1) * B g := big.trans (Nat.le_mul_of_pos_left _ g.succ_pos)
  obtain ⟨a, H, ha, exponent, few, merge⟩ := merging (g + 1) (by omega) (B g) (by omega) (20 * (g + 1)) (by omega)
  have apos : 0 < a := by omega
  -- The exponent `a` is huge, but the number of layers depends only on its logarithm `j`.
  obtain ⟨j, above, below⟩ : ∃ j, 20 * (g + 1) * a ≤ 2 ^ j ∧ 2 ^ j ≤ 20 * (g + 1) * a * 2 :=
    ⟨_, (Nat.lt_pow_succ_log_self one_lt_two _).le, Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by positivity))⟩
  have hj : j ≤ 800 * (g + 1) ^ 2 + T g := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    calc 2 ^ j ≤ 20 * (g + 1) * (20 * (g + 1) * 2 ^ T g) * 2 := below.trans (by gcongr)
      _ = 800 * (g + 1) ^ 2 * 2 ^ T g := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans (pow_add ..).ge
  refine ⟨40000 * (g + 1) ^ 2 * a, by positivity, ?_⟩
  filter_upwards [Regime.large 1, ending _ _ _ _ _ (by omega) (by nlinarith)
    (randomEquations root hard tables merge ha above (le_trans (by gcongr) sparse) (40000 * (g + 1) ^ 2 * a * b))]
    with s large lpn K hK k hk D hD
  refine lpn K hK k ((Nat.pow_le_pow_right large ?_).trans hk) D (hD.trans (Nat.pow_le_pow_right large ?_))
  · nlinarith [Nat.mul_le_mul_left (g + 1) below, Nat.zero_le (g ^ 2 * a), Nat.zero_le (g * a)]
  · simp only [B]
    nlinarith [Nat.zero_le ((g + 1) ^ 2 * a)]

/-- **Support learning implies LPN,** over every field of characteristic two. -/
theorem fieldLPN_of_supportLearning (root : SquareRoot l l') (root' : SquareRoot l' l'') (hard : SupportLearningIsHard l) (b : ℕ)
    {π : ℝ} (pos : 0 < π) (lt : π < 1) :
    ∃ c > 0, ∀ᶠ s in l'', ∀ K : BinaryField, K.degree ≤ s.q ^ (c * b) → ∀ k ≥ s.q ^ c, ∀ D ≤ s.q ^ (c * b),
      s.tests.Near s.ε (fieldLPN K k D π) (unif _) := by
  obtain ⟨c, hc, lpn⟩ := fieldLPN_of_tables root.coarser root'.coarser hard.coarser (tablesExist fun F => root.once (hard F)) b pos lt
  obtain ⟨c', hc', lpn⟩ := ((eventually_gt_atTop 0).and (eventually_coarser.1 lpn)).exists
  exact ⟨c' * c, by positivity, by simpa only [mul_assoc, pow_mul _ c'] using lpn⟩

end MinRankToLPN
