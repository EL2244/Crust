import DelsarteLimit.Codes.Delsarte
import DelsarteLimit.Codes.Kernels

/-! # A common centre (Theorem 13.1, Step 1)

We choose a centre `ξ` in the cube, move it to the origin, and weigh each codeword by how likely it is to result from
flipping the bits of `ξ` with probability `ρ`. Summed over all centres, a product kernel depends only on the distance
between two words. So its sum over the pairs of distinct codewords can be read off the distance distribution. If that
is at most binomial, the sum is at most what it would be for a random code.

The paper's mass `W` of a triple `(x, y, ξ)` has a factor `2^N / |C|²`. We put its inverse in the bounds instead. -/

noncomputable section

open Finset

namespace DelsarteLimit

variable {N : ℕ} {code : Finset (Fin N → Bool)} {R : Type*} [CommRing R] {K ρ : ℝ}

/-! ## Sums over pairs of distinct codewords -/

/-- A sum over the ordered pairs of distinct codewords. -/
def pairSum (code : Finset (Fin N → Bool)) (F : (Fin N → Bool) → (Fin N → Bool) → R) : R :=
  ∑ x ∈ code, ∑ y ∈ code.erase x, F x y

theorem pairSum_add_diagonal (code : Finset (Fin N → Bool)) (F : (Fin N → Bool) → (Fin N → Bool) → R) :
    pairSum code F + ∑ x ∈ code, F x x = ∑ x ∈ code, ∑ y ∈ code, F x y := by
  rw [pairSum, ← sum_add_distrib]
  exact sum_congr rfl fun x hx => sum_erase_add _ _ hx

theorem sum_pairSum {ι : Type*} (s : Finset ι) (F : ι → (Fin N → Bool) → (Fin N → Bool) → R) :
    ∑ i ∈ s, pairSum code (F i) = pairSum code fun x y => ∑ i ∈ s, F i x y :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

theorem pairSum_hammingDist (code : Finset (Fin N → Bool)) (f : ℕ → R) :
    pairSum code (fun x y => f (hammingDist x y)) =
      ∑ w ∈ Icc 1 N, #{pair ∈ code ×ˢ code | hammingDist pair.1 pair.2 = w} * f w := by
  have e : Icc 1 N = {w ∈ range (N + 1) | w ≠ 0} := by ext; simp; omega
  have := sum_card_pairs_smul code fun w => if w ≠ 0 then f w else 0
  simp only [nsmul_eq_mul, mul_ite, mul_zero, ← sum_filter] at this
  rw [e, this]
  exact sum_congr rfl fun x _ => sum_congr (by ext y; simp [and_comm, eq_comm (a := y)]) fun _ _ => rfl

/-- For `a ≤ b`, a monomial of weight at least `N / 2` is at most `((a + b) / 2)^N`. -/
theorem pow_mul_pow_le_of_heavy {a b : ℝ} {w : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) (hw : w ≤ N) (heavy : N ≤ 2 * w) :
    a ^ w * b ^ (N - w) ≤ ((a + b) / 2) ^ N := by
  have hb := ha.trans hab
  have single : a ≤ (a + b) / 2 := by linarith
  have paired : a * b ≤ ((a + b) / 2) ^ 2 := by linarith [sq_nonneg (a - b)]
  calc _ = a ^ (2 * w - N) * (a * b) ^ (N - w) := by rw [mul_pow, ← mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ ((a + b) / 2) ^ (2 * w - N) * (((a + b) / 2) ^ 2) ^ (N - w) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The paper's hypothesis `F ≲ V` on `[0, 1]`. The weights above `N / 2` obey it however large their entries are. -/
theorem AtMostBinomial.pairSum_le (h : AtMostBinomial N (distanceDistribution code) K) (hK : 0 ≤ K) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    pairSum code (fun x y => a ^ hammingDist x y * b ^ (N - hammingDist x y)) ≤
      #code ^ 2 / 2 ^ N * (K + 1) * (a + b) ^ N := by
  obtain rfl | ne := code.eq_empty_or_nonempty
  · simp [pairSum]
  have pos : (0 : ℝ) < #code := by exact_mod_cast ne.card_pos
  have hb := ha.trans hab
  have hA := distanceDistribution_nonneg code
  rw [pairSum_hammingDist code fun w => a ^ w * b ^ (N - w)]
  -- The first summand covers the weights up to `N / 2`, and the second those above.
  let bound (w : ℕ) :=
    K * #code / 2 ^ N * (a ^ w * b ^ (N - w) * N.choose w) + distanceDistribution code w * ((a + b) / 2) ^ N
  have each : ∀ w ∈ Icc 1 N, distanceDistribution code w * (a ^ w * b ^ (N - w)) ≤ bound w := by
    intro w hw
    rw [mem_Icc] at hw
    have nonneg := hA w
    obtain low | high := le_total (2 * w) N
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_right (h w hw.1 low) (by positivity)).trans_eq ?_
      rw [binomialEntry, size_distanceDistribution]
      ring
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_mul_pow_le_of_heavy ha hab hw.2 high) nonneg)
  calc _ = #code * ∑ w ∈ Icc 1 N, distanceDistribution code w * (a ^ w * b ^ (N - w)) := by
        rw [mul_sum]
        exact sum_congr rfl fun w _ => by rw [distanceDistribution]; field_simp
    _ ≤ #code * ∑ w ∈ range (N + 1), bound w := by
      refine mul_le_mul_of_nonneg_left ((sum_le_sum each).trans ?_) pos.le
      refine sum_le_sum_of_subset_of_nonneg (fun w hw => by grind) fun w _ _ => ?_
      have := hA w
      simp only [bound]
      positivity
    _ = _ := by
      simp only [bound]
      rw [sum_add_distrib, ← mul_sum, ← add_pow, ← sum_mul, ← size, size_distanceDistribution, div_pow]
      ring

/-! ## Words seen from a centre -/

/-- The word `x`, after the centre `ξ` is moved to the origin. -/
def centred (ξ x : Fin N → Bool) (l : Fin N) : Bool := x l != ξ l

/-- The distribution of a bit of mean `ρ`. -/
def bitMass (ρ : ℝ) (b : Bool) : ℝ := if b then ρ else 1 - ρ

/-- The probability that `x` results from `ξ` when each bit is flipped with probability `ρ`. -/
def noiseMass (ρ : ℝ) (ξ x : Fin N → Bool) : ℝ := ∏ l, bitMass ρ (centred ξ x l)

theorem prod_ite_eq_pow (x y : Fin N → Bool) (a b : R) :
    ∏ l, (if x l = y l then b else a) = a ^ hammingDist x y * b ^ (N - hammingDist x y) := by
  have := card_agree_add_hammingDist x y
  rw [Fintype.card_fin] at this
  rw [prod_ite, prod_const, prod_const, mul_comm]
  congr 2
  omega

theorem noiseMass_eq (ρ : ℝ) (ξ x : Fin N → Bool) :
    noiseMass ρ ξ x = ρ ^ hammingDist x ξ * (1 - ρ) ^ (N - hammingDist x ξ) := by
  rw [← prod_ite_eq_pow]
  exact prod_congr rfl fun l _ => by simp [bitMass, centred]

theorem bitMass_pos (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (b : Bool) : 0 < bitMass ρ b := by
  unfold bitMass
  split_ifs <;> linarith [hρ.1, hρ.2]

theorem noiseMass_pos (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (ξ x : Fin N → Bool) : 0 < noiseMass ρ ξ x :=
  prod_pos fun _ _ => bitMass_pos hρ _

/-- For a weighted kernel, the paper's `G₌`. -/
def equalPart (G : Bool → Bool → R) : R := G false false + G true true

/-- For a weighted kernel, the paper's `G_≠`. -/
def unequalPart (G : Bool → Bool → R) : R := G false true + G true false

/-- Summing over the centre, one coordinate at a time. -/
theorem sum_tensor_centred (G : Bool → Bool → R) (x y : Fin N → Bool) :
    ∑ ξ, tensor G (centred ξ x) (centred ξ y) =
      unequalPart G ^ hammingDist x y * equalPart G ^ (N - hammingDist x y) := by
  rw [← prod_ite_eq_pow]
  refine (Fintype.prod_sum fun l b => G (x l != b) (y l != b)).symm.trans (prod_congr rfl fun l _ => ?_)
  cases x l <;> cases y l <;> simp [equalPart, unequalPart, add_comm]

theorem sum_noiseMass (ρ : ℝ) (x : Fin N → Bool) : ∑ ξ, noiseMass ρ ξ x = 1 :=
  (sum_tensor_centred (fun u _ => bitMass ρ u) x x).trans (by simp [equalPart, bitMass])

/-- Equation (13.1): the sum over all centres selects a binomial window of distances around `2 ρ (1 - ρ) N`. -/
theorem sum_noiseMass_mul (ρ : ℝ) (x y : Fin N → Bool) : ∑ ξ, noiseMass ρ ξ x * noiseMass ρ ξ y =
    (2 * ρ * (1 - ρ)) ^ hammingDist x y * (1 - 2 * ρ * (1 - ρ)) ^ (N - hammingDist x y) := by
  simp only [noiseMass, ← prod_mul_distrib]
  refine (sum_tensor_centred (fun u v => bitMass ρ u * bitMass ρ v) x y).trans ?_
  congr 2 <;> simp [equalPart, unequalPart, bitMass] <;> ring

/-! ## The sum of a kernel over all triples -/

variable {G : Bool → Bool → ℝ} {ξ : Fin N → Bool}

/-- A kernel on bits, multiplied by the probabilities of its two arguments. -/
def weighted (ρ : ℝ) (G : Bool → Bool → ℝ) (u v : Bool) : ℝ := bitMass ρ u * bitMass ρ v * G u v

/-- The mean of a kernel over two independent bits. -/
def kernelMean (ρ : ℝ) (G : Bool → Bool → ℝ) : ℝ := unequalPart (weighted ρ G) + equalPart (weighted ρ G)

/-- The ratio `G_≠ / G₌` lies in `[0, 1]`, where `F ≲ V` holds. -/
structure FavoursEqual (ρ : ℝ) (G : Bool → Bool → ℝ) : Prop where
  nonneg : 0 ≤ unequalPart (weighted ρ G)
  le : unequalPart (weighted ρ G) ≤ equalPart (weighted ρ G)

/-- Such a kernel with mean less than `1`. Its sum over all triples will be exponentially small. -/
structure Contracting (ρ : ℝ) (G : Bool → Bool → ℝ) : Prop extends FavoursEqual ρ G where
  lt_one : kernelMean ρ G < 1

/-- The contribution of the triple `(x, y, ξ)` to the sum of a kernel. -/
def kernelTerm (ρ : ℝ) (G : Bool → Bool → ℝ) (ξ x y : Fin N → Bool) : ℝ :=
  noiseMass ρ ξ x * noiseMass ρ ξ y * tensor G (centred ξ x) (centred ξ y)

/-- The sum of a kernel over all centres and all pairs of distinct codewords. -/
def kernelSum (code : Finset (Fin N → Bool)) (ρ : ℝ) (G : Bool → Bool → ℝ) : ℝ := ∑ ξ, pairSum code (kernelTerm ρ G ξ)

theorem kernelTerm_nonneg (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (hG : ∀ u v, 0 ≤ G u v) (x y : Fin N → Bool) :
    0 ≤ kernelTerm ρ G ξ x y :=
  mul_nonneg (mul_pos (noiseMass_pos hρ _ _) (noiseMass_pos hρ _ _)).le (prod_nonneg fun _ _ => hG _ _)

/-- The constant kernel `1` measures mass. -/
theorem kernelTerm_one (x y : Fin N → Bool) : kernelTerm ρ 1 ξ x y = noiseMass ρ ξ x * noiseMass ρ ξ y := by
  simp [kernelTerm, tensor]

theorem kernelMean_one (ρ : ℝ) : kernelMean ρ 1 = 1 := by
  simp [kernelMean, unequalPart, equalPart, weighted, bitMass]
  ring

theorem favoursEqual_one (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) : FavoursEqual ρ 1 := by
  have unequal : unequalPart (weighted ρ 1) = 2 * (ρ * (1 - ρ)) := by simp [unequalPart, weighted, bitMass]; ring
  have total : unequalPart (weighted ρ 1) + equalPart (weighted ρ 1) = 1 := kernelMean_one ρ
  constructor <;> linarith [sq_nonneg (1 - 2 * ρ), mul_pos hρ.1 (by linarith [hρ.2] : 0 < 1 - ρ)]

/-- Inequality (13.2). A kernel's sum over the code is hardly larger than its sum over a random code. -/
theorem AtMostBinomial.kernelSum_le {q : ℝ} (h : AtMostBinomial N (distanceDistribution code) K) (hK : 0 ≤ K)
    (hG : FavoursEqual ρ G) (hq : kernelMean ρ G ≤ q) : kernelSum code ρ G ≤ #code ^ 2 / 2 ^ N * (K + 1) * q ^ N := by
  have product (ξ x y : Fin N → Bool) : kernelTerm ρ G ξ x y = tensor (weighted ρ G) (centred ξ x) (centred ξ y) := by
    simp only [kernelTerm, tensor, weighted, noiseMass, prod_mul_distrib]
  simp only [kernelSum, sum_pairSum, product, sum_tensor_centred]
  exact (h.pairSum_le hK hG.nonneg hG.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hG.nonneg (hG.nonneg.trans hG.le)) hq N) (by positivity))

end DelsarteLimit
