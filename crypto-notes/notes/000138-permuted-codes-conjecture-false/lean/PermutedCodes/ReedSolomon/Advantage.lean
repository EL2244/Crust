import PermutedCodes.Binary.TupleTest
import PermutedCodes.Statements
import Shared.Algebra.Codes.ReedSolomon
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Entropy.BinaryCalculus

/-!
# Reed–Solomon codes written in bits: the advantage of the test

The field now has `q = 2 ^ b` elements and the code has length `q - 1`, so there are `2 ^ O(b²)` tuples of columns. The
degree `q ^ α` of the code is so low that multiplicities are not needed: the test reads `T = k b` rows and interpolates with
degree `q ^ β`, where `α + β < 1`. That gives about `q ^ (β T)` unknowns, against lists of `q ^ (h(μ) T)` candidates if a
fraction `μ` of the bits may be wrong. The algorithm builds its own field with `2 ^ b` elements, which is isomorphic to that
of the code.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset Filter Topology TupleTest
open scoped Classical

namespace ReedSolomon

/-- The constants `β = a / n`, `μ = m / l` and `k` of the test. -/
structure Constants (α η₀ : ℝ) where
  (a n m l k : ℕ)
  degree : α + a / n < 1
  radius : η₀ / 2 < m / l
  half : (m / l : ℝ) ≤ 1 / 2
  rows : 7 ≤ k * (a / n - 2 * binaryEntropy (m / l))

theorem exists_fraction_between {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : ∃ a n : ℕ, x < a / n ∧ a / n < y := by
  obtain ⟨r, lower, upper⟩ := exists_rat_btwn h
  lift r to ℚ≥0 using Rat.cast_nonneg.1 (hx.trans lower.le)
  exact ⟨r.num, r.den, NNRat.cast_def (K := ℝ) r ▸ ⟨lower, upper⟩⟩

variable {α η₀ : ℝ}

theorem exists_constants (η0 : 0 < η₀) (η1 : η₀ < 1) (h : 2 * binaryEntropy (η₀ / 2) < 1 - α) :
    Nonempty (Constants α η₀) := by
  obtain ⟨_, y, ⟨left, right⟩, near⟩ := ((eventually_lt_nhds (by linarith : η₀ / 2 < 1 / 2)).and
    (((continuous_binaryEntropy.tendsto _).const_mul 2).eventually_lt_const h)).exists_Ioo_subset
  obtain ⟨m, l, lower, upper⟩ := exists_fraction_between (half_pos η0).le right
  obtain ⟨half, entropy⟩ := near ⟨left.trans lower, upper⟩
  obtain ⟨a, n, room, degree⟩ := exists_fraction_between (x := 2 * binaryEntropy (m / l)) (y := 1 - α)
    (mul_nonneg zero_le_two (binaryEntropy_nonneg (by linarith) (by linarith))) entropy
  obtain ⟨k, hk⟩ := exists_nat_ge (7 / (a / n - 2 * binaryEntropy (m / l)))
  exact ⟨a, n, m, l, k, by linarith, lower, half.le, (div_le_iff₀ (sub_pos.2 room)).1 hk⟩

namespace Constants

variable (p : Constants α η₀)

theorem k_pos : 0 < p.k := Nat.pos_of_ne_zero fun zero => by have := p.rows; norm_num [zero] at this

/-- The degree, about `q ^ β`. -/
def τ (b : ℕ) : ℕ := 2 ^ (p.a * b / p.n)

/-- The number `μ b T` of errors that are allowed in a tuple of columns. -/
def R (b : ℕ) : ℕ := p.m * (b * (p.k * b)) / p.l

theorem τ_bounds (b : ℕ) : p.τ b ≤ (2 ^ b : ℝ) ^ (p.a / p.n : ℝ) ∧ (2 ^ b : ℝ) ^ (p.a / p.n : ℝ) ≤ p.τ b * 2 := by
  rw [τ, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ]
  simp only [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Real.rpow_le_rpow_left_iff one_lt_two]
  rw [show (b * (p.a / p.n) : ℝ) = (p.a * b : ℕ) / p.n by push_cast; ring, Nat.cast_succ]
  exact ⟨Nat.cast_div_le, (lt_natCast_div_add_one _ _).le⟩

/-- **The test** for symbols of `b` bits, computing in the field `L`. -/
def testOver (L : Type) [Field L] [Fintype L] (b : ℕ) : Test (ZMod 2) := fun Y =>
  Accepts (polys L (p.k * b) (p.τ b)) b 1 1 (p.R b) (columns (p.k * b) Y.2.2)

end Constants

variable {L : Type} [Field L] {N T b : ℕ}

/-- Lemma 6.4 for a line: along the curve, `Ψ` is a polynomial in one variable of degree at most `τ D`. -/
theorem forces {τ D : ℕ} {n : ℝ} {x : Fin N → L} (hx : Function.Injective x) {f : Fin T → Polynomial L}
    (hf : ∀ t, (f t).natDegree ≤ D) (enough : τ * D < n) : Forces (polys L T τ) 1 1 (fun t i => (f t).eval (x i)) n := by
  intro Ψ hΨ S hS zeros
  have value (y : L) : MvPolynomial.eval (fun t => (f t).eval y) Ψ = (MvPolynomial.aeval f Ψ).eval y :=
    (Ψ.comp_aeval_apply f (Polynomial.aeval y)).symm
  simp only [MvPolynomial.vanishesToOrder_one_iff, value] at zeros ⊢
  have degree : (MvPolynomial.aeval f Ψ).natDegree < #S :=
    (Ψ.aeval_natDegree_le ((MvPolynomial.mem_restrictTotalDegree ..).1 hΨ) f hf).trans_lt (mod_cast enough.trans_le hS)
  exact congrFun (LinearCode.eq_zero_of_mem_reedSolomon hx (LinearCode.eval_mem_reedSolomon degree) le_rfl zeros)

/-- The `b`-th root of (candidates)² × (one candidate's share). -/
theorem product_le {q h β τ T : ℝ} {k : ℕ} (hq : 1 ≤ q) (hT : 0 ≤ T) (rows : 7 ≤ k * (β - 2 * h)) (hτ : q ^ β ≤ τ * 2) :
    (q ^ 2 * (2 * q * (q ^ h) ^ k)) ^ 2 * (T / τ) ^ k ≤ 4 * (2 * T) ^ k / q := by
  have q0 : 0 < q := by linarith
  have power := Real.rpow_pos_of_pos q0 β
  have key : q ^ 7 * ((q ^ h) ^ k) ^ 2 ≤ (τ * 2) ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ power.le hτ k)
    simp only [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
    exact Real.rpow_le_rpow_of_exponent_le hq (by push_cast; linarith)
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos (by linarith) k) q0, mul_pow 2 T]
  rw [mul_pow] at key
  linarith [mul_le_mul_of_nonneg_right key (pow_nonneg hT k)]

variable [Fintype L] (p : Constants α η₀)

/-- With `q = 2 ^ b`, there are at most `q ^ (h(μ) T)` error patterns. -/
theorem card_patterns_le (b : ℕ) : #(errors (ZMod 2) (Fin b × Fin (p.k * b)) (p.R b)) ≤
    (((2 ^ b : ℝ) ^ binaryEntropy (p.m / p.l)) ^ p.k) ^ b := by
  rw [card_errors, ZMod.card, Code.ballVolume_two, Nat.cast_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine (sum_choose_le_two_rpow_binaryEntropy (by positivity) p.half
    (Nat.cast_div_le.trans_eq (by push_cast; ring))).trans_eq ?_
  simp only [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  exact congrArg _ (by push_cast; ring)

/-- One candidate imposes one equation, on at least `(τ / T) ^ T` unknowns. -/
theorem fewZeros (card : Fintype.card L = 2 ^ b) (hb : 0 < b) (hτ : p.τ b < 2 ^ b) :
    FewZeros (polys L (p.k * b) (p.τ b)) 1 1 ((p.k * b * (b * Real.log 2) + 1) * ((p.k * b / p.τ b) ^ p.k) ^ b) := by
  refine (fewZeros_polys 1 (by omega)).mono ?_
  simp only [card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.sub_self, add_zero, Nat.choose_self]
  refine mul_le_mul_of_nonneg_left ?_ (by have := Real.log_pos one_lt_two; positivity)
  have T0 : (0 : ℝ) < (p.k * b : ℕ) := mod_cast Nat.mul_pos p.k_pos hb
  have ratio : (0 : ℝ) < p.τ b / (p.k * b : ℕ) := div_pos (mod_cast Nat.two_pow_pos _) T0
  rw [← pow_mul, ← Nat.cast_mul, ← inv_div (p.τ b : ℝ), inv_pow, Nat.cast_one, one_div]
  exact inv_anti₀ (pow_pos ratio _) <| le_trans
    (pow_le_pow_left₀ ratio.le (div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left ..)) T0.le) _)
    (Nat.div_pow_le_choose (Nat.le_add_right ..))

/-- **The uniform case.** -/
theorem pr_uniform (card : Fintype.card L = 2 ^ b) (hb : 0 < b) (hN : N ≤ 2 ^ b) (hτ : p.τ b < 2 ^ b)
    (large : 4 * (2 * (p.k * b)) ^ p.k / 2 ^ b ≤ (1 / 2 : ℝ)) :
    (unif (Fin (N * b) → Fin (p.k * b) → ZMod 2)).pr (Accepts (polys L (p.k * b) (p.τ b)) b 1 1 (p.R b)) ≤
      (p.k * b * (b * Real.log 2) + 1) * (1 / 2) ^ b := by
  have q1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have product := (product_le (T := p.k * b) q1 (by positivity) p.rows (p.τ_bounds b).2).trans large
  have E1 : 1 ≤ ((2 ^ b : ℝ) ^ binaryEntropy (p.m / p.l)) ^ p.k :=
    one_le_pow₀ (Real.one_le_rpow q1 (binaryEntropy_nonneg (by positivity) (by linarith [p.half])))
  have patterns := card_patterns_le p b
  generalize ((2 ^ b : ℝ) ^ binaryEntropy (p.m / p.l)) ^ p.k = E at *
  have candidates : ((N * b : ℕ) : ℝ) ^ b * #(guesses L b (p.k * b) (p.R b)) ≤ ((2 ^ b) ^ 2 * (2 * 2 ^ b * E)) ^ b := by
    rw [mul_pow ((2 ^ b : ℝ) ^ 2), mul_pow _ E, sq]
    exact candidates_le card (mod_cast Nat.mul_le_mul hN Nat.lt_two_pow_self.le) patterns
  have one : 1 ≤ (2 ^ b : ℝ) ^ 2 * (2 * 2 ^ b * E) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1) (one_le_mul_of_one_le_of_one_le (by linarith) E1)
  have log : (0 : ℝ) ≤ p.k * b * (b * Real.log 2) + 1 := by have := Real.log_pos one_lt_two; positivity
  refine (pr_uniform_le (fewZeros p card hb hτ) (one_le_pow₀ one) candidates).trans <|
    le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) product b) log)
  generalize (2 ^ b : ℝ) ^ 2 * (2 * 2 ^ b * E) = Λ, (p.k * b / p.τ b : ℝ) ^ p.k = z
  ring

/-- **The structured case.** The code is over `K`, and an isomorphism moves its curve into the field `L` of the algorithm. -/
theorem pr_structured {K : Type} [Field K] [Algebra (ZMod 2) K] (φ : K ≃+* L) {x : Fin N → K} (hx : Function.Injective x)
    (B : Fin N → Module.Basis (Fin b) (ZMod 2) K) {D : ℕ} (hN : 0 < N) (enough : (p.τ b * D : ℝ) < N - 1 / 4 * N - 1)
    {bits : Fin (p.k * b) → Fin (N * b) → ZMod 2} (hbits : ∀ t, bits t ∈ binaryImage B (LinearCode.reedSolomon x (D + 1)))
    {η : ℝ} (hη : η ∈ Set.Icc 0 η₀) (η1 : η₀ ≤ 1) (σ : Equiv.Perm (Fin (N * b))) (π : Fin (N * b) → Equiv.Perm (ZMod 2)) :
    1 - 1 / ((p.m / p.l - η₀ / 2) ^ 2 * p.k) / b ^ 2 ≤ (Law.pi fun i => Law.pi fun t => resample η (π i (bits t (σ i)))).pr
      (Accepts (polys L (p.k * b) (p.τ b)) b 1 1 (p.R b)) := by
  choose w hw written using hbits
  choose f hf values using fun t => LinearCode.mem_reedSolomon_succ.1 (hw t)
  have moved (i) : fromBits (fun u => φ (B i u)) = φ ∘ fromBits (B i) := funext fun y => by simp [fromBits, apply_ite φ]
  have spells (t) : Spells (fun i u => φ (B i u)) (bits t) fun i => ((f t).map φ.toRingHom).eval (φ.toRingHom (x i)) := by
    intro i
    rw [moved, Function.comp_apply, ← written, spells_toBits B (w t) i, values]
    exact (Polynomial.eval_map_apply φ.toRingHom _).symm
  have radius : (η / 2 + (p.m / p.l - η₀ / 2)) * (b * (p.k * b : ℕ)) < p.R b + 1 :=
    calc _ ≤ (p.m / p.l : ℝ) * (b * (p.k * b : ℕ)) := mul_le_mul_of_nonneg_right (by linarith [hη.2]) (by positivity)
      _ = (p.m * (b * (p.k * b)) : ℕ) / p.l := by push_cast; ring
      _ < p.R b + 1 := lt_natCast_div_add_one _ _
  refine le_of_eq_of_le ?_ <| le_pr_structured
    (fun i => moved i ▸ φ.bijective.comp (fromBits_basis (B i) ▸ (B i).equivFun.symm.bijective)) spells
    (forces (φ.injective.comp hx) (fun t => Polynomial.natDegree_map_le.trans (hf t)) enough)
    hN (by norm_num) (by norm_num) hη.1 (hη.2.trans η1) (sub_pos.2 p.radius) radius σ π
  generalize (p.m / p.l - η₀ / 2 : ℝ) = ε
  simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv]
  ring

theorem sizes [Algebra (ZMod 2) L] (x : Fin N ≃ Lˣ) (B : Fin N → Module.Basis (Fin b) (ZMod 2) L) :
    Fintype.card L = 2 ^ b ∧ N + 1 = 2 ^ b := by
  have card : Fintype.card L = 2 ^ b := by simp [Fintype.card_congr (B (x.symm 1)).equivFun.toEquiv]
  have units := (Fintype.card_fin N).symm.trans ((Fintype.card_congr x).trans (Fintype.card_units L))
  exact ⟨card, by have := Nat.two_pow_pos b; omega⟩

/-- Along the curve, the polynomials have degree at most `q / 4`. -/
theorem eventually_low_degree : ∀ᶠ b : ℕ in atTop, p.τ b * (2 ^ b : ℝ) ^ α * 4 ≤ 2 ^ b := by
  have gap := sub_pos.2 p.degree
  have large : ∀ᶠ b : ℕ in atTop, 4 ≤ (2 ^ b : ℝ) ^ (1 - (α + p.a / p.n)) := by
    generalize 1 - (α + p.a / p.n) = γ at gap
    growth
  filter_upwards [large] with b large
  have q0 : (0 : ℝ) < 2 ^ b := by positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (p.τ_bounds b).1 (by positivity)) large (by norm_num)
    (by positivity)).trans_eq ?_
  rw [← Real.rpow_add q0, ← Real.rpow_add q0, add_comm _ α, add_sub_cancel, Real.rpow_one]

/-- The advantage of the test, for all large `b`. -/
theorem advantage (α0 : 0 ≤ α) (η1 : η₀ ≤ 1) : ∃ c : ℝ, ∀ᶠ b : ℕ in atTop,
    ∀ (L K : Type) [Field L] [Fintype L] [Field K] [Fintype K] [Algebra (ZMod 2) K], Fintype.card L = 2 ^ b →
      ∀ (N : ℕ) (x : Fin N ≃ Kˣ) (B : Fin N → Module.Basis (Fin b) (ZMod 2) K),
        ∀ C ≤ binaryImage B (LinearCode.reedSolomon (fun i => (x i : K)) (⌊(Fintype.card K : ℝ) ^ α⌋₊ + 1)),
          ∀ η ∈ Set.Icc 0 η₀, ∀ Q ≥ p.k * b, 1 - c / b ^ 2 ≤ Adv (p.testOver L b) (permutedCode C η Q) := by
  have large {k : ℕ} (hk : 0 < k) : ∀ᶠ b : ℕ in atTop,
      4 * (2 * (k * b)) ^ k / 2 ^ b ≤ (1 / 2 : ℝ) ∧ (k * b * (b * Real.log 2) + 1) * (1 / 2) ^ b ≤ 1 / b ^ 2 := by
    have := Real.log_pos one_lt_two
    growth
  refine ⟨1 / ((p.m / p.l - η₀ / 2) ^ 2 * p.k) + 1, ?_⟩
  filter_upwards [large p.k_pos, eventually_low_degree p, eventually_ge_atTop 2]
    with b large degree two L K _ _ _ _ _ cardL N x B C hC η hη Q hQ
  obtain ⟨cardK, length⟩ := sizes x B
  have four : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right two_pos two
  have enough : (p.τ b * ⌊(Fintype.card K : ℝ) ^ α⌋₊ : ℝ) < N - 1 / 4 * N - 1 := by
    rw [cardK, Nat.cast_pow, Nat.cast_ofNat]
    replace length : (N + 1 : ℝ) = 2 ^ b := mod_cast length
    replace four : (2 ^ 2 : ℝ) ≤ 2 ^ b := mod_cast four
    linarith [mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ (2 ^ b : ℝ) ^ α by positivity)) (p.τ b).cast_nonneg]
  have hτ : (p.τ b : ℝ) < 2 ^ b := by
    linarith [le_mul_of_one_le_right (p.τ b).cast_nonneg (Real.one_le_rpow (one_le_pow₀ (n := b) one_le_two) α0),
      pow_pos (two_pos (α := ℝ)) b]
  refine le_adv_permutedCode fun σ π bits hbits => ?_
  have structured := pr_structured p (FiniteField.ringEquivOfCardEq (cardK.trans cardL.symm))
    (Units.val_injective.comp x.injective) B (by omega) enough (fun t => hC (hbits (t.castLE hQ))) hη η1 σ π
  have uniform := (pr_uniform p (N := N) cardL (by omega) (by omega) (mod_cast hτ) large.1).trans large.2
  rw [adv_disguise (accepts := Accepts (polys L _ _) b 1 1 _) (fun Y => by rw [Constants.testOver, decide_eq_true_iff]) hQ,
    add_div, ← sub_sub]
  exact sub_le_sub structured uniform

end ReedSolomon

end PermutedCodes
