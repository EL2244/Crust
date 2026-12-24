import OptimalRounds.LowMC.OnePart
import OptimalRounds.LowMC.QuadraticGates

/-!
# The norm of one round (Proposition 10.7)

Split the block into two halves `x` and `y`, so that the S-box layer is `S_x S_y`. Between two biases that the affine
layers fix, let `S_y` act forwards on the first and `S_x` backwards on the second. Each is then still fixed by the
affine maps of the other half, so each may be averaged over the affine maps of its own. That shrinks it by `β` for every
S-box of the half (`one_part`), as all but a tiny share of a bias is visible to quadratic functions
(`quadratic_gates_destroy`).
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset AESIndependence
open Subgroup (normalizer)
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Step 5.** The two halves meet. -/
theorem inner_le_halves {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : OrthRep (Pair ι) E) {X Y : Finset ι}
    (apart : Disjoint X Y) {Sx Sy : Pair ι} (hx : ActsOn X Sx) (hy : ActsOn Y Sy) {f f' : E}
    (hf : ρ.Fixed (affinePairs ι) f) (hf' : ρ.Fixed (affinePairs ι) f') :
    ⟪f', ρ (Sx * Sy) f⟫ ≤ ‖ρ.avg (affineOn X) (ρ Sx⁻¹ f')‖ * ‖ρ.avg (affineOn Y) (ρ Sy f)‖ := by
  have left : ρ.Fixed (affineOn Y) (ρ Sx⁻¹ f') := hf'.map fun η hη => by
    rw [inv_inv, hx.commute hη.2 apart, mul_inv_cancel_right]
    exact hη.1
  have right : ρ.Fixed (affineOn X) (ρ Sy f) := hf.map fun η hη => by
    rw [mul_assoc, ActsOn.commute hη.2 hy apart, inv_mul_cancel_left]
    exact hη.1
  have both : ρ.Fixed (affineOn X) (ρ.avg (affineOn Y) (ρ Sy f)) :=
    right.avg (le_normalizer_of_commute fun _ hη _ hγ => ActsOn.commute hη.2 hγ.2 apart.symm)
  refine le_of_eq_of_le ?_ (real_inner_le_norm _ _)
  rw [both.inner_avg, ← (ρ.isProjection _).isSymmetric, left.avg_eq, ρ.mul_apply, ρ.inner_map_right]

variable (L : LowMC)

/-- The part `y` has about half of the bits, and about half of the identity part. -/
structure IsHalf (y : Part L.g L.rest) : Prop where
  large : L.n ≤ 2 * #y.bits + 3
  small : 2 * #y.bits ≤ L.n + 3
  plain : L.rest / 2 ≤ #y.plain

theorem exists_halves : ∃ y : Part L.g L.rest, L.IsHalf y ∧ L.IsHalf y.other ∧
    (#y.other.boxes = #y.boxes ∨ #y.other.boxes = #y.boxes + 1) := by
  obtain ⟨boxes, -, hb⟩ := exists_subset_card_eq (s := (univ : Finset (Fin L.g))) (n := L.g / 2) (by simp; omega)
  obtain ⟨plain, -, hp⟩ :=
    exists_subset_card_eq (s := (univ : Finset (Fin L.rest))) (n := L.rest - L.rest / 2) (by simp)
  refine ⟨⟨boxes, plain⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [Part.card_bits, Part.other, card_compl, Fintype.card_fin, n] <;> omega

/-- Random rows for the S-box inputs of a half are independent with probability at least `1 / c₀`. -/
theorem IsHalf.price {L : LowMC} {y : Part L.g L.rest} (half : L.IsHalf y) (large : 10 ≤ #y.bits) :
    1 ≤ L.c₀ * independentFraction 2 #y.bits (3 * #y.boxes) := by
  unfold c₀
  split_ifs with short
  · exact one_le_mul_independentFraction large (by simp [y.card_bits])
  have dependent := one_sub_independentFraction_le_div le_rfl #y.bits (3 * #y.boxes)
  have spare : (2 : ℝ) ^ (3 * #y.boxes) / 2 ^ #y.bits ≤ 1 / 2 ^ (L.rest / 2) := by
    rw [y.card_bits, pow_add, ← div_div, div_self (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two half.plain)
  have below : (1 / 2 ^ (L.rest / 2) : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  rw [one_div_mul_eq_div, one_le_div (by linarith)]
  linarith

theorem half_pow_le {n m : ℕ} (h : n ≤ 2 * m + 3) : (1 / 2 : ℝ) ^ m ≤ 2.83 * 2 ^ (-n / 2 : ℝ) := by
  have square : ((2 : ℝ) ^ (-n / 2 : ℝ)) ^ 2 = (1 / 2) ^ n := by
    rw [sq, ← Real.rpow_add two_pos, add_halves, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
  have powers : (1 / 2 : ℝ) ^ (2 * m + 3) ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [pow_add, pow_mul'] at powers
  rw [mul_pow, square]
  linarith [sq_nonneg ((1 / 2 : ℝ) ^ m)]

/-- Steps 1 to 4 for one half, with the error in terms of `n`. -/
theorem IsHalf.sq_norm_le {L : LowMC} {y : Part L.g L.rest} (half : L.IsHalf y) (hn : 24 ≤ L.n) (π : Perm (Word 3))
    (ρ : OrthRep (Pair L.Bit) E) {f : E} (fixed : ρ.Fixed (affinePairs L.Bit) f)
    (bias : ρ.avg (evenPairs L.Bit) f = 0) :
    ‖ρ.avg (affineOn y.bits) (ρ (y.layer π) f)‖ ^ 2 ≤
      ((L.c₀ * passRate π ^ #y.boxes) ^ 2 + (11.5 * L.n + 263) * 2 ^ (-L.n / 2 : ℝ)) * ‖f‖ ^ 2 := by
  obtain ⟨large, small, -⟩ := id half
  have sizes : #y.bits + #y.bitsᶜ = L.n := by rw [card_add_card_compl]; simp [n, mul_comm]
  have price := half.price (by omega)
  have nonneg : 0 ≤ L.c₀ := by nlinarith [independentFraction_nonneg (n := #y.bits) (k := 3 * #y.boxes) le_rfl]
  have rare := quadratic_gates_destroy (Y := y.bits) ρ (by omega) (card_pos.1 (by omega)) fixed bias
  refine (y.one_part π ρ (by omega) price nonneg fixed rare).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have own := half_pow_le large
  have others := half_pow_le (show L.n ≤ 2 * #y.bitsᶜ + 3 by omega)
  have size : (2 * #y.bits : ℝ) ≤ L.n + 3 := by exact_mod_cast small
  have positive : (0 : ℝ) ≤ 2 ^ (-L.n / 2 : ℝ) := by positivity
  linarith [mul_le_mul size own (by positivity) (by positivity), mul_nonneg (Nat.cast_nonneg L.n) positive]

/-- **Proposition 10.7.** `‖P S P - P_G‖ ≤ τ` in every representation of the pairs of permutations. -/
theorem one_round (L : LowMC) (hn : 24 ≤ L.n) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : OrthRep (Pair L.Bit) E) {f f' : E} (hf : ρ.Fixed (affinePairs L.Bit) f) (hf' : ρ.Fixed (affinePairs L.Bit) f')
    (bias : ρ.avg (evenPairs L.Bit) f = 0) (bias' : ρ.avg (evenPairs L.Bit) f' = 0) :
    ⟪f', ρ (L.sboxPerm, L.sboxPerm) f⟫ ≤ L.τ * (‖f'‖ * ‖f‖) := by
  obtain ⟨y, halfY, halfX, boxes⟩ := L.exists_halves
  have meet := inner_le_halves ρ (y.bits_other ▸ disjoint_compl_left) (y.other.actsOn_layer L.sbox)
    (y.actsOn_layer L.sbox) hf hf'
  have forwards := halfY.sq_norm_le hn L.sbox ρ hf bias
  have backwards := halfX.sq_norm_le hn L.sbox⁻¹ ρ hf' bias'
  rw [y.other_layer_mul_layer] at meet
  rw [map_inv, passRate_inv] at backwards
  rw [show passRate L.sbox = L.β from rfl] at forwards backwards
  set e : ℝ := (11.5 * L.n + 263) * 2 ^ (-L.n / 2 : ℝ) with he
  set φ := L.c₀ * L.β ^ #y.boxes
  set φ' := L.c₀ * L.β ^ #y.other.boxes
  -- The two main terms differ by a factor of at most `β`, and their product is that of `τ`.
  have close : φ ^ 2 + φ' ^ 2 ≤ 3.26 * (φ * φ') := by
    obtain same | next : φ' = φ ∨ φ' = φ * L.β :=
      boxes.imp (by simp only [φ, φ', ·]) (by simp only [φ, φ', ·, pow_succ, mul_assoc])
    · rw [same]; linarith [sq_nonneg φ]
    · have ratio : 1 + L.β ^ 2 ≤ 3.26 * L.β := by nlinarith [L.le_β, L.β_le]
      rw [next]; linarith [mul_le_mul_of_nonneg_left ratio (sq_nonneg φ)]
  have total : φ * φ' + 1.63 * e ≤ L.τ := by
    have all : L.β ^ L.g = L.β ^ #y.boxes * L.β ^ #y.other.boxes := by rw [← pow_add]; simp
    have positive : (0 : ℝ) ≤ 2 ^ (-L.n / 2 : ℝ) := by positivity
    simp only [τ, all, he, φ, φ']
    linarith [mul_nonneg (Nat.cast_nonneg L.n) positive]
  have nonneg : 0 ≤ e := by positivity
  clear_value e φ φ'
  have product : (φ' ^ 2 + e) * (φ ^ 2 + e) ≤ L.τ ^ 2 :=
    le_trans (by linarith [mul_le_mul_of_nonneg_left close nonneg, sq_nonneg e])
      (pow_le_pow_left₀ (by linarith [sq_nonneg φ, sq_nonneg φ']) total 2)
  refine meet.trans (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg L.τ_pos.le (by positivity)) ?_)
  linarith [mul_le_mul backwards forwards (sq_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right product (sq_nonneg (‖f'‖ * ‖f‖))]

/-- The same as a bound on lengths: an S-box layer and an affine layer shrink a bias that `Γ` fixes by the factor
`τ`. -/
theorem norm_one_round (L : LowMC) (hn : 24 ≤ L.n) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : OrthRep (Pair L.Bit) E) {f : E} (hf : ρ.Fixed (affinePairs L.Bit) f) (bias : ρ.avg (evenPairs L.Bit) f = 0) :
    ‖ρ.avg (affinePairs L.Bit) (ρ (L.sboxPerm, L.sboxPerm) f)‖ ≤ L.τ * ‖f‖ := by
  have normal (X : Subgroup (Pair L.Bit)) : X ≤ normalizer (evenPairs L.Bit) := Subgroup.le_normalizer_of_normal
  have bound := L.one_round hn ρ hf (ρ.fixed_avg _ (ρ (L.sboxPerm, L.sboxPerm) f)) bias <| by
    rw [ρ.avg_comm (normal _), ρ.avg_map_comm (normal ⊤ trivial), bias, map_zero, map_zero]
  rw [real_inner_comm, (ρ.isProjection _).inner_self] at bound
  exact le_of_sq_le_mul (mul_nonneg L.τ_pos.le (norm_nonneg f)) (by linarith)

end OptimalRounds.LowMC
