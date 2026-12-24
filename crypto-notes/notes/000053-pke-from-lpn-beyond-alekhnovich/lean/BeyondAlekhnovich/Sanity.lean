import BeyondAlekhnovich.Scheme.Correct
import BeyondAlekhnovich.UniformNoise.Compress
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Sanity
import Shared.Cryptography.PublicKey.Notions
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.RankNormalForm
import Shared.Probability.RandomLinear

/-!
# The definitions mean what they should

That `HidesSecret` can fail is `one_arm_hides_nothing`, in `Scheme/OneArm.lean`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-! ## The assumption -/

/-- The assumption is Definition 1.1 word for word. -/
theorem lpn_iff (δ : ℝ) : LPN δ ↔ ∀ b : ℕ, Polynomially fun k => (lpn k (k ^ b) ((k : ℝ) ^ (-δ))).DecisionHard :=
  decisionLPN_polynomially_iff

/-- It is equivalent to the hardness of solving the equations, that is, of finding the secret. -/
theorem lpn_iff_search {δ : ℝ} (pos : 0 < δ) : LPN δ ↔ SearchLPN Polynomially fun k => (k : ℝ) ^ (-δ) := by
  refine ⟨fun h => DecisionLPN.search h (c := 1) ?_, SearchLPN.decision⟩
  filter_upwards [eventually_ge_atTop 4, (by growth : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-δ) ≤ 1 / 4)] with k four small
  have : (1 : ℝ) / k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast four)
  rw [pow_one]
  exact ⟨by positivity, by linarith⟩

/-- It gets weaker as `δ` falls. -/
theorem lpn_weakens {δ δ' : ℝ} (pos : 0 < δ') (le : δ' ≤ δ) (h : LPN δ) : LPN δ' := by
  refine DecisionLPN.more_noise h ?_
  filter_upwards [eventually_ge_atTop 1, (by growth : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-δ') ≤ 1 / 2)] with k one half
  exact ⟨Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) (neg_le_neg le), half⟩

/-- The notion of hardness can be met: it holds at the noise rate `1 / 2`. -/
theorem lpn_at_one_half : DecisionLPN Polynomially fun _ => 1 / 2 :=
  decisionLPN_polynomially_iff.2 fun _ _ => .of_forall fun _ => Indist.mono lpn_half le_rfl (by positivity)

/-- It fails for `δ ≥ 1`: then `2 k` samples are free of errors with constant probability, and Gaussian elimination
finds the secret. So Theorem 1.2 has content for `0 < δ < 1` only. -/
theorem not_lpn_of_one_le {δ : ℝ} (le : 1 ≤ δ) : ¬LPN δ := fun h => by
  have rate (k : ℕ) : (k : ℝ) ^ (-1 : ℝ) = 1 / k := by rw [Real.rpow_neg_one, one_div]
  have search := (lpn_iff_search one_pos).1 (lpn_weakens one_pos le h)
  obtain ⟨j, hard, large⟩ :=
    ((((tendsto_id.const_mul_atTop' two_pos).eventually (search 7))).and (eventually_ge_atTop 16)).exists
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * j := ⟨_, rfl⟩
  replace hard : ∀ m ≤ k ^ 7, (lpn k m (1 / k)).SearchHard (k ^ 7) (1 / (k ^ 7 : ℕ)) := by
    subst hk
    simpa only [id, rate] using hard
  have hk' : (32 : ℝ) ≤ k := by exact_mod_cast (by omega : 32 ≤ k)
  have size : 21 * (2 * k) ^ 5 + 2 * k * (2 * k) ≤ k ^ 7 := by
    have : 32 * 32 ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have := Nat.mul_le_mul_left (k ^ 5) ‹32 * 32 ≤ k ^ 2›
    rw [← pow_add] at this
    nlinarith
  have rare : (1 : ℝ) / k ≤ 1 := by rw [div_le_one] <;> linarith
  have clean : 1 / 16 ≤ (bernoulliBits (Fin (2 * k)) (1 / k)).mass 0 := by
    have half : (1 : ℝ) / 2 ≤ (1 - 1 / k) ^ j := by
      have := one_add_mul_le_pow (a := -(1 / k : ℝ)) (by linarith) j
      have e : (j : ℝ) * (1 / k) = 1 / 2 := by
        have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        rw [hk]; push_cast; field_simp
      rw [mul_neg, e, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
      linarith
    rw [mass_bernoulli (by positivity) rare]
    simp only [Pi.zero_apply, zero_ne_one, ite_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show 2 * k = j * 4 by omega, pow_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) half 4)
  have none : bernoulliBits (Fin (2 * k)) 0 = .pure 0 := by
    rw [bernoulliBits, bernoulliBit, coin_zero]
    exact Law.pi_pure _
  have noiseless := lpn_without_noise (k := k) (m := 2 * k) (ε := 16 * (1 / (k ^ 7 : ℕ))) (fun A hA =>
    (hard (2 * k) ((Nat.le_mul_of_pos_left _ (by omega)).trans ((Nat.le_add_left ..).trans size))).of_error_le
      (χ := bernoulliBits _ 0) (C := 16) (by norm_num) (fun E => by
      classical
      rw [none, Law.pr_pure]
      split_ifs with zero
      · linarith [show _ ≤ (lpn k (2 * k) (1 / k)).error.pr E from clean.trans (Law.mass_le_pr _ zero)]
      · exact mul_nonneg (by norm_num) (Law.pr_nonneg _ _)) A (hA.mono size)) (by omega)
  have few : (2 : ℝ) ^ k / 2 ^ (2 * k) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have small : (1 : ℝ) / (k ^ 7 : ℕ) ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 32 ≤ k).trans (Nat.le_self_pow (by omega) k))
  linarith

/-! ## Border noise -/

/-- Border noise is exactly what vanishes outside the border after a change of basis on each side. -/
theorem isBorderNoise_iff {J N u v : ℕ} {E : Fin J → Mat N} : IsBorderNoise u v E ↔
    ∃ A B : (Mat N)ˣ, ∀ j (x y : Fin N), u ≤ x.val → v ≤ y.val → (A.val * E j * B.val) x y = 0 := by
  constructor
  · rintro ⟨P₁, P₂, h⟩
    obtain ⟨A, A', hA⟩ := Matrix.exists_rank_normal_form_fin (A := P₁) rfl
    obtain ⟨B', B, hB⟩ := Matrix.exists_rank_normal_form_fin (A := P₂) rfl
    refine ⟨A, B, fun j x y hx hy => ?_⟩
    have row (k : Fin u) : (A.val * P₁) x k = 0 := by
      have outside : ¬x.val < P₁.rank := by have := P₁.rank_le_width; omega
      rw [show A.val * P₁ = A.val * P₁ * A'.val * A'⁻¹.val by rw [Matrix.mul_assoc _ A'.val, A'.mul_inv, Matrix.mul_one], hA]
      simp [Matrix.mul_apply, outside]
    have column (k : Fin v) : (P₂ * B.val) k y = 0 := by
      have outside (l : Fin v) : ¬(l.val = y.val ∧ l.val < P₂.rank) := by omega
      rw [show P₂ * B.val = B'⁻¹.val * (B'.val * P₂ * B.val) by
        rw [Matrix.mul_assoc B'.val, ← Matrix.mul_assoc B'⁻¹.val, B'.inv_mul, Matrix.one_mul], hB]
      simp only [Matrix.mul_apply, Matrix.of_apply, outside, ite_false, mul_zero, Finset.sum_const_zero]
    obtain ⟨Q₁, Q₂, eq⟩ := h j
    have : A.val * E j * B.val = A.val * P₁ * (Q₁ * B.val) + A.val * Q₂ * (P₂ * B.val) := by
      simp only [eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [row, column, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · rintro ⟨A, B, h⟩
    -- The projection on the first `r` coordinates has inner dimension `r`.
    have project (r : ℕ) : ∃ (L : Matrix (Fin N) (Fin r) F2) (R : Matrix (Fin r) (Fin N) F2),
        L * R = Matrix.diagonal fun x => if x.val < r then 1 else 0 := by
      refine ⟨.of fun x k => if h : x.val < r then if k = ⟨x, h⟩ then 1 else 0 else 0,
        .of fun k y => if k.val = y.val then 1 else 0, Matrix.ext fun x y => ?_⟩
      by_cases inside : x.val < r <;>
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, inside, dite_true, dite_false, ite_mul, one_mul,
          zero_mul] <;> simp [Fin.val_inj]
    obtain ⟨L₁, R₁, h₁⟩ := project u
    obtain ⟨L₂, R₂, h₂⟩ := project v
    refine ⟨A⁻¹.val * L₁, R₂ * B⁻¹.val, fun j => ?_⟩
    have back : E j = A⁻¹.val * (A.val * E j * B.val) * B⁻¹.val := by
      simp only [← mul_assoc, Units.inv_mul, one_mul, Units.mul_inv_cancel_right]
    have zero := h j
    generalize A.val * E j * B.val = M at back zero
    obtain ⟨rest, arms⟩ : ∃ rest : Mat N, L₁ * R₁ * M + rest * (L₂ * R₂) = M := by
      refine ⟨.of fun x y => if x.val < u then 0 else M x y, Matrix.ext fun x y => ?_⟩
      rw [h₁, h₂, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      by_cases hx : x.val < u
      · simp [hx]
      by_cases hy : y.val < v
      · simp [hx, hy]
      · simp [zero x y (by omega) (by omega)]
    refine ⟨R₁ * M * B⁻¹.val, A⁻¹.val * rest * L₂, back.trans ?_⟩
    conv_lhs => rw [← arms]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- A uniform invertible matrix maps independent columns to nearly uniform ones. -/
theorem close_unit_mul {N u : ℕ} {D : Matrix (Fin N) (Fin u) F2} (h : D.rank = Fintype.card (Fin u)) :
    Close (2 ^ u / 2 ^ N) (law fun A : (Mat N)ˣ => A.val * D) (unif _) := by
  have invariant : unif (Matrix (Fin N) (Fin u) F2) =
      (unif (Matrix (Fin N) (Fin u) F2)).bind fun P => law fun A : (Mat N)ˣ => A.val * P :=
    ((Law.bind_comm ..).trans ((Law.bind_congr _ fun A : (Mat N)ˣ => law_bijective
      (⟨fun P => A.val * P, fun P => A⁻¹.val * P, fun P => by simp [← Matrix.mul_assoc],
        fun P => by simp [← Matrix.mul_assoc]⟩ : Matrix (Fin N) (Fin u) F2 ≃ Matrix (Fin N) (Fin u) F2).bijective).trans
      (Law.bind_const ..))).symm
  rw [invariant, ← Law.bind_const (unif (Matrix (Fin N) (Fin u) F2)) (law fun A : (Mat N)ˣ => A.val * D)]
  refine (Close.of_bad _ (bad := fun P => P.rank ≠ Fintype.card (Fin u)) fun P good => ?_).mono
    (Matrix.pr_rank_ne_card_width_le.trans_eq (by simp))
  obtain ⟨G, rfl⟩ := Matrix.exists_eq_unit_mul_of_rank_eq_width h (not_not.1 good)
  exact ((law_congr fun A => by rw [Units.val_mul, Matrix.mul_assoc]).trans
    (law_comp (law_mul_right G) fun A : (Mat N)ˣ => A.val * D)).symm

theorem close_mul_unit {N v : ℕ} {D : Matrix (Fin v) (Fin N) F2} (h : D.rank = Fintype.card (Fin v)) :
    Close (2 ^ v / 2 ^ N) (law fun B : (Mat N)ˣ => D * B.val) (unif _) := by
  have invariant : unif (Matrix (Fin v) (Fin N) F2) =
      (unif (Matrix (Fin v) (Fin N) F2)).bind fun P => law fun B : (Mat N)ˣ => P * B.val :=
    ((Law.bind_comm ..).trans ((Law.bind_congr _ fun B : (Mat N)ˣ => law_bijective
      (⟨fun P => P * B.val, fun P => P * B⁻¹.val, fun P => by simp [Matrix.mul_assoc],
        fun P => by simp [Matrix.mul_assoc]⟩ : Matrix (Fin v) (Fin N) F2 ≃ Matrix (Fin v) (Fin N) F2).bijective).trans
      (Law.bind_const ..))).symm
  rw [invariant, ← Law.bind_const (unif (Matrix (Fin v) (Fin N) F2)) (law fun B : (Mat N)ˣ => D * B.val)]
  refine (Close.of_bad _ (bad := fun P => P.rank ≠ Fintype.card (Fin v)) fun P good => ?_).mono
    (Matrix.pr_rank_ne_card_height_le.trans_eq (by simp))
  obtain ⟨G, rfl⟩ := Matrix.exists_eq_mul_unit_of_rank_eq_height h (not_not.1 good)
  exact ((law_congr fun B => by rw [Units.val_mul, Matrix.mul_assoc]).trans
    (law_comp (law_mul_left G) fun B : (Mat N)ˣ => D * B.val)).symm

/-- The noise (2.3) is what Section 2.2 describes: fill the border with uniform bits, and hide it by a uniform change of
basis on each side. -/
theorem hidden_border_close {J N u v : ℕ} (hu : u ≤ N) (hv : v ≤ N) :
    Close (2 ^ u / 2 ^ N + 2 ^ v / 2 ^ N)
      (law fun (p : ((Mat N)ˣ × (Mat N)ˣ) × (Fin J → Mat N)) j =>
        p.1.1.val * (Matrix.of fun x y : Fin N => if x.val < u ∨ y.val < v then p.2 j x y else 0) * p.1.2.val)
      (uniformBorder J N u v) := by
  let L : Matrix (Fin N) (Fin u) F2 := (1 : Mat N).submatrix id (Fin.castLE hu)
  let R : Matrix (Fin v) (Fin N) F2 := (1 : Mat N).submatrix (Fin.castLE hv) id
  have rows (Q : Matrix (Fin u) (Fin N) F2) (x y : Fin N) : (L * Q) x y = if h : x.val < u then Q ⟨x, h⟩ y else 0 := by
    simp only [L, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, Fin.ext_iff, Fin.val_castLE]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨x, h⟩ (fun k _ ne => by rw [ite_eq_right fun e => ne (Fin.ext e.symm), zero_mul]) (by simp)]
      simp
    · exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega), zero_mul]
  have columns (Q : Matrix (Fin N) (Fin v) F2) (x y : Fin N) : (Q * R) x y = if h : y.val < v then Q x ⟨y, h⟩ else 0 := by
    simp only [R, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, Fin.ext_iff, Fin.val_castLE]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨y, h⟩ (fun k _ ne => by rw [ite_eq_right fun e => ne (Fin.ext e), mul_zero]) (by simp)]
      simp
    · exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega), mul_zero]
  let fill : (Fin J → Mat N) →ₗ[F2] Fin J → Mat N := F2.linearMap <| .mk'
    (fun M j => Matrix.of fun x y : Fin N => if x.val < u ∨ y.val < v then M j x y else 0)
    fun M M' => funext fun j => Matrix.ext fun x y => by
      simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
      split_ifs <;> simp
  have fill_apply (M j x y) : fill M j x y = if x.val < u ∨ y.val < v then M j x y else 0 := rfl
  have range : LinearMap.range fill = insideBorder J (L, R) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨M, rfl⟩
      refine ⟨(fun j => .of fun k y => M j (k.castLE hu) y,
        fun j => .of fun x k => if x.val < u then 0 else M j x (k.castLE hv)), funext fun j => Matrix.ext fun x y => ?_⟩
      rw [borderProduct_apply, Matrix.add_apply, rows, columns, fill_apply]
      by_cases hx : x.val < u <;> by_cases hy : y.val < v <;> simp [hx, hy]
    · rintro _ ⟨Q, rfl⟩
      refine ⟨borderProduct (L, R) Q, funext fun j => Matrix.ext fun x y => ?_⟩
      rw [fill_apply]
      split_ifs with h
      · rfl
      · rw [borderProduct_apply, Matrix.add_apply, rows, columns, dite_eq_right fun e => h (.inl e), dite_eq_right fun e => h (.inr e),
          add_zero]
  have hL : L.rank = Fintype.card (Fin u) := Matrix.rank_eq_card_width_iff_exists_left_inverse.2
    ⟨(1 : Mat N).submatrix (Fin.castLE hu) id, by
      rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.mul_one,
        Matrix.submatrix_one _ (Fin.castLE_injective hu)]⟩
  have hR : R.rank = Fintype.card (Fin v) := Matrix.rank_eq_card_height_iff_exists_right_inverse.2
    ⟨(1 : Mat N).submatrix id (Fin.castLE hv), by
      rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.mul_one,
        Matrix.submatrix_one _ (Fin.castLE_injective hv)]⟩
  have arms := (close_unit_mul hL).prod (close_mul_unit hR)
  rw [← law_pair, unif_prod_unif] at arms
  rw [uniformBorder_eq_bind, law_prod]
  refine (congrArg (Close _ · _) ?_).mp (arms.bind_left fun P => law fun Q : Filling J N u v => borderProduct P Q)
  rw [law_bind]
  refine Law.bind_congr _ fun A => ?_
  rw [← map_compress (M := (A.1.val, A.2.val)) ⟨⟨_, A.1.mul_inv⟩, _, A.2.inv_mul⟩ (L, R), ← range, ← law_eq_uniformCoset,
    law_map]
  exact law_congr fun M => by rw [add_zero]; rfl

/-! ## Hiding a secret -/

section
variable {V : Type} [AddCommGroup V] [Module F2 V] [Fintype V] {K : ℕ}

/-- Condition (2.2) can be met: uniform noise hides everything. -/
theorem hidesSecret_unif [Bits V] (S : ℕ) : HidesSecret (unif V) K S 0 := by
  refine Indist.of_eq ?_
  rw [unif_prod]
  exact Law.bind_congr _ fun T => (Law.bind_congr _ fun s => law_comp (law_add_left (combine T s)) (Prod.mk T)).trans
    (Law.bind_const ..)

/-- Noise that is made from few coins leaves an instance far from uniform, so that hiding is a claim about
computation. -/
theorem instance_far {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → V) :
    1 - 2 ^ K * Fintype.card Ω / Fintype.card V ≤
      statDist ((unif (Fin K → V)).bind fun T => (unif (Str K)).bind fun s => (law X).map fun E => (T, combine T s + E))
        (unif _) := by
  let near (p : (Fin K → V) × V) := ∃ q : Str K × Ω, p.2 = combine p.1 q.1 + X q.2
  have ideal : (unif _).pr near ≤ 2 ^ K * Fintype.card Ω / Fintype.card V := by
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun T => (Law.pr_exists_le_card_mul_const _
      (E := fun (q : Str K × Ω) Y => Y = combine T q.1 + X q.2) fun q => (pr_unif_eq _).le).trans_eq ?_
    simp [div_eq_mul_inv]
  have real : ((unif (Fin K → V)).bind fun T => (unif (Str K)).bind fun s =>
      (law X).map fun E => (T, combine T s + E)).pr near = 1 := by
    refine Law.pr_eq_one_iff.2 fun p hp => ?_
    simp only [Law.mem_support_bind, Law.mem_support_map, mem_support_law] at hp
    obtain ⟨T, -, s, -, _, ⟨ω, rfl⟩, rfl⟩ := hp
    exact ⟨(s, ω), rfl⟩
  linarith [(close_statDist ((unif (Fin K → V)).bind fun T => (unif (Str K)).bind fun s =>
    (law X).map fun E => (T, combine T s + E)) (unif _)).pr_le near]

end

theorem card_matrix (a b : ℕ) : Fintype.card (Matrix (Fin a) (Fin b) F2) = 2 ^ (b * a) :=
  (Fintype.card_congr (Matrix.of (m := Fin a) (n := Fin b) (α := F2)).symm).trans (by simp [pow_mul])

/-- This applies to uniform border noise. In Theorem 7.1(a) the first exponent is about `N³ / 16`, and the second is
about `N³`. -/
theorem border_instance_far (J N u v K : ℕ) :
    1 - 2 ^ (K + (J + 1) * N * (u + v)) / 2 ^ (J * N * N) ≤
      statDist ((unif (Fin K → Fin J → Mat N)).bind fun T => (unif (Str K)).bind fun s =>
        (uniformBorder J N u v).map fun E => (T, combine T s + E)) (unif _) := by
  rw [uniformBorder_eq_law]
  refine le_of_eq_of_le ?_ (instance_far _)
  simp only [Fintype.card_prod, Fintype.card_fun, card_matrix, Fintype.card_fin]
  push_cast
  ring

/-- It applies to MinRank as well. For `x < 2` and `y < 1` the first exponent is `o(N²)`. -/
theorem minRank_instance_far (N r K : ℕ) :
    1 - 2 ^ (K + 2 * N * r) / 2 ^ (N * N) ≤
      statDist ((unif (Fin K → Mat N)).bind fun T => (unif (Str K)).bind fun s =>
        (uniformLowRank N r).map fun E => (T, combine T s + E)) (unif _) := by
  rw [show uniformLowRank N r = law fun p : Matrix (Fin N) (Fin r) F2 × Matrix (Fin r) (Fin N) F2 => p.1 * p.2 from
    (law_prod fun p : Matrix (Fin N) (Fin r) F2 × Matrix (Fin r) (Fin N) F2 => p.1 * p.2).symm]
  refine le_of_eq_of_le ?_ (instance_far _)
  simp only [Fintype.card_prod, card_matrix]
  push_cast
  ring

/-- With uniform noise in place of border noise, a ciphertext does not depend on the message, and one of the two
messages is decrypted wrongly at least half of the time. -/
theorem unif_noise_incorrect {J N : ℕ} {δ : ℝ} (h : (scheme J N (unif _)).Correct δ) : 1 / 2 ≤ δ := by
  have blind (T) (μ : F2) : (scheme J N (unif _)).enc T μ = unif _ :=
    (Law.bind_congr _ fun z => law_bijective (Equiv.bijective ((Equiv.addLeft fun i => combine (T i) z).trans
      (Equiv.addRight fun i => if i = 0 then μ • (1 : Mat N) else 0)))).trans (Law.bind_const ..)
  have both (k) : 1 ≤ (scheme J N (unif _)).error k 0 + (scheme J N (unif _)).error k 1 := by
    simp only [Encryption.error, blind]
    refine le_of_eq_of_le (Law.pr_eq_one_iff.2 fun _ _ => trivial).symm (Law.pr_le_add _ fun C _ => ?_)
    by_contra none
    push Not at none
    exact zero_ne_one (Option.some.inj (none.1.symm.trans none.2))
  have := (Law.const_le_ex _ both).trans_eq (Law.ex_add (scheme J N (unif _)).gen ..)
  linarith [h 0, h 1]

/-! ## MinRank -/

/-- If `K + 2 N r` is well below `N²`, an instance of MinRank almost surely has no solution but the planted one. So
`SecretIsHardToFind` does not hold merely because the secret is undetermined. -/
theorem pr_second_solution_le {K N r : ℕ} (s : Str K) (E : Mat N) :
    ((unif (Fin K → Mat N)).pr fun T => ∃ (s' : Str K) (L : Matrix (Fin N) (Fin r) F2) (R : Matrix (Fin r) (Fin N) F2),
      s' ≠ s ∧ combine T s' + L * R = combine T s + E) ≤ 2 ^ (K + 2 * N * r) / 2 ^ (N * N) := by
  have one (p : Str K × Matrix (Fin N) (Fin r) F2 × Matrix (Fin r) (Fin N) F2) :
      ((unif (Fin K → Mat N)).pr fun T => p.1 ≠ s ∧ combine T (p.1 - s) = E - p.2.1 * p.2.2) ≤ 1 / Fintype.card (Mat N) := by
    by_cases same : p.1 = s
    · exact (Law.pr_eq_zero _ fun _ h => h.1 same).le.trans (one_div_nonneg.2 (Nat.cast_nonneg _))
    · exact (Law.pr_mono _ fun _ => And.right).trans (pr_eq_of_unif (law_sum_smul (V := Mat N) (sub_ne_zero.2 same)) _).le
  refine (Law.pr_mono _ ?_).trans ((Law.pr_exists_le_card_mul_const _ one).trans_eq ?_)
  · rintro T ⟨s', L, R, ne, eq⟩
    refine ⟨(s', L, R), ne, ?_⟩
    simp only [combine, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_sub_iff_add_eq_add.2 (eq.trans (add_comm ..))
  · simp only [Fintype.card_prod, card_matrix, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    ring

/-- Hence it is as hard to find any combination that leaves a matrix of rank at most `r`, which is the usual search
problem. -/
theorem any_solution_hard_to_find {K N r S : ℕ} {ε : ℝ} (h : SecretIsHardToFind (uniformLowRank N r) K S ε)
    (A : (Fin K → Mat N) × Mat N → Str K) (hA : HasCirc A S) :
    (((unif (Fin K → Mat N)).bind fun T => (unif (Str K)).bind fun s => (uniformLowRank N r).map fun E =>
      (T, combine T s + E)).pr fun p => (p.2 - combine p.1 (A p)).rank ≤ r) ≤ ε + 2 ^ (K + 2 * N * r) / 2 ^ (N * N) := by
  let μ := (unif (Fin K → Mat N)).bind fun T => (unif (Str K)).bind fun s => (uniformLowRank N r).map fun E => (T, s, E)
  refine (μ.pr_le_add (E := fun ω => (combine ω.1 ω.2.1 + ω.2.2 - combine ω.1 (A (ω.1, combine ω.1 ω.2.1 + ω.2.2))).rank ≤ r)
    (F := fun ω => A (ω.1, combine ω.1 ω.2.1 + ω.2.2) = ω.2.1)
    (G := fun ω => ∃ (s' : Str K) (L : Matrix (Fin N) (Fin r) F2) (R : Matrix (Fin r) (Fin N) F2),
      s' ≠ ω.2.1 ∧ combine ω.1 s' + L * R = combine ω.1 ω.2.1 + ω.2.2) fun ω low => ?_).trans (add_le_add (h A hA) ?_)
  · obtain ⟨L, R, eq⟩ := Matrix.rank_le_iff_exists_mul.1 low
    exact (em _).imp_right fun ne => ⟨_, L, R, ne, by rw [← eq, add_sub_cancel]⟩
  · simp only [μ, Law.pr_bind, Law.pr_map]
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun s => (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun E => pr_second_solution_le s E)

/-- So for `x < 2` the search form of Theorem 7.1(b) covers the usual search problem. -/
theorem SearchMinRankFromLPN.any_solution (main : SearchMinRankFromLPN) {δ x y : ℝ} (pos : 0 < δ) (hard : LPN δ)
    (hx : 0 < x) (hx' : x < 2) (hy : 0 < y) (hy' : y < 1) (region : 2 < x + 2 * y) :
    Polynomially fun N S ε => ∀ A : (Fin ⌈(N : ℝ) ^ x⌉₊ → Mat N) × Mat N → Str ⌈(N : ℝ) ^ x⌉₊, HasCirc A S →
      (((unif _).bind fun T => (unif _).bind fun s => (uniformLowRank N ⌈(N : ℝ) ^ y⌉₊).map fun E =>
        (T, combine T s + E)).pr fun p => (p.2 - combine p.1 (A p)).rank ≤ ⌈(N : ℝ) ^ y⌉₊) ≤ ε := by
  have unique : Polynomially fun N _ ε => (2 : ℝ) ^ (⌈(N : ℝ) ^ x⌉₊ + 2 * N * ⌈(N : ℝ) ^ y⌉₊) / 2 ^ (N * N) ≤ ε := by
    refine Level.of_le_inv_two_pow (L := Polynomially) ?_
    filter_upwards [(by growth : ∀ᶠ N : ℕ in atTop, ⌈(N : ℝ) ^ x⌉₊ + 2 * N * ⌈(N : ℝ) ^ y⌉₊ + N ≤ N * N)] with N room
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two room
  refine ((main δ pos hard x y hx hy hy' region).and unique).of_reduces (.linear
    (Monotonic.and (fun _ _ _ _ _ => Unpredictable.mono) (monotonic_le _))
    (fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε) (.const 1) (.const 0) (.const 2)
    (.of_forall fun N S ε _ h A hA => (any_solution_hard_to_find h.1 A (hA.mono (by omega))).trans ?_))
  push_cast
  linarith [h.2]

/-! ## Encryption -/

/-- A scheme that sends its message in the clear is broken by a circuit with no gates. -/
theorem clear_text_insecure {ε : ℝ}
    (h : (⟨Law.pure ((), ()), fun _ μ => Law.pure μ, fun _ => some⟩ : Encryption Unit Unit F2 F2).CPA 0 ε) : 1 ≤ ε := by
  simpa [Encryption.view, Law.pr_pure] using h.hides 1 0 (·.2) IsProj.id.snd.hasCirc

/-- Theorem 1.2 gives the shared library's notion that public-key encryption exists. -/
theorem EncryptionFromLPN.encryptionExists (main : EncryptionFromLPN) {δ : ℝ} (pos : 0 < δ) (hard : LPN δ) :
    EncryptionExists Polynomially := by
  obtain ⟨p, s, c, E, fast, correct, secure⟩ := main δ pos hard
  exact ⟨p, s, c, E, fast, secure.imp (.of_forall fun n _ _ h =>
    ⟨fun μ => (correct n μ).trans (h.hides 0 0).nonneg, h.hides⟩)⟩

end BeyondAlekhnovich
