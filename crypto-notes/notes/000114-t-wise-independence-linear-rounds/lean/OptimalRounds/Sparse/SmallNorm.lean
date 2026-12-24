import OptimalRounds.General.NormToPointwise
import OptimalRounds.Sparse.Asymptotics
import OptimalRounds.Sparse.ThreeRounds
import OptimalRounds.Sparse.Trails
import OptimalRounds.Sparse.TwoLargeSets

/-!
# Exponentially small norm after logarithmically many rounds (Proposition 12.8)

Three rounds at each end leave only slow biases. Between two slow biases, the `O(log m)` rounds in the middle have an
exponentially small norm, because their differential probabilities and linear potentials are that small.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Filter Finset Function AESIndependence
open scoped RealInnerProductSpace

/-! ## One block of rounds -/

section
variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b t r d : ℕ} {R : Perm (State Pos b)} {A ε η : ℝ}

/-- If `f` is a bias, then its slow parts may be taken to be biases too: project them onto `𝓗₀`. -/
theorem ThreeRoundsLeaveSlow.of_bias (h : ThreeRoundsLeaveSlow R t d A ε) (ht : t ≤ Fintype.card (State Pos b))
    {f : TupleSpace (State Pos b) t} (hf : f ∈ biases _ t) :
    Decomposes (fun v => v ∈ biases _ t ∧ Slow d v) (A * ‖f‖) (ε * ‖f‖) (cipherOp t R 3 f) := by
  classical
  let project : TupleSpace (State Pos b) t →ₗ[ℝ] TupleSpace (State Pos b) t :=
    { toFun v := bias (restrict Injective v)
      map_add' u v := by simp only [bias, map_add, PiLp.add_apply, sum_add_distrib, add_smul, add_sub_add_comm]
      map_smul' c v := by
        simp only [bias, map_smul, PiLp.smul_apply, smul_eq_mul, ← mul_sum, smul_sub, mul_smul, RingHom.id_apply] }
  have distinct (v : TupleSpace (State Pos b) t) (x) (hx : ¬Injective x) : restrict Injective v x = 0 := by
    rw [restrict_apply, ite_eq_right hx]
  have fixed {v} (hv : v ∈ biases (State Pos b) t) : project v = v := by
    show bias (restrict Injective v) = v
    rw [restrict_eq_self hv.1, bias, hv.2, zero_smul, sub_zero]
  rw [← fixed (cipherOp_mem_biases R 3 hf)]
  refine (h f).map_contraction project
    (fun v => (norm_bias_le ht (distinct v)).trans ((isProjection_restrict _).norm_le v))
    fun v ⟨K, few, forgets⟩ => ⟨bias_mem ht (distinct v), K, few, fun x y hx hy same => ?_⟩
  have injective {x : Fin t → State Pos b} (hx : DistinctOn K x) : Injective x :=
    fun j j' same => hx j j' fun i _ => congrFun same i
  show restrict Injective v x - _ * uniformTuple _ t x = restrict Injective v y - _ * uniformTuple _ t y
  rw [restrict_apply _ v x, restrict_apply _ v y]
  simp only [uniformTuple_apply, injective hx, injective hy, forgets x y hx hy same]

/-- Put three rounds at each end of `r` rounds that have norm `η` between slow biases. -/
theorem shrinksBias_of_slow (ends : BothWays R fun R => ThreeRoundsLeaveSlow R t d A ε)
    (ht : t ≤ Fintype.card (State Pos b)) (hη : 0 ≤ η) (hε : 0 ≤ ε) (ε_le : ε ≤ 1)
    (middle : ∀ f g, f ∈ biases _ t ∧ Slow d f → g ∈ biases _ t ∧ Slow d g → ⟪g, cipherOp t R r f⟫ ≤ η * ‖g‖ * ‖f‖) :
    ShrinksBias (iterated R (3 + r + 3)) t (η * A ^ 2 + 3 * ε) := by
  refine (shrinksBias_iterated_iff _ _).2 fun f hf => ?_
  have hg := cipherOp_mem_biases R (3 + r + 3) hf
  have square : ‖cipherOp t R (3 + r + 3) f‖ ^ 2 =
      ⟪cipherOp t R⁻¹ 3 (cipherOp t R (3 + r + 3) f), cipherOp t R r (cipherOp t R 3 f)⟫ := by
    rw [inner_cipherOp, inv_inv, ← cipherOp_add R 3 r, ← cipherOp_add, real_inner_self_eq_norm_sq]
  generalize cipherOp t R (3 + r + 3) f = g at hg square
  have bound : ‖g‖ ^ 2 ≤ (η * A ^ 2 + 3 * ε) * ‖f‖ * ‖g‖ :=
    calc ‖g‖ ^ 2
      _ ≤ _ := square.trans_le ((ends.forward.of_bias ht hf).inner_contraction_le (ends.backward.of_bias ht hg)
        (cipherOp t R r) (norm_cipherOp_le R r) hη middle)
      _ ≤ η * (A * ‖g‖) * (A * ‖f‖) + ε * ‖g‖ * ‖f‖ + (‖g‖ + 1 * ‖g‖) * (ε * ‖f‖) := by
        gcongr <;> exact norm_cipherOp_le _ _ _
      _ = _ := by ring
  obtain zero | pos := (norm_nonneg g).eq_or_lt
  · rw [← zero]
    positivity
  · exact le_of_mul_le_mul_right (by rwa [← sq]) pos

end

/-! ## The constants -/

theorem card_state (m a b : ℕ) : Fintype.card (State (Fin m × Fin a) b) = 2 ^ (m * a * b) := by
  simp [← pow_mul, mul_comm]

theorem two_pow_le_card_state {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    2 ^ m ≤ Fintype.card (State (Fin m × Fin a) b) := by
  rw [card_state, mul_assoc]
  exact Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (Nat.mul_pos ha hb))

/-- **Proposition 12.8.** If the column graph is sparse and expands, then `O(log m)` rounds have norm at most `2⁻ᵐ`. -/
theorem small_norm {a b Γ : ℕ} (ha : 4 ≤ a) (hb : 3 ≤ b) (hΓ : 0 < Γ) :
    ∀ᶠ D in atTop, ∀ κ, ∃ C, ForLarge fun m t => ∀ σ : Design m a b,
      σ.graph.LocalSparsity Γ → σ.graph.EdgeExpansion (a ^ 3 * D) κ →
        ShrinksBias (iterated σ.round (C * Nat.log 2 m)) t ((1 / 2) ^ m) := by
  obtain ⟨z, C, z_pos, z_lt, trails⟩ := medp_and_melp ha hb hΓ
  obtain ⟨y, y_pos, rfl⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 2 = z := ⟨√z, Real.sqrt_pos.2 z_pos, Real.sq_sqrt z_pos.le⟩
  -- There are four losses: `t`, the masks on `m / D` words, and the terms at each end. Each is kept below `w ^ m`.
  obtain ⟨w, one_lt, gain⟩ := exists_pow_mul_lt_one y_pos (by nlinarith) (k := 4) (by omega)
  have w_pos : 0 < w := one_pos.trans one_lt
  filter_upwards [eventually_gt_atTop 0, eventually_pow_div_le one_lt (sq_nonneg ((2 : ℝ) ^ b))] with D D_pos masks κ
  obtain ⟨τ, τ_pos, τ_lt, ends⟩ := three_rounds ha hb D_pos Γ κ one_lt
  -- One block has norm `θ ^ m`, and `k` blocks have norm `2⁻ᵐ`.
  obtain ⟨θ, θ_gt, θ_lt⟩ := _root_.exists_between (max_lt gain τ_lt)
  rw [max_lt_iff] at θ_gt
  have θ_pos : 0 < θ := τ_pos.trans θ_gt.2
  obtain ⟨k, halves⟩ := exists_pow_lt_of_lt_one one_half_pos θ_lt
  refine ⟨(C + 6) * k, min 2 w, lt_min one_lt_two one_lt, ?_⟩
  filter_upwards [trails, ends, eventually_ge_atTop 2, eventually_mul_pow_le (by positivity) θ_gt.1 48,
    eventually_mul_pow_le τ_pos θ_gt.2 6] with m trails ends two_le main_small error_small t t_pos ht σ sparse expands
  have t_le : t ≤ 2 ^ m := by exact_mod_cast ht.trans (pow_le_pow_left₀ (by positivity) (min_le_left 2 w) m)
  replace ht := ht.trans (pow_le_pow_left₀ (by positivity) (min_le_right 2 w) m)
  have large := two_pow_le_card_state (a := a) (b := b) (by omega) (by omega) m
  have : Nontrivial (State (Fin m × Fin a) b) :=
    Fintype.one_lt_card_iff_nontrivial.1 ((Nat.one_lt_two_pow (by omega)).trans_le large)
  have resists := trails σ sparse _ le_rfl
  have few_masks := masks m
  rw [pow_right_comm] at resists few_masks
  have block := shrinksBias_of_slow (ends σ sparse expands t t_le) (t_le.trans large) (by positivity) (by positivity)
    (pow_le_one₀ τ_pos.le τ_lt.le) (η := 24 * (t * (((2 ^ b) ^ (m / D)) ^ 2 * y ^ m))) fun f g =>
      two_large_sets t_pos (pow_nonneg y_pos.le m) (resists.mono fun _ => And.left) resists.forward.2
  have small : 24 * (t * (((2 ^ b) ^ (m / D)) ^ 2 * y ^ m)) * (w ^ m) ^ 2 + 3 * τ ^ m ≤ θ ^ m :=
    calc _ ≤ 24 * (w ^ m * (w ^ m * y ^ m)) * (w ^ m) ^ 2 + 3 * τ ^ m := by gcongr
      _ = 24 * (w ^ 4 * y) ^ m + 3 * τ ^ m := by ring
      _ ≤ θ ^ m := by linarith
  have enough : (3 + C * Nat.log 2 m + 3) * k ≤ (C + 6) * k * Nat.log 2 m := by
    have := Nat.log_pos one_lt_two two_le
    rw [mul_right_comm, add_mul C]
    exact Nat.mul_le_mul_right k (by omega)
  refine shrinksBias_mono (shrinksBias_repeat (shrinksBias_mono block small) (by positivity) enough) ?_
  rw [pow_right_comm]
  gcongr

end OptimalRounds.Sparse
