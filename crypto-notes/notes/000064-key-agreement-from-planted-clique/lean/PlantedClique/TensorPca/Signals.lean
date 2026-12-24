import PlantedClique.TensorPca.Protocol
import PlantedClique.Gaussians.Averages
import PlantedClique.Gaussians.Substitution

/-!
# Section 14.2. Signals and contractions

Two properties tie a signal to the contraction. By (Averaging), a product of inner products with a random signal has the
contraction as its mean. By (Cut), a signal shows in the contraction only if it is present at every node. The paper's
third property, (Parity), is in `OneRun/Parity`.

Both proofs rest on `prod_legs`. Each edge vector occurs at two nodes, so a product over the nodes is also a product
over the edges, and each edge contributes one simple factor. The paper's `M ^ (1/4)` is called `threshold m`.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Finset Function Matrix MeasureTheory

/-! ## The contraction, node by node and edge by edge -/

variable {k m : ℕ} (H : Network k) {x : H.Edge → Fin m → ℝ}

theorem threshold_sq_eq (m : ℕ) : threshold m ^ 2 = √m ^ 3 := by
  rw [threshold_eq, pow_right_comm, Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem sqrt_le_threshold (m : ℕ) [NeZero m] : √m ≤ threshold m := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (NeZero.pos m)) (by norm_num)

theorem threshold_pow_nodes (m : ℕ) : threshold m ^ k = √m ^ Fintype.card H.Edge := by
  rw [threshold_eq, ← pow_mul', ← H.card_edge, pow_mul', Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- The contraction has one term for each choice of an index on every edge. To normalize it is to divide each tensor by
the threshold. -/
theorem contraction_eq_sum (z : Fin k × Triple m → ℝ) :
    H.contraction z = ∑ i : H.Edge → Fin m, ∏ u, z (u, fun l => i (H.edge u l)) / threshold m := by
  simp only [H.contraction_eq, placementSum, ← threshold_pow_nodes, prod_div_distrib, Fin.prod_const, sum_div]

/-- The contraction is linear at every node. So that of the tensors `γ a + z` has one term for each set `U` of nodes
that take `a`. -/
theorem contraction_add (γ : Fin k → ℝ) (a z : Fin k × Triple m → ℝ) : (H.contraction fun q => γ q.1 * a q + z q)
    = ∑ U : Finset (Fin k), (∏ u ∈ U, γ u) * H.contraction fun q => if q.1 ∈ U then a q else z q := by
  simp only [contraction_eq_sum, mul_sum]
  refine (sum_congr rfl fun i _ => ?_).trans sum_comm
  simp only [add_div, prod_add, powerset_univ, ite_div, prod_ite, mul_div_assoc, prod_mul_distrib, mul_assoc,
    filter_not, filter_mem_eq_inter, univ_inter]

/-- A product over all legs, taken edge by edge. -/
theorem prod_legs (F : Fin k × Fin 3 → H.Edge → ℝ) :
    ∏ u, ∏ l, F (u, l) (H.edge u l) = ∏ e, F (H.leg (e, true)) e * F (H.leg (e, false)) e := by
  rw [← Fintype.prod_prod_type (fun q : Fin k × Fin 3 => F q (H.edge q.1 q.2)), ← H.leg_bijective.prod_comp,
    Fintype.prod_prod_type]
  simp only [H.edge_leg, Fintype.prod_bool]

/-! ## The values of a signal -/

/-- At a node, the inner product of two signals is the product of those of their three edge vectors. -/
theorem nodeTensor_dotProduct (x y : H.Edge → Fin m → ℝ) (u : Fin k) :
    nodeTensor H x u ⬝ᵥ nodeTensor H y u = ∏ l, x (H.edge u l) ⬝ᵥ y (H.edge u l) := by
  simp only [dotProduct, nodeTensor, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]

theorem l2Norm_nodeTensor (unit : ∀ e, l2Norm (x e) = 1) (u : Fin k) : l2Norm (nodeTensor H x u) = 1 :=
  l2Norm_eq_one_iff.2 ((nodeTensor_dotProduct H x x u).trans (by simp [dotProduct_self_eq_l2Norm_sq, unit]))

/-- `ψ` is a possible value of a signal of sign `b`. It has unit vectors on the edges, and on the nodes it has signs
whose product is `b`. -/
def IsSignal (b : ℝ) (ψ : Fin k → Triple m → ℝ) : Prop :=
  ∃ (σ : Fin k → Bool) (y : H.Edge → Fin m → ℝ),
    (∀ e, l2Norm (y e) = 1) ∧ b = ∏ u, sgn (σ u) ∧ ψ = fun u => sgn (σ u) • nodeTensor H y u

variable {H} in
theorem IsSignal.unit {b : ℝ} {ψ : Fin k → Triple m → ℝ} (h : IsSignal H b ψ) (u : Fin k) : l2Norm (ψ u) = 1 := by
  obtain ⟨σ, y, unit, -, rfl⟩ := h
  rw [l2Norm_real_smul, abs_sgn, l2Norm_nodeTensor H unit, mul_one]

variable {H} in
theorem IsSignal.abs_sign {b : ℝ} {ψ : Fin k → Triple m → ℝ} (h : IsSignal H b ψ) : |b| = 1 := by
  obtain ⟨σ, -, -, rfl, -⟩ := h
  simp [abs_prod]

variable [NeZero m]

theorem ae_edges : ∀ᵐ x ∂((sphere (Fin m)).iid H.Edge).toMeasure, ∀ e, l2Norm (x e) = 1 :=
  Random.ae_pi (E := fun _ x => l2Norm x = 1) fun _ => ae_sphere

theorem ae_signal : ∀ᵐ φ ∂(signal H m).toMeasure, ∀ u, l2Norm (φ u) = 1 :=
  Random.ae_map_of ((ae_edges H).mono fun _ => l2Norm_nodeTensor H) (hE := .forall fun _ => by fun_prop)

/-! ## Averaging -/

/-- The indices `i`, one on each leg, agree at the two ends of the edge `e`. -/
private abbrev AgreeOn (i : Fin k → Triple m) (e : H.Edge) : Prop :=
  uncurry i (H.leg (e, true)) = uncurry i (H.leg (e, false))

omit [NeZero m] in
/-- Take one entry of a signal at each node. To the mean of their product, each edge contributes one entry of the
covariance `Id / m` of its vector. -/
private theorem ex_entries (i : Fin k → Triple m) :
    ((signal H m).ex fun φ => ∏ u, φ u (i u)) = ∏ e, if AgreeOn H i e then 1 / (m : ℝ) else 0 := by
  let ends (e : H.Edge) (v : Fin m → ℝ) : ℝ := v (uncurry i (H.leg (e, true))) * v (uncurry i (H.leg (e, false)))
  have covariance (a b : Fin m) : ((sphere (Fin m)).ex fun v => v a * v b) = if a = b then 1 / (m : ℝ) else 0 := by
    simpa [Pi.single_apply, ite_div, eq_comm (a := b)] using
      ex_sphere_dotProduct_mul (Pi.single a 1) (Pi.single b (1 : ℝ))
  calc _ = ((sphere (Fin m)).iid H.Edge).ex fun x => ∏ e, ends e (x e) := by
        rw [signal, Random.ex_map _]
        exact Random.ex_congr _ fun x => prod_legs H fun q e => x e (uncurry i q)
    _ = ∏ e, (sphere (Fin m)).ex (ends e) := integral_fintype_prod_eq_prod ends
    _ = _ := prod_congr rfl fun e _ => covariance _ _

omit [NeZero m] in
/-- Indices on the legs that agree on every edge are indices on the edges. -/
private theorem sum_agreeing (c : ℝ) (z : Fin k → Triple m → ℝ) :
    ∑ i : Fin k → Triple m, (∏ e, if AgreeOn H i e then c else 0) * ∏ u, z u (i u)
      = c ^ Fintype.card H.Edge * placementSum H.edge z := by
  let onLegs (j : H.Edge → Fin m) (u : Fin k) : Triple m := fun l => j (H.edge u l)
  have injective : Injective onLegs := fun i j same =>
    funext fun e => by simpa [onLegs] using congrFun₂ same (H.leg (e, false)).1 (H.leg (e, false)).2
  have onto (i) (agree : ∀ e ∈ univ, AgreeOn H i e) : i ∈ Set.range onLegs := by
    refine ⟨fun e => uncurry i (H.leg (e, false)), uncurry_injective (funext (H.leg_bijective.2.forall.2 ?_))⟩
    rintro ⟨e, b⟩
    simp only [onLegs, uncurry, H.edge_leg]
    cases b
    exacts [rfl, (agree e (mem_univ _)).symm]
  rw [placementSum, mul_sum]
  refine (Fintype.sum_of_injective onLegs injective _ _ (fun i other => ?_) fun j => ?_).symm
  · rw [prod_ite_zero, ite_eq_right (mt (onto i) other), zero_mul]
  · simp [AgreeOn, onLegs, uncurry]

/-- **(Averaging).** Averaging over a signal turns a product of inner products into the contraction. -/
theorem ex_signal (z : Fin k → Triple m → ℝ) :
    ((signal H m).ex fun φ => ∏ u, threshold m * φ u ⬝ᵥ z u) = H.contraction fun q => z q.1 q.2 := by
  have expand (φ : Fin k → Triple m → ℝ) :
      ∏ u, φ u ⬝ᵥ z u = ∑ i : Fin k → Triple m, (∏ u, φ u (i u)) * ∏ u, z u (i u) := by
    simp only [dotProduct, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
  have integrable (i : Fin k → Triple m) : Integrable (fun φ => ∏ u, φ u (i u)) (signal H m).toMeasure :=
    Random.MeanLE.integrable <| .of_bounded <| (ae_signal H).mono fun φ unit => (abs_prod _ _).trans_le <|
      prod_le_one₀ (fun _ _ => abs_nonneg _) fun u _ => unit u ▸ abs_apply_le_l2Norm _ _
  calc _ = threshold m ^ k * ∑ i : Fin k → Triple m, ((signal H m).ex fun φ => ∏ u, φ u (i u)) * ∏ u, z u (i u) := by
        simp only [prod_mul_distrib, Fin.prod_const, Random.ex_const_mul, expand, ← Random.ex_mul_const]
        exact congrArg _ (integral_finsetSum _ fun i _ => (integrable i).mul_const _)
    -- Only the terms whose indices agree on every edge survive the mean.
    _ = threshold m ^ k * ((1 / (m : ℝ)) ^ Fintype.card H.Edge * placementSum H.edge z) := by
        simp only [ex_entries, sum_agreeing]
    _ = _ := by
        rw [threshold_pow_nodes H, ← mul_assoc, ← mul_pow, mul_one_div, Real.sqrt_div_self, inv_pow, H.contraction_eq,
          div_eq_inv_mul]

/-- **(Cut),** with the signal at every node. A signal of sign +1 at its threshold has the contraction 1. -/
theorem contraction_signal (unit : ∀ e, l2Norm (x e) = 1) :
    (H.contraction fun q => threshold m * nodeTensor H x q.1 q.2) = 1 := by
  simp only [contraction_eq_sum, mul_div_cancel_left₀ _ (threshold_pos m).ne', nodeTensor,
    fun i : H.Edge → Fin m => prod_legs H fun _ e => x e (i e)]
  rw [← Fintype.prod_sum fun e a => x e a * x e a]
  exact prod_eq_one fun e _ => l2Norm_eq_one_iff.1 (unit e)

variable {H} in
/-- Around the network, the overlaps `√M ⟨φ, ψ⟩` of a random signal with a given one multiply to its sign on average. -/
theorem IsSignal.ex_prod_overlaps {b : ℝ} {ψ : Fin k → Triple m → ℝ} (h : IsSignal H b ψ) :
    ((signal H m).ex fun φ => ∏ u, threshold m ^ 2 * φ u ⬝ᵥ ψ u) = b := by
  obtain ⟨σ, y, unit, rfl, rfl⟩ := h
  have unsigned : ((signal H m).ex fun φ => ∏ u, threshold m * φ u ⬝ᵥ threshold m • nodeTensor H y u) = 1 :=
    (ex_signal H _).trans (contraction_signal H unit)
  rw [← mul_one (∏ u, sgn (σ u)), ← unsigned, ← Random.ex_const_mul]
  refine Random.ex_congr _ fun φ => (prod_congr rfl fun u _ => ?_).trans prod_mul_distrib
  simp only [dotProduct_smul, smul_eq_mul]
  ring

/-! ## Cuts -/

/-- The signal with the edge vectors `x`, at its threshold, on the nodes of `U`, and the tensors `z` on the others. -/
def partly (U : Finset (Fin k)) (x : H.Edge → Fin m → ℝ) (z : Fin k × Triple m → ℝ) (q : Fin k × Triple m) : ℝ :=
  if q.1 ∈ U then threshold m * nodeTensor H x q.1 q.2 else z q

/-- In the contraction of such tensors, the factor of the node `u` in the term with the edge indices `i`. -/
private def nodeFactor (U : Finset (Fin k)) (x : H.Edge → Fin m → ℝ) (i : H.Edge → Fin m) (u : Fin k)
    (z : Triple m → ℝ) : ℝ :=
  partly H U x (fun q => z q.2) (u, fun l => i (H.edge u l)) / threshold m

/-- What a leg with the edge vector `v` contributes to the mean product of two such factors, if `z` is noise. The two
terms give it the indices `a` and `b`. -/
private def legFactor (inside : Prop) [Decidable inside] (v : Fin m → ℝ) (a b : Fin m) : ℝ :=
  if inside then v a * v b else if a = b then (√m)⁻¹ else 0

/-- That mean is a product over the three legs of the node. -/
private theorem ex_nodeFactor (U : Finset (Fin k)) (x : H.Edge → Fin m → ℝ) (i j : H.Edge → Fin m) (u : Fin k) :
    ((gaussian _).ex fun z => nodeFactor H U x i u z * nodeFactor H U x j u z)
      = ∏ l, legFactor (u ∈ U) (x (H.edge u l)) (i (H.edge u l)) (j (H.edge u l)) := by
  by_cases mem : u ∈ U
  · simp [nodeFactor, partly, legFactor, mem, (threshold_pos m).ne', nodeTensor, prod_mul_distrib]
  · simp [nodeFactor, partly, legFactor, mem, Random.ex, div_mul_div_comm, integral_div,
      integral_apply_mul_stdGaussian, ← sq, threshold_sq_eq, prod_ite_zero, funext_iff, ite_div]

/-- Summed over both indices, the two legs of an edge contribute `1 / √m` if the edge leaves `U`, and otherwise 1. -/
private def cutFactor (m : ℕ) (U : Finset (Fin k)) (e : H.Edge) : ℝ :=
  if ((H.leg (e, true)).1 ∈ U ↔ (H.leg (e, false)).1 ∈ U) then 1 else (√m)⁻¹

private theorem sum_legFactor {v : Fin m → ℝ} (unit : l2Norm v = 1) (p q : Prop) [Decidable p] [Decidable q] :
    ∑ a, ∑ b, legFactor p v a b * legFactor q v a b = if (p ↔ q) then 1 else (√m)⁻¹ := by
  have length : ∑ a, v a * v a = 1 := l2Norm_eq_one_iff.1 unit
  have both : ∑ a, ∑ b, v a * v b * (v a * v b) = 1 :=
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _).trans <| by
      rw [← sum_mul_sum, length, one_mul]
  have neither : (√m)⁻¹ * (√m)⁻¹ = (m : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt m.cast_nonneg]
  by_cases hp : p <;> by_cases hq : q <;>
    simp [legFactor, hp, hq, both, ← sum_mul, ← mul_sum _ _ (√m)⁻¹, length, neither, NeZero.ne m]

/-- Each edge that leaves `U` divides the mean square of the contraction by `√m`. -/
private theorem ex_contraction_partly_sq (unit : ∀ e, l2Norm (x e) = 1) (U : Finset (Fin k)) :
    ((gaussian _).ex fun z => H.contraction (partly H U x z) ^ 2) = ∏ e, cutFactor H m U e := by
  -- The square is a sum over pairs of terms, and in each pair the nodes are independent.
  let pair (p : (H.Edge → Fin m) × (H.Edge → Fin m)) (u z) := nodeFactor H U x p.1 u z * nodeFactor H U x p.2 u z
  have integrable (p u) : Integrable (pair p u) (gaussian _).toMeasure := by
    simp only [pair, nodeFactor, partly]; integrable_by_growth
  calc _ = ((gaussian _).iid (Fin k)).ex fun z => ∑ p, ∏ u, pair p u (z u) := by
        simp only [contraction_eq_sum, sq, sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib, pair, nodeFactor,
          partly]
        rw [gaussian_uncurry, Random.ex_map _]
    _ = ∑ p, ∏ u, (gaussian _).ex (pair p u) :=
        (integral_finsetSum _ fun p _ => .fintype_prod (integrable p)).trans
          (sum_congr rfl fun p _ => integral_fintype_prod_eq_prod (pair p))
    -- Group the factors of the legs by edges. Then the indices of each edge can be summed on their own.
    _ = ∏ e, ∑ a, ∑ b,
        legFactor ((H.leg (e, true)).1 ∈ U) (x e) a b * legFactor ((H.leg (e, false)).1 ∈ U) (x e) a b := by
        simp only [Fintype.prod_sum, Fintype.sum_prod_type, pair, ex_nodeFactor]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
          prod_legs H fun q e => legFactor (q.1 ∈ U) (x e) (i e) (j e)
    _ = _ := prod_congr rfl fun e _ => sum_legFactor (unit e) _ _

/-- The cycle leaves every set of nodes that is neither empty nor everything. -/
private theorem exists_leaving {p : Fin k → Prop} {u w : Fin k} (inside : p u) (outside : ¬p w) :
    ∃ u, p u ∧ ¬p (H.next u) := by
  obtain ⟨j, rfl⟩ := (H.cycle u w).exists_nat_pow_eq
  by_contra! closed
  exact outside (Set.MapsTo.perm_pow (s := {u | p u}) closed j inside)

/-- So two edges of the cycle cross the border of such a set, one on the way out and one on the way back. -/
private theorem prod_cutFactor_le {U : Finset (Fin k)} {u w : Fin k} (inside : u ∈ U) (outside : w ∉ U) :
    ∏ e, cutFactor H m U e ≤ (√m)⁻¹ ^ 2 := by
  have root : 1 ≤ √m := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (NeZero.pos m))
  have between (e) : 0 ≤ cutFactor H m U e ∧ cutFactor H m U e ≤ 1 := by
    unfold cutFactor
    split_ifs <;> simp [inv_le_one_of_one_le₀ root]
  obtain ⟨a, leaves, out⟩ := exists_leaving H (p := (· ∈ U)) inside outside
  obtain ⟨b, enters, back⟩ := exists_leaving H (p := (· ∉ U)) outside (not_not.2 inside)
  rw [not_not] at back
  calc _ ≤ ∏ e ∈ {.inl (H.next a), .inl (H.next b)}, cutFactor H m U e :=
        prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun e _ => (between e).1) fun e _ _ => (between e).2
    _ = _ := by
        rw [prod_pair (Sum.inl_injective.ne (ne_of_mem_of_not_mem back out).symm)]
        simp [cutFactor, Network.leg, leaves, out, enters, back, sq]

/-- **(Cut),** in the form in which it is used. Put a signal at its threshold on some nodes but not all, and Gaussian
noise on the others. Then the absolute value of the contraction is at most `1 / √m` on average. -/
theorem contraction_cut (unit : ∀ e, l2Norm (x e) = 1) {U : Finset (Fin k)} {u w : Fin k} (inside : u ∈ U)
    (outside : w ∉ U) : (gaussian _).MeanLE (fun z => H.contraction (partly H U x z)) (√m)⁻¹ := by
  have small := (ex_contraction_partly_sq H unit U).trans_le (prod_cutFactor_le H inside outside)
  have pos := NeZero.pos m
  simp only [contraction_eq_sum, partly] at small ⊢
  exact .of_sq (.of_nonneg (by integrable_by_growth) (fun _ => sq_nonneg _) small) (by positivity)

end PlantedClique.Pca
