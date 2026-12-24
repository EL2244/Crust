import PolyhedronDiameter.Minors

/-!
# The partition function of a complex (Section 6)

`Φ K w` is the logarithm of the number of faces of `K`, each counted with the product of the weights of its elements. The
paper writes λ for `w`. This file has Lemmas 6.1 and 6.4.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset Real

variable {V : Type*} {K L : Family V} {w σ μ : V → ℝ} {h : ℝ} {A B W : Finset V}

/-- The *partition function*. -/
def Z (K : Family V) (w : V → ℝ) : ℝ := ∑ T ∈ K, ∏ x ∈ T, w x

/-- Its natural logarithm. -/
def Φ (K : Family V) (w : V → ℝ) : ℝ := log (Z K w)

/-! ## Lemma 6.1(a) -/

theorem weight_nonneg (hw : 0 ≤ w) (T : Finset V) : 0 ≤ ∏ x ∈ T, w x := prod_nonneg fun x _ => hw x

@[simp] theorem Z_empty (w : V → ℝ) : Z ∅ w = 0 := sum_empty

theorem Z_nonneg (K : Family V) (hw : 0 ≤ w) : 0 ≤ Z K w := sum_nonneg fun T _ => weight_nonneg hw T

theorem Z_mono (le : K ⊆ L) (hw : 0 ≤ w) : Z K w ≤ Z L w :=
  sum_le_sum_of_subset_of_nonneg le fun T _ _ => weight_nonneg hw T

theorem IsComplex.one_le_Z (hK : IsComplex K) (hw : 0 ≤ w) : 1 ≤ Z K w := by
  simpa [Z] using Z_mono (singleton_subset_iff.2 hK.empty_mem) hw

theorem IsComplex.Z_pos (hK : IsComplex K) (hw : 0 ≤ w) : 0 < Z K w := one_pos.trans_le (hK.one_le_Z hw)

theorem IsComplex.Φ_nonneg (hK : IsComplex K) (hw : 0 ≤ w) : 0 ≤ Φ K w := log_nonneg (hK.one_le_Z hw)

theorem IsComplex.Φ_mono (hK : IsComplex K) (le : K ⊆ L) (hw : 0 ≤ w) : Φ K w ≤ Φ L w :=
  log_le_log (hK.Z_pos hw) (Z_mono le hw)

theorem IsComplex.Φ_mono_weight (hK : IsComplex K) (hσ : 0 ≤ σ) (le : σ ≤ w) : Φ K σ ≤ Φ K w :=
  log_le_log (hK.Z_pos hσ) (sum_le_sum fun _ _ => prod_le_prod₀ (fun x _ => hσ x) fun x _ => le x)

theorem Z_le_exp [Fintype V] (K : Family V) (hw : 0 ≤ w) : Z K w ≤ exp (∑ x, w x) :=
  calc Z K w ≤ Z univ.powerset w := Z_mono (fun T _ => mem_powerset.2 (subset_univ T)) hw
    _ = ∏ x, (1 + w x) := (prod_one_add _).symm
    _ ≤ exp (∑ x, w x) := prod_one_add_le_exp_sum _ hw

theorem IsComplex.Φ_le_sum [Fintype V] (hK : IsComplex K) (hw : 0 ≤ w) : Φ K w ≤ ∑ x, w x :=
  (log_le_iff_le_exp (hK.Z_pos hw)).2 (Z_le_exp K hw)

/-! ## Lemma 6.4 -/

/-- A family of small rank has a small partition function. -/
theorem Z_le_of_rank [Fintype V] {k θ : ℝ} (rank : ∀ T ∈ K, (#T : ℝ) ≤ k) (hh : 0 ≤ h) (pos : 0 < θ) (le : θ ≤ 1) :
    Z K (fun _ => h) ≤ exp (k * log (1 / θ) + θ * h * Fintype.card V) := by
  have hθh : 0 ≤ θ * h := mul_nonneg pos.le hh
  have each (T) (hT : T ∈ K) : h ^ #T ≤ exp (k * log (1 / θ)) * (θ * h) ^ #T :=
    calc h ^ #T = exp (#T * log (1 / θ)) * (θ * h) ^ #T := by
          rw [exp_nat_mul, exp_log (one_div_pos.2 pos), ← mul_pow, ← mul_assoc, one_div_mul_cancel pos.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (exp_le_exp.2 (mul_le_mul_of_nonneg_right (rank T hT) (log_nonneg ((one_le_div pos).2 le)))) (pow_nonneg hθh _)
  calc Z K (fun _ => h) ≤ exp (k * log (1 / θ)) * Z K fun _ => θ * h := by
        simpa only [Z, prod_const, mul_sum] using sum_le_sum each
    _ ≤ exp (k * log (1 / θ)) * exp (∑ _x : V, θ * h) := mul_le_mul_of_nonneg_left (Z_le_exp K fun _ => hθh) (exp_pos _).le
    _ = _ := by rw [← exp_add, sum_const, card_univ, nsmul_eq_mul, mul_comm _ (θ * h)]

/-! ## Constant weights on a set -/

/-- The weight `h` on `W` and zero elsewhere. The paper's Φ_K(h; W) is `Φ K (weightOn W h)`. -/
def weightOn (W : Finset V) (h : ℝ) : V → ℝ := Set.indicator W fun _ => h

theorem weightOn_nonneg (W : Finset V) (hh : 0 ≤ h) : 0 ≤ weightOn W h := Set.indicator_nonneg fun _ _ => hh

theorem weightOn_of_notMem {x : V} (hx : x ∉ W) : weightOn W h x = 0 := Set.indicator_of_notMem hx _

variable [DecidableEq V]

theorem weightOn_apply (W : Finset V) (h : ℝ) (x : V) : weightOn W h x = if x ∈ W then h else 0 := Set.indicator_apply ..

/-- Only the faces inside `W` count. -/
theorem Z_weightOn (K : Family V) (W : Finset V) (h : ℝ) : Z K (weightOn W h) = ∑ T ∈ K with T ⊆ W, h ^ #T := by
  simp only [Z, weightOn_apply, prod_ite_zero, prod_const, sum_filter, subset_iff]

variable [Fintype V]

theorem sum_weightOn (W : Finset V) (h : ℝ) : ∑ x, weightOn W h x = h * #W := by simp [weightOn_apply, mul_comm]

theorem IsComplex.Φ_le_card (hK : IsComplex K) (W : Finset V) (hh : 0 ≤ h) : Φ K (weightOn W h) ≤ h * #W :=
  sum_weightOn W h ▸ hK.Φ_le_sum (weightOn_nonneg W hh)

/-! ## Lemma 6.1(b) and (c) -/

/-- The faces that contain `T` correspond to the faces of its link. -/
theorem sum_link (K : Family V) (T : Finset V) (f : Finset V → ℝ) :
    ∑ U ∈ K with T ⊆ U, f (U \ T) = ∑ U ∈ link K T, f U := by
  refine sum_bij' (fun U _ => U \ T) (fun U _ => U ∪ T) (fun U hU => ?_) (fun U hU => ?_)
    (fun U hU => sdiff_union_of_subset (mem_filter.1 hU).2) (fun U hU => union_sdiff_cancel_right (mem_link.1 hU).1)
    fun _ _ => rfl
  · exact mem_link.2 ⟨sdiff_disjoint, by rw [sdiff_union_of_subset (mem_filter.1 hU).2]; exact (mem_filter.1 hU).1⟩
  · exact mem_filter.2 ⟨(mem_link.1 hU).2, subset_union_right⟩

/-- **Equation (6.1).** The sum is over all sets `T`, of which only the faces have a nonempty link. -/
theorem Z_add (K : Family V) (σ μ : V → ℝ) : Z K (σ + μ) = ∑ T : Finset V, (∏ x ∈ T, σ x) * Z (link K T) μ := by
  simp only [Z, Pi.add_apply, Finset.prod_add, ← sum_link, mul_sum]
  exact sum_comm' (by simp)

/-- **(b)** Φ is subadditive in the weights. -/
theorem IsComplex.Φ_add_le (hK : IsComplex K) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) : Φ K (σ + μ) ≤ Φ K σ + Φ K μ := by
  rw [Φ, Φ, Φ, ← log_mul (hK.Z_pos hσ).ne' (hK.Z_pos hμ).ne']
  refine log_le_log (hK.Z_pos (add_nonneg hσ hμ)) ?_
  rw [Z_add, ← sum_subset (subset_univ K) fun T _ hT => by simp [hK.link_eq_empty hT], Z, sum_mul]
  exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (Z_mono (hK.link_subset T) hμ) (weight_nonneg hσ T)

/-- In particular it is subadditive in the set of elements. -/
theorem IsComplex.Φ_le_add (hK : IsComplex K) (cover : W ⊆ A ∪ B) (hh : 0 ≤ h) :
    Φ K (weightOn W h) ≤ Φ K (weightOn A h) + Φ K (weightOn B h) := by
  refine (hK.Φ_mono_weight (weightOn_nonneg W hh) fun x => ?_).trans
    (hK.Φ_add_le (weightOn_nonneg A hh) (weightOn_nonneg B hh))
  have := fun hx : x ∈ W => mem_union.1 (cover hx)
  simp only [Pi.add_apply, weightOn_apply]
  split_ifs <;> first | linarith | tauto

/-- **(c)** If a subcomplex `L` has many faces for the weights `σ`, then giving up these weights and passing to the link of
one of its faces lowers Φ by as much. -/
theorem IsComplex.exists_small_link (hK : IsComplex K) (hL : IsComplex L) (le : L ⊆ K) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    ∃ T ∈ L, Φ (link K T) μ ≤ Φ K (σ + μ) - Φ L σ := by
  obtain ⟨T, hT, least⟩ := exists_min_image L (fun T => Z (link K T) μ) ⟨∅, hL.empty_mem⟩
  have pos := (hK.link (le hT)).Z_pos hμ
  refine ⟨T, hT, le_sub_iff_add_le'.2 ?_⟩
  rw [Φ, Φ, Φ, ← log_mul (hL.Z_pos hσ).ne' pos.ne']
  refine log_le_log (mul_pos (hL.Z_pos hσ) pos) ?_
  calc Z L σ * Z (link K T) μ ≤ ∑ U ∈ L, (∏ x ∈ U, σ x) * Z (link K U) μ := by
        rw [Z, sum_mul]
        exact sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (least U hU) (weight_nonneg hσ U)
    _ ≤ Z K (σ + μ) := by
        rw [Z_add]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ L) fun U _ _ => mul_nonneg (weight_nonneg hσ U) (Z_nonneg _ hμ)

end PolyhedronDiameter
