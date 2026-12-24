import RankBarrier.Tools.RankRatio

/-!
# Halving the degree

The recursion that builds both the formulas and the circuits of Theorem 6.1. Suppose that the products of two factors of
half the degree have rank ratio `c`. Replacing both factors by easy ones loses a factor 9, and adding up `5c` of these
products brings the rank ratio back to 3.
-/

namespace RankBarrier

/-- Induction by halving, keeping count of the depth `i` of the recursion. -/
theorem halving_depth_induction {P : ℕ → ℕ → Prop} (one : ∀ i, P i 1)
    (step : ∀ i e, 2 ≤ e → P i (e / 2) → P i (e - e / 2) → P (i + 1) e) {e : ℕ} (he : 1 ≤ e) : P (Nat.clog 2 e) e := by
  have le := Nat.le_pow_clog one_lt_two e
  generalize Nat.clog 2 e = i at le
  induction i generalizing e with
  | zero => exact le_antisymm le he ▸ one 0
  | succ i ih =>
    obtain rfl | two := he.eq_or_lt
    exacts [one _, step i e two (ih (by omega) (by omega)) (ih (by omega) (by omega))]

@[elab_as_elim]
theorem halving_induction {P : ℕ → Prop} (one : P 1) (step : ∀ e, 2 ≤ e → P (e / 2) → P (e - e / 2) → P e) (e : ℕ)
    (he : 1 ≤ e) : P e :=
  halving_depth_induction (P := fun _ => P) (fun _ => one) (fun _ => step) he

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The cone `X_e`. In degree one it is the space `leaves`. In higher degree it consists of the sums of `k` products
`β P Q`, where `P` and `Q` are in the cones of half the degree. -/
def halvingCone (k : ℕ) (β : V →ₗ[F] V →ₗ[F] V) (leaves : Submodule F V) (e : ℕ) : Set V :=
  if 2 ≤ e then sums k (Set.image2 (β · ·) (halvingCone k β leaves (e / 2)) (halvingCone k β leaves (e - e / 2)))
  else leaves

variable {k c e : ℕ} {β : V →ₗ[F] V →ₗ[F] V} {leaves : Submodule F V}

theorem halvingCone_one : halvingCone k β leaves 1 = leaves := by rw [halvingCone, ite_eq_right (by omega)]

theorem halvingCone_of_two_le (he : 2 ≤ e) : halvingCone k β leaves e =
    sums k (Set.image2 (β · ·) (halvingCone k β leaves (e / 2)) (halvingCone k β leaves (e - e / 2))) := by
  rw [halvingCone, ite_eq_left he]

theorem zero_mem_halvingCone : 0 ∈ halvingCone k β leaves e := by
  rw [halvingCone]
  split
  exacts [zero_mem_sums, leaves.zero_mem]

theorem isCone_halvingCone (he : 1 ≤ e) : IsCone F (halvingCone k β leaves e) := by
  refine halving_induction ?_ (fun e he ih _ => ?_) e he
  · rw [halvingCone_one]
    exact isCone_submodule leaves
  · rw [halvingCone_of_two_le he]
    exact (ih.image2 β _).sums

theorem halvingCone_subset (W : ℕ → Submodule F V) (graded : ∀ e e', ∀ P ∈ W e, ∀ Q ∈ W e', β P Q ∈ W (e + e'))
    (he : 1 ≤ e) : halvingCone k β (W 1) e ⊆ W e := by
  refine halving_induction halvingCone_one.subset (fun e he ih ih' => ?_) e he
  rw [halvingCone_of_two_le he]
  refine sums_subset (Set.image2_subset_iff.2 fun P hP Q hQ => ?_)
  simpa only [Nat.add_sub_cancel' (e.div_le_self 2), SetLike.mem_coe] using graded _ _ P (ih hP) Q (ih' hQ)

/-- **If balanced products have rank ratio `c`, the recursion with `5c` summands keeps a third of the rank.** -/
theorem rankRatio_halvingCone [Infinite F] (W : ℕ → Submodule F V) (hc : 1 ≤ c)
    (products : ∀ e, 2 ≤ e → RankRatioLE F (Set.image2 (β · ·) (W (e / 2)) (W (e - e / 2))) (W e) c) (he : 1 ≤ e) :
    RankRatioLE F (halvingCone (5 * c) β (W 1) e) (W e) 3 := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine halving_induction ?_ (fun e he ih ih' => ?_) e he
  · exact (RankRatioLE.of_subset halvingCone_one.symm.subset).mono subset_rfl subset_rfl (by norm_num)
  · have easyProducts := (ih.image2 ih' (by norm_num) β).trans (products e he) c.cast_nonneg
    rw [halvingCone_of_two_le he]
    exact easyProducts.sums_three ((isCone_halvingCone (by omega)).image2 β _) (by linarith) (by push_cast; linarith)

end RankBarrier
