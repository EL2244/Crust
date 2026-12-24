import OptimalRounds.Sparse.ThreeRounds.LocalGap

/-!
# The factors multiply across disjoint patches (Step 4 of Lemma 12.7)

Commuting projections `P c` split a vector into components, each of which lies in the range or in the kernel of every
`P c`. The truncation keeps the components that lie in fewer than `j` kernels. If each `P c` has its own operator that
squeezes by the factor `θ`, then after all these operators the truncation discards only `θ ^ j`.
-/

noncomputable section
namespace OptimalRounds.Sparse
open AESIndependence
open scoped RealInnerProductSpace

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projection onto the components that lie in the kernels of fewer than `j` of the listed projections. -/
def truncation (P : ι → Module.End ℝ E) : List ι → (j : ℕ) → Module.End ℝ E
  | [], j => if j = 0 then 0 else 1
  | _ :: _, 0 => 0
  | c :: l, j + 1 => P c * truncation P l (j + 1) + (1 - P c) * truncation P l j

variable {P Y : ι → Module.End ℝ E} {l : List ι}

@[simp] theorem truncation_zero : truncation P l 0 = 0 := by cases l <;> rfl

theorem commute_truncation {A : Module.End ℝ E} (h : ∀ c ∈ l, Commute A (P c)) (j : ℕ) :
    Commute A (truncation P l j) := by
  induction l generalizing j with
  | nil => cases j <;> simp [truncation]
  | cons c l ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.1 h
    cases j with
    | zero => simp
    | succ j =>
      exact (head.mul_right (ih tail _)).add_right (((Commute.one_right A).sub_right head).mul_right (ih tail _))

/-- Pythagoras for an operator that acts as `A` on the range of a projection and as `B` on its kernel. -/
theorem sq_norm_cases {Q A B : Module.End ℝ E} (hQ : Q.IsSymmetricProjection) (hA : Commute Q A)
    (hB : Commute Q B) (v : E) : ‖(Q * A + (1 - Q) * B) v‖ ^ 2 = ‖A (Q v)‖ ^ 2 + ‖B (v - Q v)‖ ^ 2 := by
  have range : A (Q v) = Q (A v) := (LinearMap.congr_fun hA v).symm
  have kernel : B (Q v) = Q (B v) := (LinearMap.congr_fun hB v).symm
  change ‖Q (A v) + (B v - Q (B v))‖ ^ 2 = _
  rw [norm_add_sq_real, hQ.inner_sub, map_sub, range, kernel]
  ring

theorem norm_truncation_le (proj : ∀ c, (P c).IsSymmetricProjection)
    (comm : l.Pairwise fun c c' => Commute (P c) (P c')) (j : ℕ) (v : E) : ‖truncation P l j v‖ ≤ ‖v‖ := by
  induction comm generalizing j v with
  | nil => cases j <;> simp [truncation]
  | @cons c l head _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) ?_
      rw [truncation, sq_norm_cases (proj c) (commute_truncation head _) (commute_truncation head _)]
      calc _ ≤ ‖P c v‖ ^ 2 + ‖v - P c v‖ ^ 2 := by gcongr <;> exact ih _ _
        _ = ‖v‖ ^ 2 := by rw [(proj c).sq_norm_sub]; ring

/-- **The truncation discards little.** -/
theorem norm_discarded_le {θ : ℝ} (hθ : 0 ≤ θ) (proj : ∀ c, (P c).IsSymmetricProjection)
    (contracts : ∀ c u, ‖Y c u‖ ≤ ‖u‖) (squeezes : ∀ c, Squeezes (Y c) (P c) θ)
    (comm : l.Pairwise fun c c' => Commute (P c) (P c') ∧ Commute (P c) (Y c') ∧ Commute (Y c) (Y c')) (j : ℕ) (u : E) :
    ‖((1 - truncation P l j) * (l.map Y).prod) u‖ ≤ θ ^ j * ‖u‖ := by
  induction comm generalizing j u with
  | nil => cases j <;> simp [truncation]; positivity
  | @cons c l head _ ih =>
    rw [List.map_cons, List.prod_cons]
    cases j with
    | zero => simpa using (contracts c _).trans (by simpa using ih 0 u)
    | succ j =>
      have hP : Commute (P c) (l.map Y).prod :=
        Commute.list_prod_right _ _ (List.forall_mem_map.2 fun c' h => (head c' h).2.1)
      have hY : Commute (Y c) (l.map Y).prod :=
        Commute.list_prod_right _ _ (List.forall_mem_map.2 fun c' h => (head c' h).2.2)
      have rest (j : ℕ) : Commute (P c) ((1 - truncation P l j) * (l.map Y).prod) :=
        ((Commute.one_right _).sub_right (commute_truncation (fun c' h => (head c' h).1) j)).mul_right hP
      have split : (1 - truncation P (c :: l) (j + 1)) * (l.map Y).prod =
          P c * ((1 - truncation P l (j + 1)) * (l.map Y).prod) +
            (1 - P c) * ((1 - truncation P l j) * (l.map Y).prod) := by
        simp only [truncation, sub_mul, mul_sub, add_mul, one_mul, mul_assoc]
        abel
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [hY.eq, ← mul_assoc, Module.End.mul_apply, split, sq_norm_cases (proj c) (rest _) (rest _)]
      calc _ ≤ (θ ^ (j + 1) * ‖P c (Y c u)‖) ^ 2 + (θ ^ j * ‖Y c u - P c (Y c u)‖) ^ 2 := by gcongr <;> exact ih _ _
        _ = (θ ^ j) ^ 2 * (θ ^ 2 * ‖P c (Y c u)‖ ^ 2 + ‖Y c u - P c (Y c u)‖ ^ 2) := by ring
        _ ≤ (θ ^ j) ^ 2 * (θ ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left (squeezes c u) (sq_nonneg _)
        _ = (θ ^ (j + 1) * ‖u‖) ^ 2 := by ring

end OptimalRounds.Sparse
