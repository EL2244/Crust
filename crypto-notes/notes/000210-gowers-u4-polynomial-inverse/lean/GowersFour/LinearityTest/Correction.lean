import GowersFour.LinearityTest.OneSide
/-!
# One round of correction (Section 7.3)

The discrepancy `D a b` mixes the errors at `a`, `b` and `a - b`. We erase the second from the left and the third from
the right. What is left hardly depends on `b`, and subtracting it from `φ a` removes a quarter of the defect.
-/

noncomputable section

open BigOperators Finset Matrix

namespace GowersFour

/-! ## Odd maps and their discrepancies -/

section
variable {G M : Type} [AddCommGroup G] [AddCommGroup M]

/-- The amount by which `φ` fails to be additive in one trial. -/
def discrepancy (φ : G → M) (a b : G) : M := φ a - φ b - φ (a - b)

theorem discrepancy_sub_self (φ : G → M) (a b : G) : discrepancy φ a (a - b) = discrepancy φ a b := by
  rw [discrepancy, sub_sub_cancel, sub_right_comm, discrepancy]

variable {φ : G → M}

theorem discrepancy_swap (odd : φ.Odd) (a b : G) : discrepancy φ b a = -discrepancy φ a b := by
  rw [discrepancy, discrepancy, ← neg_sub a b, odd]
  abel

theorem discrepancy_neg (odd : φ.Odd) (a b : G) : discrepancy φ (-a) (-b) = -discrepancy φ a b := by
  rw [discrepancy, discrepancy, ← neg_sub', odd, odd, odd]
  abel

/-- The cocycle identity (7.7): the difference between two votes for `φ a` breaks up into two other discrepancies. -/
theorem cocycle (odd : φ.Odd) (a b c : G) :
    discrepancy φ a b - discrepancy φ a c + discrepancy φ b c + discrepancy φ (a - b) (a - c) = 0 := by
  simp only [discrepancy]
  rw [show a - b - (a - c) = -(b - c) by abel, odd]
  abel

/-- Choices that respect negation can be made oddly. -/
theorem exists_odd_choice [Fintype G] {P : G → M → Prop} (neg : ∀ a x, P a x → P (-a) (-x))
    (exist : ∀ a, ∃ x, P a x ∧ (-a = a → -x = x)) : ∃ ξ : G → M, ξ.Odd ∧ ∀ a, P a (ξ a) := by
  choose x hx self using exist
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  refine ⟨fun a => if e a ≤ e (-a) then x a else -x (-a), fun a => ?_, fun a => ?_⟩
  · simp only [neg_neg]
    obtain lt | eq | lt := lt_trichotomy (e (-a)) (e a)
    · rw [ite_eq_left lt.le, ite_eq_right lt.not_ge, neg_neg]
    · rw [ite_eq_left eq.le, ite_eq_left eq.ge, self a (e.injective eq), e.injective eq]
    · rw [ite_eq_left lt.le, ite_eq_right lt.not_ge]
  · dsimp only
    split_ifs
    exacts [hx a, by simpa using neg _ _ (hx (-a))]

end

variable {F G ι κ : Type} [Field F] [AddCommGroup G] [Fintype G] [Fintype κ]

/-- The average rank of the discrepancy. -/
def defect (φ : G → Matrix ι κ F) : ℝ := 𝔼 a, 𝔼 b, ((discrepancy φ a b).rank : ℝ)

/-- The average distance between two maps in the rank metric. -/
def rankDist (φ ψ : G → Matrix ι κ F) : ℝ := 𝔼 a, ((φ a - ψ a).rank : ℝ)

theorem defect_nonneg (φ : G → Matrix ι κ F) : 0 ≤ defect φ :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => Nat.cast_nonneg _

theorem rankDist_triangle (φ ψ χ : G → Matrix ι κ F) : rankDist φ χ ≤ rankDist φ ψ + rankDist ψ χ := by
  simp only [rankDist, ← expect_add_distrib]
  exact expect_le_expect fun a _ => by exact_mod_cast rank_sub_le_rank_sub_add _ _ _

/-! ## The four steps -/

variable [Fintype ι] {φ : G → Matrix ι κ F} {ρ : ℝ} (X : Side (discrepancy φ) ρ)
  (Y : Side (fun a b => (discrepancy φ a b)ᵀ) ρ)

/-- The paper's `rank_{s,t} M`: what is left of `M` outside the cross made of the stripes of `s` and of `t`. -/
def offCross (s t : G) (M : Matrix ι κ F) : ℝ := rankMod M (X.own s ⊔ X.popular) (Y.own t ⊔ Y.popular)

/-- The matrix lies in the block `X_a ⊗ Y_a`. -/
def InBlock (a : G) (M : Matrix ι κ F) : Prop := cols M ≤ X.own a ∧ cols Mᵀ ≤ Y.own a

/-- `ξ_c(a)`, the estimate of the error at `a` that is left when both stripes are erased from `D a c`. -/
def estimate (a c : G) : Matrix ι κ F := X.cut a c * discrepancy φ a c * (Y.cut a (a - c))ᵀ

theorem estimate_inBlock (a c : G) : InBlock X Y a (estimate X Y a c) := by
  refine ⟨(cols_mul_le _ _).trans ((cols_mul_le _ _).trans (X.cols_cut a c)), ?_⟩
  rw [estimate, transpose_mul, transpose_transpose]
  exact (cols_mul_le _ _).trans (Y.cols_cut a _)

/-- The heart of the proof. Of the two unwanted terms in the cocycle identity, one is killed from the left and the other
from the right. -/
theorem rankMod_sub_estimate (odd : φ.Odd) (a b c : G) :
    rankMod (discrepancy φ a b - estimate X Y a c) (X.lost a b c) (Y.lost a (a - b) (a - c)) = 0 := by
  obtain ⟨π, keep, cut, kill⟩ := X.glue a b c
  obtain ⟨π', keep', cut', kill'⟩ := Y.glue a (a - b) (a - c)
  replace keep' := congrArg transpose keep'
  replace cut' := congrArg transpose cut'
  replace kill' := congrArg transpose kill'
  simp only [discrepancy_sub_self, transpose_mul, transpose_transpose, transpose_zero] at keep' cut' kill'
  have both := congrArg (π * · * π'ᵀ) (cocycle odd a b c)
  simp only [Matrix.mul_add, Matrix.mul_sub, keep, cut, kill] at both
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, keep', cut', kill', Matrix.mul_zero, Matrix.zero_mul,
    add_zero] at both
  simp only [rankMod, estimate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, both, Matrix.rank_zero, Nat.cast_zero]

/-- **Step 1** (7.8). Outside the cross, `D a b` nearly equals a matrix that does not depend on `b`. -/
theorem estimate_close (odd : φ.Odd) :
    𝔼 a, 𝔼 b, 𝔼 c, offCross X Y b (a - b) (discrepancy φ a b - estimate X Y a c) ≤ 10 / 60 * ρ := by
  let lostRows (a b c : G) := condDim (Y.lost a b c) (Y.own b ⊔ Y.popular)
  have reflect : 𝔼 a, 𝔼 b, 𝔼 c, lostRows a (a - b) (a - c) = 𝔼 a, 𝔼 b, 𝔼 c, lostRows a b c :=
    expect_congr rfl fun a _ => (expect_congr rfl fun b _ => mean_sub_left a _).trans
      (mean_sub_left a fun b => 𝔼 c, lostRows a b c)
  calc _ ≤ 𝔼 a, 𝔼 b, 𝔼 c, (condDim (X.lost a b c) (X.own b ⊔ X.popular) + lostRows a (a - b) (a - c)) := by
        gcongr with a _ b _ c
        refine (rankMod_le _ _ _ (X.lost a b c) (Y.lost a (a - b) (a - c))).trans_eq ?_
        rw [rankMod_sub_estimate X Y odd, zero_add]
    _ ≤ _ := by
      simp only [expect_add_distrib, reflect]
      linarith [X.dim_lost, Y.dim_lost]

/-- **Step 2.** The best block for each point does at least as well, and can be chosen oddly. -/
theorem exists_blocks [Module F G] [Finite F] (odd : φ.Odd) :
    ∃ ξ : G → Matrix ι κ F, ξ.Odd ∧ (∀ a, InBlock X Y a (ξ a)) ∧
      𝔼 a, 𝔼 b, offCross X Y b (a - b) (discrepancy φ a b - ξ a) ≤ 10 / 60 * ρ := by
  let cost (a : G) (M : Matrix ι κ F) := 𝔼 b, offCross X Y b (a - b) (discrepancy φ a b - M)
  have zero (a : G) : InBlock X Y a 0 := by simp [InBlock, cols_le_iff]
  have block_neg (a M) : InBlock X Y (-a) M ↔ InBlock X Y a (-M) := by simp [InBlock, X.own_neg _, Y.own_neg _]
  have cost_neg (a M) : cost (-a) M = cost a (-M) := (mean_neg _).symm.trans <| expect_congr rfl fun b _ => by
    rw [offCross, discrepancy_neg odd, ← neg_sub' a, X.own_neg _, Y.own_neg _, ← rankMod_neg, neg_sub', neg_neg, offCross]
  obtain ⟨ξ, hξ, best⟩ := exists_odd_choice (P := fun a M => InBlock X Y a M ∧ ∀ N, InBlock X Y a N → cost a M ≤ cost a N)
    (fun a M h => by simp only [block_neg, cost_neg, neg_neg]; exact ⟨h.1, fun N => h.2 (-N)⟩)
    fun a => by
      by_cases special : -a = a ∧ (2 : F) ≠ 0
      · have fixed {V : Type} [AddCommGroup V] [Module F V] {v : V} (h : -v = v) : v = 0 :=
          (smul_eq_zero.1 (by rw [two_smul]; exact neg_eq_iff_add_eq_zero.1 h)).resolve_left special.2
        obtain rfl := fixed special.1
        have origin : φ 0 = 0 := fixed (by rw [← odd, neg_zero])
        refine ⟨0, ⟨zero 0, fun N _ => expect_le_expect fun b _ => ?_⟩, fun _ => neg_zero⟩
        rw [show discrepancy φ 0 b - 0 = 0 by simp [discrepancy, origin, odd b], offCross, rankMod_zero]
        exact rankMod_nonneg _ _ _
      · obtain ⟨M, best⟩ := Set.exists_min_image {M | InBlock X Y a M} (cost a) (Set.toFinite _) ⟨0, zero a⟩
        refine ⟨M, best, fun h => neg_eq_iff_add_eq_zero.2 ?_⟩
        rw [← two_smul F, not_not.1 (not_and.1 special h), zero_smul]
  refine ⟨ξ, hξ, fun a => (best a).1, le_trans (expect_le_expect fun a _ => ?_) (estimate_close X Y odd)⟩
  rw [expect_comm]
  exact le_expect univ_nonempty fun c _ => (best a).2 _ (estimate_inBlock X Y a c)

/-- **Step 3.** The points `a`, `b` and `a - b` are interchangeable, so a discrepancy that nearly lies in one cross
nearly lies in all of them. Parallel stripes are nearly disjoint, so nearly nothing is left. -/
theorem cross_nearly_empty {ψ : G → Matrix ι κ F} (odd : ψ.Odd) :
    𝔼 a, 𝔼 b, rankMod (discrepancy ψ a b) X.popular Y.popular ≤
      4 * (𝔼 a, 𝔼 b, offCross X Y b (a - b) (discrepancy ψ a b)) + 3 / 60 * ρ := by
  let off (s t : G → G → G) := 𝔼 a, 𝔼 b, offCross X Y (s a b) (t a b) (discrepancy ψ a b)
  have swap (s t) : off s t = off (fun a b => s b a) fun a b => t b a := by
    refine (expect_comm _ _ _).trans (expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_)
    rw [discrepancy_swap odd]
    exact rankMod_neg _ _ _
  have second : off (fun a _ => a) (fun a b => a - b) = off (fun _ b => b) fun a b => a - b :=
    (swap _ _).trans (expect_congr rfl fun a _ => expect_congr rfl fun b _ => by
      simp only [offCross, ← neg_sub a b, Y.own_neg _])
  have third : off (fun a _ => a) (fun _ b => b) = off (fun a _ => a) fun a b => a - b :=
    expect_congr rfl fun a _ => (mean_sub_left a _).symm.trans (by simp only [discrepancy_sub_self])
  have fourth := swap (fun a _ => a) fun _ b => b
  have rows : 𝔼 a, 𝔼 b, overlap (Y.own a) (Y.own (a - b)) Y.popular ≤ 1 / 60 * ρ :=
    (expect_congr rfl fun a _ => mean_sub_left a fun b => overlap (Y.own a) (Y.own b) Y.popular).trans_le Y.nearly_disjoint
  have rows' : 𝔼 a, 𝔼 b, overlap (Y.own b) (Y.own (a - b)) Y.popular ≤ 1 / 60 * ρ :=
    ((expect_comm _ _ _).trans (expect_congr rfl fun b _ => expect_congr rfl fun a _ => by
      rw [← neg_sub, Y.own_neg _])).trans_le rows
  have each (a b : G) (M : Matrix ι κ F) := (rankMod_le_of_two_cols M X.popular Y.popular (X.own a) (X.own b)).trans
    (add_le_add (add_le_add (rankMod_le_of_two_rows M _ _ (Y.own b) (Y.own (a - b)))
      (rankMod_le_of_two_rows M _ _ (Y.own a) (Y.own (a - b)))) le_rfl)
  have total := univ.expect_le_expect fun a _ => univ.expect_le_expect fun b _ => each a b (discrepancy ψ a b)
  simp only [expect_add_distrib] at total
  simp only [off, offCross] at second third fourth ⊢
  linarith [X.nearly_disjoint]

/-- **Proposition 7.1.** An odd map can be changed, by an amount proportional to its defect, so that the defect drops by
a quarter. We subtract the blocks, and then (Step 4) project out the popular directions. -/
theorem exists_correction [Module F G] [Finite F] (odd : φ.Odd) :
    ∃ φ' : G → Matrix ι κ F, φ'.Odd ∧ defect φ' ≤ 3 / 4 * defect φ ∧ rankDist φ φ' ≤ 10 ^ 6 * defect φ := by
  obtain ⟨X⟩ : Nonempty (Side (discrepancy φ) (defect φ)) := exists_side _ (discrepancy_swap odd)
  obtain ⟨Y⟩ : Nonempty (Side (fun a b => (discrepancy φ a b)ᵀ) (defect φ)) := by
    simpa only [rank_transpose, defect] using
      exists_side (fun a b => (discrepancy φ a b)ᵀ) fun a b => by rw [discrepancy_swap odd a b, transpose_neg]
  obtain ⟨ξ, oddξ, block, close⟩ := exists_blocks X Y odd
  let ψ (a : G) := φ a - ξ a
  have oddψ : ψ.Odd := fun a => by simp only [ψ, odd a, oddξ a, neg_sub']
  have nonneg := defect_nonneg φ
  refine ⟨fun a => eraser X.popular * ψ a * (eraser Y.popular)ᵀ, fun a => by simp [oddψ a], ?_, ?_⟩
  · -- The blocks of `b` and `a - b` fall inside the cross.
    have inside (a b : G) :
        offCross X Y b (a - b) (discrepancy ψ a b) = offCross X Y b (a - b) (discrepancy φ a b - ξ a) := by
      rw [show discrepancy ψ a b = discrepancy φ a b - ξ a + ξ b + ξ (a - b) by simp only [discrepancy, ψ]; abel]
      exact rankMod_add_stripes _ _ _ (le_sup_of_le_left (block b).1) (le_sup_of_le_left (block (a - b)).2)
    have empty := cross_nearly_empty X Y oddψ
    simp only [inside] at empty
    calc _ = 𝔼 a, 𝔼 b, rankMod (discrepancy ψ a b) X.popular Y.popular := by
          simp only [defect, rankMod, discrepancy, Matrix.mul_sub, Matrix.sub_mul]
      _ ≤ _ := by linarith
  · have blocks : rankDist φ ψ ≤ 𝔼 a, dim (X.own a) :=
      expect_le_expect fun a _ => by rw [sub_sub_cancel]; exact rank_le_dim (block a).1
    have project : rankDist ψ (fun a => eraser X.popular * ψ a * (eraser Y.popular)ᵀ) ≤ dim X.popular + dim Y.popular :=
      expect_le univ_nonempty fun a _ => rank_sub_erased_le _ _ _
    refine (rankDist_triangle _ ψ _).trans ?_
    linarith [X.dim_own, X.dim_popular, Y.dim_popular]

end GowersFour
