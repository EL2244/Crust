import Foundations.Math.F2

/-! Rank bounds for sums of matrices and for matrices supported on few rows and columns, invertible
submatrices, and rank factorisation. -/

noncomputable section

namespace Pke

/-- Square matrices with entries in the field with two elements. -/
abbrev Mat (S : Type) : Type := Matrix S S F2

variable {k m n : Type} [Field k] [Fintype n]

theorem rank_add_le (A B : Matrix m n k) : (A + B).rank ≤ A.rank + B.rank := by
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

theorem rank_sum_le {ι : Type} (s : Finset ι) (A : ι → Matrix m n k) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simpa only [Finset.sum_cons] using (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem rank_sum_le_card_mul {ι : Type} [Fintype ι] {A : ι → Matrix m n k} {r : ℕ} (h : ∀ i, (A i).rank ≤ r) :
    (∑ i, A i).rank ≤ Fintype.card ι * r :=
  (rank_sum_le _ A).trans (Finset.sum_le_card_nsmul _ _ r fun i _ => h i)

theorem rank_smul_le (c : k) (A : Matrix m n k) : (c • A).rank ≤ A.rank :=
  Submodule.finrank_mono <| by
    rintro _ ⟨v, rfl⟩
    exact ⟨c • v, by simp⟩

open Finset in
/-- The rank of a sum that takes at most `ρ` matrices from each group. -/
theorem rank_sum_smul_le {G I : Type} [Fintype G] [Fintype I] {ν : G × I → F2} {M : G × I → Matrix m n F2} {ρ : ℕ}
    {b : G → ℕ} (hν : ∀ g, #{i | ν (g, i) = 1} ≤ ρ) (hM : ∀ y, (M y).rank ≤ b y.1) :
    (∑ y, ν y • M y).rank ≤ ∑ g, ρ * b g := by
  have term (y : G × I) : (ν y • M y).rank ≤ if ν y = 1 then b y.1 else 0 := by
    rcases F2.eq_zero_or_one (ν y) with h | h <;> simp [h, hM]
  calc (∑ y, ν y • M y).rank ≤ ∑ y, if ν y = 1 then b y.1 else 0 :=
        (rank_sum_le univ fun y => ν y • M y).trans (sum_le_sum fun y _ => term y)
    _ = ∑ g, #{i | ν (g, i) = 1} * b g := by
        simp only [Fintype.sum_prod_type, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
    _ ≤ ∑ g, ρ * b g := sum_le_sum fun g _ => Nat.mul_le_mul_right _ (hν g)

/-- If no nonzero vector is orthogonal to all members of a family of vectors, the family contains a basis. -/
theorem exists_isUnit_of_forall_dotProduct {Q : Type} [DecidableEq n] {H : Q → n → k}
    (h : ∀ v, (∀ y, v ⬝ᵥ H y = 0) → v = 0) : ∃ β : n ↪ Q, IsUnit (Matrix.of fun u v => H (β v) u) := by
  have span : Submodule.span k (Set.range H) = ⊤ := by
    by_contra ne
    obtain ⟨f, hf, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    obtain ⟨v, rfl⟩ := (dotProductEquiv k n).surjective f
    exact hf (by rw [h v fun y => le (Submodule.subset_span ⟨y, rfl⟩), map_zero])
  obtain ⟨κ, a, inj, hspan, indep⟩ := exists_linearIndependent' k H
  let e : n ≃ κ := (Pi.basisFun k n).indexEquiv (Module.Basis.mk indep (hspan.trans span).ge)
  exact ⟨⟨a ∘ e, inj.comp e.injective⟩, Matrix.linearIndependent_cols_iff_isUnit.1 (indep.comp e e.injective)⟩

/-- Rank bound for a matrix each of whose nonzero entries is in a row from `s` or a column from `t`. -/
theorem rank_le_of_cover [Finite m] {A : Matrix m n k} {s : Finset m} {t : Finset n}
    (h : ∀ i j, A i j ≠ 0 → i ∈ s ∨ j ∈ t) : A.rank ≤ s.card + t.card := by
  classical
  have := Fintype.ofFinite m
  have split : A = (Matrix.of fun i j => if i ∈ s then A i j else 0) +
      Matrix.of fun i j => if i ∈ s then 0 else A i j := by
    ext i j
    by_cases hi : i ∈ s <;> simp [hi]
  rw [split]
  refine (rank_add_le _ _).trans (Nat.add_le_add (Matrix.rank_le_card_of_support_subset _ _ fun i hi => ?_) ?_)
  · by_contra hs
    exact hi (funext fun j => ite_eq_right hs)
  · rw [← Matrix.rank_transpose]
    refine Matrix.rank_le_card_of_support_subset _ _ fun j hj => ?_
    by_contra ht
    refine hj (funext fun i => ?_)
    by_cases hi : i ∈ s
    · exact ite_eq_left hi
    · exact (ite_eq_right hi).trans (not_not.1 fun ne => (h i j ne).elim hi ht)

/-- Over a field, every matrix decomposes into `rank` many summands, each of rank at most one. -/
theorem exists_eq_sum_rank [Fintype m] (M : Matrix m n k) :
    ∃ (β : Fin M.rank → m → k) (γ : Fin M.rank → n → k), ∀ i j, M i j = ∑ ρ, β ρ i * γ ρ j := by
  let V := Submodule.span k (Set.range M.col)
  let e := Module.finBasisOfFinrankEq k V M.rank_eq_finrank_span_cols.symm
  let v (j : n) : V := ⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨fun ρ => e ρ, fun ρ j => e.repr (v j) ρ, fun i j => ?_⟩
  have h := congrFun (congrArg Subtype.val (e.sum_repr (v j))) i
  rw [Submodule.coe_sum, Finset.sum_apply] at h
  exact h.symm.trans (Finset.sum_congr rfl fun ρ _ => mul_comm _ _)

open Finset in
/-- Summing inner products of length `|K|` over those pairs `(a, b)` that have equal labels in `C` gives a
matrix that factors through `C × K`. -/
theorem rank_le_of_eq_sum_label {R X Y A B C K : Type} [CommSemiring R] [StrongRankCondition R] [Fintype Y]
    [Fintype A] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] {M : Matrix X Y R} (f : X → B → C)
    (g : A → Y → C) (u : X → B → K → R) (v : A → Y → K → R)
    (hM : ∀ x y, M x y = ∑ a, ∑ b, if f x b = g a y then ∑ κ, u x b κ * v a y κ else 0) :
    M.rank ≤ Fintype.card C * Fintype.card K := by
  let U : Matrix X (C × K) R := .of fun x z => ∑ b, if f x b = z.1 then u x b z.2 else 0
  let V : Matrix (C × K) Y R := .of fun z y => ∑ a, if z.1 = g a y then v a y z.2 else 0
  have h : M = U * V := by
    ext x y
    simp only [hM, U, V, Matrix.mul_apply, Matrix.of_apply, mul_sum, sum_mul]
    refine .symm (sum_comm.trans (sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun b _ => ?_)))
    rw [Fintype.sum_prod_type, sum_comm]
    by_cases hab : f x b = g a y <;> simp [hab]
  rw [h, ← Fintype.card_prod]
  exact (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width

end Pke
