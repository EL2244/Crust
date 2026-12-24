import Homomorphic.Tables.Table

/-!
# Combining entries rarely errs (Lemma 7.4)

All errors in the scheme arise here. The samples that are added depend on the rows and not on the labels, so they are as likely
to be noisy as any others, and there are few of them.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset
open Matrix (of)
open scoped Matrix

theorem pr_noisy_le {η c : ℝ} (le : η ≤ c) (nonneg : 0 ≤ c) : (bernoulliBit η).pr (· ≠ 0) ≤ c := by
  rw [bernoulliBit, Law.pr_map, Law.pr_congr _ (F := (· = true)) (by decide), coin_eq_clamp,
    pr_coin (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))]
  exact max_le nonneg ((min_le_right _ _).trans le)

/-- To draw samples, draw all the rows and then all the noise. -/
theorem iid_sample {n : ℕ} (k : ℕ) (η : ℝ) (s : Str n) (κ : Type) [Finite κ] :
    (sample k η s).iid κ =
      ((fixedWeight n k).iid κ).bind fun rows => (bernoulliBits κ η).map fun e i => (rows i, rows i ⬝ᵥ s + e i) := by
  simp only [sample, Law.iid, Law.pi_bind, Law.pi_map, bernoulliBits]

variable {D : Shape} {ι : Type} [Fintype ι] {w : ℕ}

theorem value_eq (s : Key D) (c : Linear D w) : value s c = c.2 + ∑ j, dense (c.1 j) ⬝ᵥ fun q => s (j, q) := by
  simp only [value, vector, dotProduct, Fintype.sum_prod_type]

theorem weight_vector_le (c : Linear D w) : hammingNorm (vector c) ≤ D.M * w :=
  calc _ = ∑ j, hammingNorm (dense (c.1 j)) := by simp only [hammingNorm_eq_sum, Fintype.sum_prod_type, vector]; rfl
    _ ≤ _ := (sum_le_sum fun j _ => weight_dense_le (c.1 j)).trans_eq (by simp)

/-- The samples of one block that `combine` adds up, as a function of the rows. -/
def used (u : ι → F2) (rows : Fin D.m ⊕ ι → Str D.n) : Fin D.m ⊕ ι → F2 :=
  Sum.elim (reduce D.k D.ℓ (fun i => rows (.inl i)) (u ᵥ* of fun p => rows (.inr p))) u

/-- In this block the path rule succeeds, and no sample that is used is noisy. -/
structure Clean (s : Str D.n) (u : ι → F2) (x : Fin D.m ⊕ ι → Str D.n × F2) : Prop where
  light : ∀ i, hammingNorm (x i).1 ≤ D.k
  succeeds : AlwaysSucceeds D.k D.ℓ fun i => (x (.inl i)).1
  exact : ∀ i, used u (fun i => (x i).1) i ≠ 0 → (x i).2 = (x i).1 ⬝ᵥ s

/-- If every block is clean, the result is exactly right. -/
theorem value_combine (pos : 0 < D.ℓ) {s : Key D} {u : ι → F2} {x : Samples D ι} (clean : ∀ j, Clean (fun q => s (j, q)) u (x j))
    (z : ι → F2) (β : F2) : value s (combine (assemble z x) u β) = β + u ⬝ᵥ z := by
  have rows (j i) : dense (sparse D.k (x j i).1) = (x j i).1 := dense_sparse ((clean j).light i)
  have label : (combine (assemble z x) u β).2 = β + u ⬝ᵥ z + ∑ j, used u (fun i => (x j i).1) ⬝ᵥ fun i => (x j i).2 := by
    simp only [combine, assemble, rows, used, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add, mul_sum,
      sum_add_distrib]
    rw [sum_comm]
    ring
  have block (j) : dense ((combine (assemble z x) u β).1 j) = (used u fun i => (x j i).1) ᵥ* of fun i => (x j i).1 := by
    simp only [combine, assemble, rows]
    rw [dense_sparse ((clean j).succeeds.reduce (fun _ => (clean j).light _) pos _).1.le, add_comm]
    exact funext fun q => (Fintype.sum_sum_type fun i => used u (fun i => (x j i).1) i * (x j i).1 q).symm
  have same (j) : (used u (fun i => (x j i).1) ⬝ᵥ fun i => (x j i).2) =
      used u (fun i => (x j i).1) ⬝ᵥ (of fun i => (x j i).1) *ᵥ fun q => s (j, q) :=
    sum_congr rfl fun i _ => by
      by_cases unused : used u (fun i => (x j i).1) i = 0
      exacts [by simp [unused], congrArg _ ((clean j).exact i unused)]
  simp only [value_eq, label, block, same, Matrix.dotProduct_mulVec, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem pr_not_clean_le (valid : D.Valid) (s : Str D.n) (u : ι → F2) :
    (((sample D.k D.η s).iid (Fin D.m ⊕ ι)).pr fun x => ¬Clean s u x) ≤
      (pathLength D.n * D.k + 1) * hammingNorm u * D.η + D.η := by
  classical
  have pos := D.η_pos
  set bound : ℝ := (pathLength D.n * D.k + 1) * hammingNorm u * D.η
  have nonneg : 0 ≤ bound := by simp only [bound]; generalize hammingNorm u = w; positivity
  calc _ ≤ ((fixedWeight D.n D.k).iid (Fin D.m ⊕ ι)).ex fun rows =>
          bound + if ¬AlwaysSucceeds D.k D.ℓ fun i => rows (.inl i) then 1 else 0 := by
        rw [iid_sample, Law.pr_bind]
        refine Law.ex_mono_support _ fun rows mem => ?_
        have light (i) : hammingNorm (rows i) ≤ D.k :=
          ((mem_support_fixedWeight (by have := valid.wide; omega)).1 (Law.mem_support_pi.1 mem i)).le
        split_ifs with succeeds
        swap
        · exact (Law.pr_le_one _ _).trans (by linarith)
        have few : hammingNorm (used u rows) ≤ (pathLength D.n * D.k + 1) * hammingNorm u := by
          rw [hammingNorm_eq_sum, Fintype.sum_sum_type, add_one_mul, mul_assoc]
          exact Nat.add_le_add ((hammingNorm_eq_sum _).ge.trans ((succeeds.reduce (fun _ => light _) valid.ℓ_pos _).2.trans
            (Nat.mul_le_mul_left _ (weight_vecMul_le _ (fun _ => light _) u)))) (hammingNorm_eq_sum u).ge
        calc _ ≤ (bernoulliBits _ D.η).pr fun e => ∃ i ∈ ({i | used u rows i ≠ 0} : Finset _), e i ≠ 0 := by
              rw [Law.pr_map]
              refine Law.pr_mono _ fun e dirty => by_contra fun quiet => dirty ⟨light, succeeds, fun i hi => ?_⟩
              simp [show e i = 0 from by_contra fun h => quiet ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, h⟩]
          _ ≤ hammingNorm (used u rows) * D.η := Law.pr_exists_mem_le_card_mul _ _ fun i _ =>
              (Law.pr_pi_apply _ i (· ≠ 0)).trans_le (pr_noisy_le le_rfl pos.le)
          _ ≤ _ := (mul_le_mul_of_nonneg_right (by exact_mod_cast few) pos.le).trans (add_zero bound).ge
    _ ≤ _ := by
        have paths := valid.paths
        rw [Law.iid, ← Law.pi_map_comp (fun _ : Fin D.m ⊕ ι => fixedWeight D.n D.k) Sum.inl_injective, Law.pr_map] at paths
        rwa [Law.ex_add, Law.ex_const, ← Law.pr_eq, add_le_add_iff_left]

/-- The probability of error for each entry that is combined. It is about `2 k M η log n`. -/
def Shape.errorRate (D : Shape) : ℝ := D.M * (pathLength D.n * D.k + 2) * D.η

theorem Shape.errorRate_nonneg (D : Shape) : 0 ≤ D.errorRate := by have := D.η_pos; unfold Shape.errorRate; positivity

/-- **Lemma 7.4.** If `u` has weight at most `w`, then `combine` gives a ciphertext with the value `β + ⟨u, z⟩`, except with
probability `w` times the error rate. -/
theorem pr_combine_errs_le (valid : D.Valid) (s : Key D) (z u : ι → F2) (β : F2) (pos : 1 ≤ w) (few : hammingNorm u ≤ w) :
    ((table s z).pr fun T => value s (combine T u β) ≠ β + u ⬝ᵥ z) ≤ w * D.errorRate := by
  have := D.η_pos
  rw [table, Law.pr_map]
  calc _ ≤ (Law.pi fun j => (sample D.k D.η fun q => s (j, q)).iid _).pr fun x => ∃ j, ¬Clean (fun q => s (j, q)) u (x j) :=
        Law.pr_mono _ fun x wrong => not_forall.1 fun clean => wrong (value_combine valid.ℓ_pos clean z β)
    _ ≤ Fintype.card (Fin D.M) * ((pathLength D.n * D.k + 1) * hammingNorm u * D.η + D.η) :=
        Law.pr_exists_le_card_mul_const _ fun j => (Law.pr_pi_apply (fun j => (sample D.k D.η fun q => s (j, q)).iid (Fin D.m ⊕ ι)) j
          fun x => ¬Clean (fun q => s (j, q)) u x).trans_le (pr_not_clean_le valid _ u)
    _ ≤ D.M * ((pathLength D.n * D.k + 1) * w * D.η + w * D.η) := by
        rw [Fintype.card_fin]
        gcongr
        exact le_mul_of_one_le_left this.le (by exact_mod_cast pos)
    _ = _ := by unfold Shape.errorRate; ring

end Homomorphic
