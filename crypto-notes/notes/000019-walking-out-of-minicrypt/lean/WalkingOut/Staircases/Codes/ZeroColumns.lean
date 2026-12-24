import WalkingOut.Staircases.Codes.Relations

/-!
# A uniform code rarely has a zero column

Column `j` is zero exactly if the `j`-th unit vector lies in the dual code. By symmetry all nonzero words are equally
likely to do so, and the dual contains only a fraction `q^(-k)` of all words.
-/

namespace WalkingOut.CodeStaircase
open Finset Matrix LinearCode
open scoped Classical RightActions
variable {F : Type} [Field F] {n k : ℕ} {u w : Fin n → F}

/-- An invertible matrix can take any nonzero word to any other. -/
theorem exists_mulVec_eq (hu : u ≠ 0) (hw : w ≠ 0) : ∃ g : GL (Fin n) F, g.val *ᵥ u = w := by
  have full {v : Fin n → F} (nonzero : v ≠ 0) : (replicateCol Unit v).rank = Fintype.card Unit :=
    (replicateRow Unit v).rank_transpose.trans (LinearIndependent.rank_matrix (linearIndependent_unique_iff.2 nonzero))
  obtain ⟨g, invertible, maps⟩ := SearchToDecision.exists_unit_mul_eq (full hu) (full hw)
  exact ⟨invertible.unit, funext fun i => congrFun₂ maps i ()⟩

variable [Fintype F] [Fact (k ≤ n)]

/-- No word is less likely than a given nonzero one to lie in the dual of a uniform code. -/
theorem pr_mem_dual_le_pr_mem_dual (nonzero : u ≠ 0) (w : Fin n → F) :
    ((unif (Code F n k)).pr fun x => u ∈ dual x.words) ≤ (unif (Code F n k)).pr fun x => w ∈ dual x.words := by
  obtain rfl | other := eq_or_ne w 0
  · exact Law.pr_mono _ fun _ _ => zero_mem _
  obtain ⟨g, rfl⟩ := exists_mulVec_eq nonzero other
  rw [← pr_unif_equiv (MulAction.toPerm (MulOpposite.op g))]
  exact Law.pr_mono _ fun _ => mem_dual_smul.1

/-- A nonzero word lies in the dual of a uniform code with probability at most `q^(-k)`. -/
theorem pr_mem_dual_le (nonzero : u ≠ 0) :
    ((unif (Code F n k)).pr fun x => u ∈ dual x.words) ≤ 1 / (Fintype.card F : ℝ) ^ k := by
  set q := (Fintype.card F : ℝ)
  have pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have card_dual (x : Code F n k) : #{w | w ∈ dual x.words} = Fintype.card F ^ (n - k) := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := dual x.words), ← dim, dim_dual,
      x.dimension, Fintype.card_fin]
  refine le_of_mul_le_mul_left ?_ (pow_pos pos n)
  calc q ^ n * (unif (Code F n k)).pr fun x => u ∈ dual x.words
    _ ≤ ∑ w, (unif (Code F n k)).pr fun x => w ∈ dual x.words := by
      simpa using sum_le_sum fun w (_ : w ∈ univ) => pr_mem_dual_le_pr_mem_dual (k := k) nonzero w
    _ = q ^ (n - k) := by simp [← Law.ex_card_filter, card_dual, q]
    _ = q ^ n * (1 / q ^ k) := by rw [pow_sub₀ q pos.ne' Fact.out, one_div]

/-- A uniform code has a zero column with probability at most `n q^(-k)`. -/
theorem pr_hasZeroColumn_le : ((unif (Code F n k)).pr fun x => hasZeroColumn x) ≤ n / (Fintype.card F : ℝ) ^ k :=
  calc (unif (Code F n k)).pr fun x => hasZeroColumn x
    _ ≤ (unif (Code F n k)).pr fun x => ∃ j, Pi.single j 1 ∈ dual x.words :=
      Law.pr_mono _ fun x zero => (hasZeroColumn_iff.1 zero).imp fun j column v word => by simpa using column v word
    _ ≤ Fintype.card (Fin n) * (1 / (Fintype.card F : ℝ) ^ k) :=
      Law.pr_exists_le_card_mul_const _ fun j => pr_mem_dual_le (by simp)
    _ = n / (Fintype.card F : ℝ) ^ k := by rw [Fintype.card_fin, mul_one_div]

end WalkingOut.CodeStaircase
