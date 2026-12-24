import RigidMatrices.Decomposition.Sparse

/-!
# A matrix with no decomposition is rigid

If few changes lower the rank, then few rows and columns are crowded with changes. Moving these into the part of low
rank leaves a sparse matrix.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {F : Type} [Field F] {m n r s : ℕ} {M L : Square n F}

theorem Rigid.mono {r r' t t' : ℝ} (h : Rigid M r t) (hr : r' ≤ r) (ht : t' ≤ t) : Rigid M r' t' :=
  fun L rank => ht.trans_lt (h L (rank.trans hr))

open Classical in
theorem changes_eq_sum (M L : Square n F) : changes M L = ∑ u, #{v | M u v ≠ L u v} := by
  simp only [changes, hammingDist, card_filter, Fintype.sum_prod_type_right]
  rfl

theorem changes_transpose (M L : Square n F) : changes Mᵀ Lᵀ = changes M L := by
  simp only [changes_eq_sum, card_filter]
  exact sum_comm

open Classical in
/-- With `r * s` changes, at most `r` rows have more than `s` of them. -/
theorem few_crowded_rows (few : changes M L ≤ r * s) :
    ∃ crowded : Finset (Fin n), #crowded ≤ r ∧ ∀ u ∉ crowded, #{v | M u v ≠ L u v} ≤ s := by
  let crowded : Finset (Fin n) := {u | s < #{v | M u v ≠ L u v}}
  refine ⟨crowded, ?_, fun u hu => by simpa [crowded] using hu⟩
  have : #crowded * (s + 1) ≤ r * (s + 1) :=
    calc #crowded * (s + 1) = ∑ _u ∈ crowded, (s + 1) := by simp
      _ ≤ ∑ u ∈ crowded, #{v | M u v ≠ L u v} := sum_le_sum fun u hu => (mem_filter.1 hu).2
      _ ≤ changes M L := changes_eq_sum M L ▸ sum_le_sum_of_subset (subset_univ _)
      _ ≤ r * (s + 1) := few.trans (Nat.mul_le_mul_left r s.le_succ)
  exact Nat.le_of_mul_le_mul_right this s.succ_pos

theorem Decomposable.of_changes (rank : L.rank ≤ r) (few : changes M L ≤ r * s) : Decomposable (3 * r) s M := by
  classical
  obtain ⟨rows, fewRows, otherRows⟩ := few_crowded_rows few
  obtain ⟨columns, fewColumns, otherColumns⟩ := few_crowded_rows ((changes_transpose M L).trans_le few)
  let S : Square n F := .of fun u v => if u ∉ rows ∧ v ∉ columns then M u v - L u v else 0
  let inRows : Square n F := .of fun u v => if u ∈ rows then M u v - L u v else 0
  let inColumns : Square n F := .of fun u v => if u ∉ rows ∧ v ∈ columns then M u v - L u v else 0
  have split : M - S = L + inRows + inColumns := by
    ext u v
    by_cases hu : u ∈ rows <;> by_cases hv : v ∈ columns <;> simp [S, inRows, inColumns, hu, hv]
  refine ⟨S, ⟨fun u => ?_, fun v => ?_⟩, ?_⟩
  · by_cases hu : u ∈ rows
    · exact ⟨∅, by simp, by simp [S, hu]⟩
    · exact ⟨_, otherRows u hu, by simp +contextual [S]⟩
  · by_cases hv : v ∈ columns
    · exact ⟨∅, by simp, by simp [S, hv]⟩
    · exact ⟨_, otherColumns v hv, fun u same => by
        simp [S, show M u v = L u v from not_not.1 fun ne => same (mem_filter.2 ⟨mem_univ _, ne⟩)]⟩
  · have : inRows.rank ≤ #rows := rank_le_card_of_row_eq_zero _ fun u hu => by ext v; simp [inRows, hu]
    have : inColumns.rank ≤ #columns := rank_le_card_of_col_eq_zero _ fun v hv u => by simp [inColumns, hv]
    have := rank_add_le (L + inRows) inColumns
    have := rank_add_le L inRows
    rw [split]
    omega

/-- **Row-column rigidity.** A matrix with no `(3r, s)`-decomposition has rigidity above `r s` at rank `r`. -/
theorem rigid_of_not_decomposable (h : ¬Decomposable (3 * r) s M) : Rigid M r (r * s) := fun L rank =>
  lt_of_not_ge fun few => h (.of_changes (L := L) (by exact_mod_cast rank) (by exact_mod_cast few))

/-- A matrix is as rigid as any of its submatrices. -/
theorem Rigid.of_submatrix {r t : ℝ} {f : Fin m → Fin n} (injective : Function.Injective f)
    (h : Rigid (M.submatrix f f) r t) : Rigid M r t := fun L rank => by
  classical
  have fewer : changes (M.submatrix f f) (L.submatrix f f) ≤ changes M L :=
    card_le_card_of_injOn (Prod.map f f) (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
      (injective.prodMap injective).injOn
  exact (h (L.submatrix f f) (le_trans (by exact_mod_cast rank_submatrix_le L f f) rank)).trans_le
    (by exact_mod_cast fewer)

theorem Decomposable.of_card_le (le : n ≤ s) : Decomposable r s M :=
  ⟨M, ⟨fun _ => ⟨univ, by simpa, by simp⟩, fun _ => ⟨univ, by simpa, by simp⟩⟩, by simp⟩

/-! ## Change of field -/

theorem Decomposable.sum {ι : Type} {M : ι → Square n F} (I : Finset ι) (h : ∀ i, Decomposable r s (M i)) :
    Decomposable (#I * r) (#I * s) (∑ i ∈ I, M i) := by
  choose S sparse rank using h
  refine ⟨∑ i ∈ I, S i, .sum I fun i _ => sparse i, ?_⟩
  rw [← sum_sub_distrib]
  exact (rank_sum_le _ _).trans ((sum_le_sum fun i _ => rank i).trans_eq (by simp))

/-- **Change of field.** A matrix over an extension of degree `d` is decomposed by decomposing its `d` coordinates. -/
theorem Decomposable.of_coordinates {K : Type} [Field K] [Algebra F K] {d : ℕ} (θ : Module.Basis (Fin d) F K)
    {M : Square n K} (h : ∀ i, Decomposable r s (M.map fun x => θ.repr x i)) : Decomposable (d * r) (d * s) M := by
  have term i : Decomposable r s (θ i • (M.map fun x => θ.repr x i).map (algebraMap F K)) := by
    obtain ⟨S, A, B, sparse, e⟩ := iff_factors.1 (h i)
    refine iff_factors.2 ⟨θ i • S.map (algebraMap F K), θ i • A.map (algebraMap F K), B.map (algebraMap F K),
      sparse.of_support fun u v zero => by simp [zero], ?_⟩
    rw [e]
    ext u v
    simp [Matrix.mul_apply, mul_add]
  have total : ∑ i, θ i • (M.map fun x => θ.repr x i).map (algebraMap F K) = M := by
    ext u v
    rw [Matrix.sum_apply, ← θ.sum_repr (M u v)]
    exact sum_congr rfl fun i _ => (mul_comm ..).trans (Algebra.smul_def _ (θ i)).symm
  have := Decomposable.sum univ term
  rwa [total, card_univ, Fintype.card_fin] at this

end RigidMatrices
