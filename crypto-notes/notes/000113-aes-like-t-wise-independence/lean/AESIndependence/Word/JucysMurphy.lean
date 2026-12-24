import AESIndependence.Angles.Representation

/-!
# The largest eigenvalue of a Jucys–Murphy element

A Jucys–Murphy element is a sum of transpositions `(o i)` with a common point `o`. The paper reads its eigenvalues off a
Young diagram. We need only two consequences, and both have direct proofs. An eigenvalue above `m` requires a vector
that is symmetric in `m + 2` points. And a vector that is symmetric in just that many points gives the eigenvalue
`m + 1`.
-/

noncomputable section
namespace AESIndependence.Word
open Equiv Finset
open scoped RealInnerProductSpace

variable {α E : Type} [DecidableEq α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep (Perm α) E)

theorem mem_iff_swap_mem {A : Finset α} {i j : α} (h : i ∈ A ↔ j ∈ A) (x : α) : x ∈ A ↔ swap i j x ∈ A := by
  rw [swap_apply_def]; split_ifs <;> simp [*]

/-- The transpositions `(o i)` generate all permutations of their points. -/
theorem mem_of_swaps_mem [Finite α] {K : Subgroup (Perm α)} {o : α} {A : Finset α} (swaps : ∀ i ∈ A, swap o i ∈ K)
    {π : Perm α} (outside : ∀ x, x ≠ o → x ∉ A → π x = x) : π ∈ K := by
  let S : Set (Perm α) := {σ | σ.IsSwap ∧ σ ∈ K}
  have moved (x) (hx : π x ≠ x) : swap o x ∈ Subgroup.closure S := by
    obtain rfl | ne := eq_or_ne x o
    · rw [swap_self]; exact one_mem _
    · exact Subgroup.subset_closure ⟨⟨o, x, ne.symm, rfl⟩, swaps x (not_not.1 (mt (outside x ne) hx))⟩
  suffices π ∈ Subgroup.closure S from (Subgroup.closure_le K).2 (fun _ h => h.2) this
  refine (mem_closure_isSwap fun _ h => h.1).2 ⟨Set.toFinite _, fun x => ?_⟩
  by_cases hx : π x = x
  · exact ⟨1, hx.symm⟩
  · exact ⟨⟨_, mul_mem (moved _ (π.injective.ne hx)) (moved x hx)⟩, by simp⟩

/-- On an invariant subspace, a symmetric operator is bounded by its eigenvalues there. -/
theorem inner_le_of_eigenvalues [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] E} (symm : X.IsSymmetric) {H : Submodule ℝ E}
    {c : ℝ} (invariant : ∀ f ∈ H, X f ∈ H) (eigenvalues : ∀ a, c < a → ∀ v ∈ H, X v = a • v → v = 0) (f : E)
    (hf : f ∈ H) : ⟪f, X f⟫ ≤ c * ‖f‖ ^ 2 := by
  have hX := symm.restrict_invariant invariant
  let b := hX.eigenvectorBasis rfl
  have eigen (i) : X (b i) = hX.eigenvalues rfl i • (b i : E) := congrArg Subtype.val (hX.apply_eigenvectorBasis rfl i)
  have small (i) : hX.eigenvalues rfl i ≤ c :=
    not_lt.1 fun h => b.orthonormal.ne_zero i (Subtype.ext (eigenvalues _ h _ (b i).2 (eigen i)))
  have expand (g) (hg : g ∈ H) : ⟪f, g⟫ = ∑ i, ⟪f, b i⟫ * ⟪(b i : E), g⟫ := (b.sum_inner_mul_inner ⟨f, hf⟩ ⟨g, hg⟩).symm
  rw [← real_inner_self_eq_norm_sq, expand _ (invariant f hf), expand f hf, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← symm, eigen, real_inner_smul_left, real_inner_comm f, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (small i) (mul_self_nonneg _)

/-- The sum of the transpositions of `o` with the points of `A`. -/
def jucysMurphy (o : α) (A : Finset α) : E →ₗ[ℝ] E := ∑ i ∈ A, ρ (swap o i)

theorem jucysMurphy_apply (o : α) (A : Finset α) (f : E) : jucysMurphy ρ o A f = ∑ i ∈ A, ρ (swap o i) f :=
  LinearMap.sum_apply _ _ _

theorem map_jucysMurphy (π : Perm α) (o : α) {A B : Finset α} (image : ∀ i, i ∈ A ↔ π i ∈ B) (f : E) :
    ρ π (jucysMurphy ρ o A f) = jucysMurphy ρ (π o) B (ρ π f) := by
  rw [jucysMurphy_apply, jucysMurphy_apply, map_sum]
  exact sum_equiv π image fun i _ => by rw [← ρ.mul_apply, mul_swap_eq_swap_mul, ρ.mul_apply]

/-- If no vector of an invariant subspace is symmetric in `m + 2` points, then every Jucys–Murphy element is at most `m`
there. Otherwise take one with a larger eigenvalue and as few terms as possible. Each of its terms fixes the
eigenvector. -/
theorem inner_jucysMurphy_le {H : Submodule ℝ E} (invariant : ∀ π, ∀ f ∈ H, ρ π f ∈ H) {m : ℝ}
    (notSymmetric : ∀ o, ∀ A : Finset α, o ∉ A → m < #A → ∀ v ∈ H, (∀ i ∈ A, ρ (swap o i) v = v) → v = 0)
    (A : Finset α) : ∀ o ∉ A, ∀ f ∈ H, ⟪f, jucysMurphy ρ o A f⟫ ≤ m * ‖f‖ ^ 2 := by
  have := ρ.finite
  induction A using Finset.strongInduction with | _ A ih
  intro o ho
  have closed (f) (hf : f ∈ H) : jucysMurphy ρ o A f ∈ H :=
    jucysMurphy_apply ρ o A f ▸ H.sum_mem fun i _ => invariant _ f hf
  refine inner_le_of_eigenvalues (fun f g => by simp [jucysMurphy_apply, sum_inner, inner_sum, ρ.inner_map_left])
    closed fun a large v hv eigen => ?_
  have fixed (i) (hi : i ∈ A) : ρ (swap o i) v = v := by
    have none (b) (hb : m < b) (w) (hw : w ∈ H) (h : jucysMurphy ρ i (A.erase i) w = b • w) : w = 0 := by
      have := ih _ (erase_ssubset hi) i (notMem_erase i A) w hw
      rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
      exact not_not.1 fun w0 => hb.not_ge (le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 w0) 2))
    have hecke (w) : jucysMurphy ρ i (A.erase i) (ρ (swap o i) w) = ρ (swap o i) (jucysMurphy ρ o A w) - w := by
      rw [jucysMurphy_apply ρ o, ← add_sum_erase _ _ hi, ← jucysMurphy_apply, map_add,
        map_jucysMurphy ρ _ o (mem_iff_swap_mem (A := A.erase i) (i := o) (j := i) (by simp [ho]))]
      rw [← ρ.mul_apply, swap_mul_self]
      simp
    have commute (w) : jucysMurphy ρ i (A.erase i) (jucysMurphy ρ o A w) =
        jucysMurphy ρ o A (jucysMurphy ρ i (A.erase i) w) := by
      rw [jucysMurphy_apply ρ i, jucysMurphy_apply ρ i, map_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_of_mem_erase hj
      rw [map_jucysMurphy ρ _ o (mem_iff_swap_mem (iff_of_true hi hj)),
        swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi ho).symm (ne_of_mem_of_not_mem hj ho).symm]
    -- The transposed vector has the same eigenvalue, and so the difference would have the eigenvalue `a + 1`.
    have eigen' : jucysMurphy ρ o A (ρ (swap o i) v) = a • ρ (swap o i) v :=
      sub_eq_zero.1 <| none a large _ (H.sub_mem (closed _ (invariant _ v hv)) (H.smul_mem a (invariant _ v hv))) <| by
        simp only [map_sub, map_smul, commute, hecke, eigen, smul_sub]; abel
    have back := hecke (ρ (swap o i) v)
    simp only [eigen', map_smul, ← ρ.mul_apply, swap_mul_self, ρ.one_apply] at back
    exact sub_eq_zero.1 <| none (a + 1) (by linarith) _ (H.sub_mem (invariant _ v hv) hv) <| by
      simp only [map_sub, map_smul, back, hecke, eigen, smul_sub, add_smul, one_smul]; abel
  by_contra v0
  rw [jucysMurphy_apply, sum_congr rfl fixed, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← sub_eq_zero, ← sub_smul] at eigen
  exact v0 (notSymmetric o A ho (by linarith [(smul_eq_zero.1 eigen).resolve_right v0]) v hv fixed)

/-- Let `v` be symmetric in the points of `C` and in the other points, and let no vector be symmetric in more points
than those others. Then the sum of all `(o i)`, the identity included, has their number as an eigenvalue. -/
theorem exists_eigenvector_jucysMurphy [Fintype α] {H : Submodule ℝ E} (invariant : ∀ π, ∀ f ∈ H, ρ π f ∈ H)
    {C : Finset α} (small : 2 * #C ≤ #Cᶜ) (notSymmetric : ∀ i ∈ C, ∀ w ∈ H, (∀ j ∈ Cᶜ, ρ (swap i j) w = w) → w = 0)
    {v : E} (hv : v ∈ H) (v0 : v ≠ 0) (symmetric : ∀ i j, (i ∈ C ↔ j ∈ C) → ρ (swap i j) v = v) {o : α} (ho : o ∉ C) :
    ∃ w ∈ H, w ≠ 0 ∧ jucysMurphy ρ o univ w = (#Cᶜ : ℝ) • w := by
  have closed (i A) : jucysMurphy ρ i A v ∈ H := jucysMurphy_apply ρ i A v ▸ H.sum_mem fun _ _ => invariant _ v hv
  have halves (i) : jucysMurphy ρ i univ v = jucysMurphy ρ i C v + jucysMurphy ρ i Cᶜ v := by
    simp only [jucysMurphy_apply, sum_add_sum_compl]
  have same (i) (A : Finset α) (h : ∀ j ∈ A, (i ∈ C ↔ j ∈ C)) : jucysMurphy ρ i A v = (#A : ℝ) • v := by
    rw [jucysMurphy_apply, sum_congr rfl fun j hj => symmetric i j (h j hj), sum_const, Nat.cast_smul_eq_nsmul]
  -- Made symmetric in one more point, `v` becomes zero.
  have harmonic (i) (hi : i ∈ C) : v + jucysMurphy ρ i Cᶜ v = 0 := by
    have : jucysMurphy ρ i (insert i Cᶜ) v = 0 := notSymmetric i hi _ (closed _ _) fun k hk => by
      rw [mem_compl] at hk
      rw [jucysMurphy_apply, map_sum]
      refine sum_equiv (swap i k) (mem_iff_swap_mem (by simp [hk])) fun j hj => ?_
      by_cases ji : j = i
      · simp [ji, symmetric i i, -swap_self]
      by_cases jk : j = k
      · rw [jk, ← ρ.mul_apply, swap_mul_self, ρ.one_apply, swap_apply_right, symmetric i i .rfl]
      have hj : j ∉ C := by simpa [ji] using hj
      have braid : swap i k * swap i j = swap i j * swap j k := by
        rw [mul_swap_eq_swap_mul (swap i j) j k, swap_apply_right,
          swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hk).symm (Ne.symm jk)]
      rw [swap_apply_of_ne_of_ne ji jk, ← ρ.mul_apply, braid, ρ.mul_apply, symmetric j k (by tauto)]
    rwa [jucysMurphy_apply, sum_insert (by simpa), symmetric i i Iff.rfl, ← jucysMurphy_apply] at this
  have first : jucysMurphy ρ o univ v = jucysMurphy ρ o C v + (#Cᶜ : ℝ) • v := by
    rw [halves, same o Cᶜ (by simp +contextual [ho])]
  have second : jucysMurphy ρ o univ (jucysMurphy ρ o C v) = (#C - 1 : ℝ) • jucysMurphy ρ o C v := by
    rw [jucysMurphy_apply ρ o C, map_sum, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := map_jucysMurphy ρ (swap o i) i (A := univ) (B := univ) (by simp) v
    rw [swap_apply_right, halves, same i C (by tauto), eq_neg_of_add_eq_zero_right (harmonic i hi)] at this
    rw [← this, map_add, map_smul, map_neg, sub_smul, one_smul, sub_eq_add_neg]
  refine ⟨(#Cᶜ - #C + 1 : ℝ) • v + jucysMurphy ρ o C v, H.add_mem (H.smul_mem _ hv) (closed o C), fun zero => ?_, ?_⟩
  · have short : ‖jucysMurphy ρ o C v‖ ≤ #C * ‖v‖ := by
      rw [jucysMurphy_apply]; exact (norm_sum_le _ _).trans (by simp)
    rw [eq_neg_of_add_eq_zero_right zero, norm_neg, norm_smul] at short
    have := (le_abs_self _).trans (le_of_mul_le_mul_right short (norm_pos_iff.2 v0))
    have : (2 * #C : ℝ) ≤ #Cᶜ := mod_cast small
    linarith
  · rw [map_add, map_smul, first, second]; module

end AESIndependence.Word
