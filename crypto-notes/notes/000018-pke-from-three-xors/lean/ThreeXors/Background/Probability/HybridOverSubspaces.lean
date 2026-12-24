import ThreeXors.Background.Probability.UniformOnSubspace

/-! # Triangular replacement in sums

A form of Lemma 12.23, the hybrid argument that climbs the tree of a pad. Suppose that each of several independent
summands looks uniform on its own subspace, up to leftovers in M and in the subspaces of larger rank. Then their sum
plus a uniform element of M looks uniform on the sum of all these spaces (`indist_unifOn_of_triangular`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

variable {V V' : Type} [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup V'] [Module F2 V'] [Finite V']
  {M N : Submodule F2 V}

@[simp] theorem unifOn_top : unifOn (⊤ : Submodule F2 V) = unif V :=
  law_bijective (Submodule.topEquiv (R := F2) (M := V)).bijective

/-- A linear map sends a uniform vector to a uniform element of its image. -/
theorem law_linearMap (f : V →ₗ[F2] V') : law f = unifOn f.range :=
  law_eq_unifOn f.toAddMonoidHom fun _ => ⟨fun ⟨x, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, e⟩⟩

/-- A linear map sends a uniform element of M to a uniform element of the image of M. -/
theorem unifOn_map (M : Submodule F2 V) (f : V →ₗ[F2] V') : (unifOn M).map f = unifOn (M.map f) := by
  rw [← LinearMap.range_domRestrict, ← law_linearMap]
  rfl

/-- The sum of independent uniform elements of M and N is uniform on M + N (Lemma 12.12(b)). -/
theorem unifOn_sup (M N : Submodule F2 V) :
    unifOn (M ⊔ N) = (unifOn M).bind fun u => (unifOn N).map fun v => u + v := by
  rw [← M.range_subtype, ← N.range_subtype, ← LinearMap.range_coprod, ← law_linearMap, law_prod,
    M.range_subtype, N.range_subtype]
  rfl

omit [Finite V] in
/-- A finite product of sums of subspaces is the sum of the products. -/
theorem pi_iSup {ι : Type} {J : Sort*} [Finite ι] (M : ι → J → Submodule F2 V) :
    (Submodule.pi Set.univ fun i => ⨆ j, M i j) = ⨆ j, Submodule.pi Set.univ fun i => M i j := by
  classical
  simp only [← Submodule.iSup_map_single, Submodule.map_iSup]
  exact iSup_comm

omit [Finite V] in
/-- The same for sums of two subspaces. -/
theorem pi_sup {ι : Type} [Finite ι] (M N : ι → Submodule F2 V) :
    (Submodule.pi Set.univ fun i => M i ⊔ N i) = Submodule.pi Set.univ M ⊔ Submodule.pi Set.univ N := by
  classical
  simp only [← Submodule.iSup_map_single, Submodule.map_sup, iSup_sup_eq]

/-- Lemma 12.23, for summands that depend only on their own keys. Suppose that each `G i` looks uniform on `W i`, and
differs from `R i` by an element of M plus elements of the `W j` of larger rank. Then the sum of the `R i` and a uniform
element of M looks uniform on the sum of M and all the `W i`. The summands are replaced from the largest rank down, and
each absorbs leftovers of those that remain. -/
theorem indist_unifOn_of_triangular [Bits V] [LinearBits V] {I : Type} [Fintype I] {K : I → Type} [∀ i, Finite (K i)]
    [∀ i, Nonempty (K i)] (rk : I → ℕ) {W : I → Submodule F2 V} {G R : ∀ i, K i → V} {s : ℕ} {ε : ℝ}
    (hG : ∀ i, law (G i) ≈[s, ε] unifOn (W i)) (hR : ∀ i k, R i k - G i k ∈ M ⊔ ⨆ (j) (_ : rk i < rk j), W j) :
    (law fun p : (∀ i, K i) × M => p.2.1 + ∑ i, R i (p.1 i)) ≈[s, Fintype.card I * ε] unifOn (M ⊔ ⨆ i, W i) := by
  classical
  -- In the hybrid H U, the summands in U are still real. The others have been merged with M into a uniform element of
  -- the space N U.
  let N (U : Finset I) : Submodule F2 V := M ⊔ ⨆ (j) (_ : j ∉ U), W j
  let H (U : Finset I) : Law V := (unif (∀ i, K i)).bind fun κ => (unifOn (N U)).map fun u => u + ∑ i ∈ U, R i (κ i)
  -- A step replaces a summand a of the largest rank among the real ones.
  have step (a : I) (U : Finset I) (ha : a ∉ U) (hmax : ∀ j ∈ U, rk j ≤ rk a) : H (insert a U) ≈[s, ε] H U := by
    have later : (M ⊔ ⨆ (j) (_ : rk a < rk j), W j) ≤ N (insert a U) :=
      sup_le_sup_left (biSup_mono fun j hj => by
        rw [Finset.mem_insert]
        rintro (rfl | hU)
        exacts [hj.false, (hmax j hU).not_gt hj]) _
    have split : N U = N (insert a U) ⊔ W a := by
      have : ∀ j, j ∉ U ↔ j ∉ insert a U ∨ j = a := fun j => by grind
      simp only [N, this, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, sup_assoc]
    -- Fix all keys but that of a.
    rw [show H (insert a U) = _ from unif_bind_update a _]
    refine Indist.bind _ fun κ => ?_
    have rest (c : K a) : ∑ i ∈ insert a U, R i (Function.update κ a c i) = R a c + ∑ i ∈ U, R i (κ i) := by
      rw [Finset.sum_insert ha, Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)])
    -- The uniform element absorbs the leftovers of a, so R a can be exchanged for G a.
    have swap (c : K a) : ((unifOn (N (insert a U))).map fun u => u + (R a c + ∑ i ∈ U, R i (κ i))) =
        (unifOn (N (insert a U))).map fun u => u + G a c + ∑ i ∈ U, R i (κ i) := by
      conv_rhs => rw [← unifOn_map_add (later (hR a c))]
      rw [Law.map_map]
      congr! 2 with u
      abel
    -- Now G a looks uniform on W a, which joins the uniform element.
    simp only [rest, swap]
    rw [split, unifOn_sup _ (W a), Law.bind_map]
    refine Indist.trans (.of_eq (Law.bind_comm ..)) ?_ |>.mono le_rfl (zero_add ε).le
    exact Indist.bind _ fun u => (hG a).map_shift (f := fun v => u + v + ∑ i ∈ U, R i (κ i)) (by fun_prop)
  -- The two ends of the chain are the two sides.
  have all := Indist.chain_insert rk step Finset.univ
  have first : N Finset.univ = M := by simp [N]
  have last : N ∅ = M ⊔ ⨆ i, W i := by simp [N]
  simp only [H, first, last, Finset.sum_empty, add_zero, Law.map_id, Law.bind_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at all
  rwa [law_prod]

end Pke.Keys
