import Lueck.Graphs.Balls
import Lueck.Nullity.Basic
import Lueck.Nullity.Chains
import Lueck.Sanity.Covers

/-!
# Tests of the definitions

Nothing else uses these facts. They tie the nullity to the group algebra of the quotient, and show that the definitions
give the expected answers in familiar cases.
-/

noncomputable section

open Filter Module Topology

namespace Lueck

section Nullity

variable {k Γ I J : Type*} [Field k] [Group Γ] [Fintype J] (N : Subgroup Γ) [N.Normal] [N.FiniteIndex]

/-- The nullity is the dimension of the kernel of `b ↦ M b`, on columns over the group algebra of `Γ ⧸ N`. -/
theorem nullity_eq_mulVec (M : Matrix I J (MonoidAlgebra k Γ)) : nullity M N = finrank k (LinearMap.ker
    (Matrix.mulVecBilin k k (M.map (MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' N))))) := by
  let e : (J → MonoidAlgebra k (Γ ⧸ N)) ≃ₗ[k] (J → Γ ⧸ N → k) := .piCongrRight fun _ =>
    (MonoidAlgebra.coeffLinearEquiv k).trans <|
      (Finsupp.linearEquivFunOnFinite k k _).trans (.funCongrLeft k k (.inv _))
  have product (x : MonoidAlgebra k Γ) (b : MonoidAlgebra k (Γ ⧸ N)) (g : Γ ⧸ N) :
      (MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' N) x * b).coeff g⁻¹ = pair x fun γ => b.coeff (g * γ)⁻¹ := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, pair_add]
    | single γ c => simp [MonoidAlgebra.coeff_single_mul_apply]
  refine (LinearEquiv.finrank_eq (e.ofSubmodules _ _ ?_)).symm
  rw [Submodule.map_equiv_eq_comap_symm]
  ext f
  obtain ⟨b, rfl⟩ := e.surjective f
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, e.symm_apply_apply]
  rw [mem_kernel, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => (MonoidAlgebra.ext_iff.trans Finsupp.ext_iff).trans <|
    (Equiv.inv _).surjective.forall.trans (forall_congr' fun g => Eq.congr_left ?_)
  simp only [Matrix.mulVecBilin_apply, Matrix.mulVec, dotProduct, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ => product ..

/-- A tuple over the group algebra of a finite group is its family of coefficients. -/
def coefficients (k Q T : Type*) [Field k] [Finite Q] : (T → MonoidAlgebra k Q) ≃ₗ[k] (T × Q → k) :=
  (LinearEquiv.piCongrRight fun _ => (MonoidAlgebra.coeffLinearEquiv k).trans
    (Finsupp.linearEquivFunOnFinite k k Q)).trans (LinearEquiv.curry k k T Q).symm

/-- The rank of `v ↦ v M`, on rows over the group algebra of `Γ ⧸ N`, and the nullity add up to the number of unknowns
on all the sheets. -/
theorem rank_vecMul_add_nullity [Fintype I] (M : Matrix I J (MonoidAlgebra k Γ)) :
    finrank k (LinearMap.range
      ((M.map (MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' N))).vecMulLinear.restrictScalars k)) +
      nullity M N = Fintype.card J * N.index := by
  classical
  let _ := Fintype.ofFinite (Γ ⧸ N)
  have product (v : MonoidAlgebra k (Γ ⧸ N)) (x : MonoidAlgebra k Γ) (g' : Γ ⧸ N) :
      (v * MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' N) x).coeff g' =
        ∑ g, v.coeff g * pair x fun γ => if g * γ = g' then 1 else 0 := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, pair_add,
        Finset.sum_add_distrib]
    | single γ c => simp [MonoidAlgebra.coeff_mul_single_apply, ← eq_mul_inv_iff_mul_eq]
  let A := M.map (MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' N))
  have square : (coefficients k _ J).toLinearMap ∘ₗ A.vecMulLinear.restrictScalars k =
      (matrixAt M N).transpose.mulVecLin ∘ₗ (coefficients k _ I).toLinearMap := by
    refine LinearMap.ext fun v => funext fun (j, g') => ?_
    change (∑ i, v i * A i j).coeff g' = ∑ x, matrixAt M N x (j, g') * (v x.1).coeff x.2
    simp only [A, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type, Matrix.map_apply, product,
      matrixAt, Matrix.of_apply, mul_comm]
  rw [← rank_add_nullity M N, ← Matrix.rank_transpose, Matrix.rank, ← (coefficients k _ I).range_comp, ← square,
    LinearMap.range_comp, LinearEquiv.finrank_map_eq]

/-- With no equations, there are as many solutions per sheet as unknowns. -/
theorem normalizedNullity_zero : normalizedNullity (0 : Matrix I J (MonoidAlgebra k Γ)) N = Fintype.card J := by
  let _ := Fintype.ofFinite (Γ ⧸ N)
  have count := rank_add_nullity (0 : Matrix I J (MonoidAlgebra k Γ)) N
  rw [show matrixAt (0 : Matrix I J (MonoidAlgebra k Γ)) N = 0 by ext; simp [matrixAt],
    Matrix.rank_zero, zero_add] at count
  rw [normalizedNullity, count, Nat.cast_mul, mul_div_cancel_right₀ _ (index_cast_pos N).ne']

omit [N.FiniteIndex] in
/-- A function on `Γ ⧸ N` that no generator moves is constant. -/
theorem constant_of_invariant {s : I → Γ} (generates : Subgroup.closure (Set.range s) = ⊤) {V : Type*} {f : Γ ⧸ N → V}
    (h : ∀ i g, f (g * s i) = f g) (g : Γ ⧸ N) : f g = f 1 := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  suffices ∀ g, f (g * γ) = f g by simpa using this 1
  induction generates.ge (Subgroup.mem_top γ) using Subgroup.closure_induction with
  | mem _ mem => exact mem.elim fun i e => e ▸ h i
  | one => simp
  | mul _ _ _ _ first second => simp [← mul_assoc, first, second]
  | inv γ _ ih => exact fun g => by simpa using (ih (g * (γ : Γ ⧸ N)⁻¹)).symm

omit [N.FiniteIndex] in
/-- If the elements `s i` generate the group, the equations `(s i - 1) f = 0` have just one independent solution on
every cover. -/
theorem nullity_generators {s : I → Γ} (generates : Subgroup.closure (Set.range s) = ⊤) :
    nullity (Matrix.of fun i (_ : Unit) => MonoidAlgebra.of k Γ (s i) - 1) N = 1 := by
  refine .trans (LinearEquiv.ofEq _ (k ∙ 1) (le_antisymm (fun f hf => ?_) ?_)).finrank_eq
    (finrank_span_singleton one_ne_zero)
  · have constant := constant_of_invariant N generates (f := f ()) fun i g => by
      simpa [pair_add, sub_eq_add_neg, MonoidAlgebra.one_def, add_neg_eq_zero] using mem_kernel.1 hf i g
    exact Submodule.mem_span_singleton.2 ⟨f () 1, funext₂ fun _ g => (mul_one _).trans (constant g).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2
      (mem_kernel.2 (by simp [pair_add, sub_eq_add_neg, MonoidAlgebra.one_def]))

/-- For a finite group the limit does not depend on the chain, since every chain ends at the trivial subgroup. -/
theorem hasLimit_of_finite [Finite Γ] (M : Matrix I J (MonoidAlgebra k Γ)) (c : ResidualChain Γ) :
    HasLimit M c (normalizedNullity M ⊥) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_all.2 c.eventually_eq_one] with n h
  simp only [(Subgroup.eq_bot_iff_forall _).2 h]

/-- For an infinite group, the equations `(s i - 1) f = 0` have the limit 0 along every chain. -/
theorem hasLimit_generators [Infinite Γ] {s : I → Γ} (generates : Subgroup.closure (Set.range s) = ⊤)
    (c : ResidualChain Γ) : HasLimit (Matrix.of fun i (_ : Unit) => MonoidAlgebra.of k Γ (s i) - 1) c 0 := by
  simp only [HasLimit, normalizedNullity, nullity_generators _ generates]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp c.tendsto_index)

end Nullity

/-- A point has the Betti numbers `1, 0, 0, …`. -/
theorem betti_point (k : Type) [Field k] (i : ℕ) : betti k i (.of Unit) = if i = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    exact ((AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace _ _ _).trans
      (CategoryTheory.Limits.coproductUniqueIso _)).toLinearEquiv.finrank_eq.trans (finrank_self k)
  · have := ModuleCat.subsingleton_of_isZero
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ i (ModuleCat.of k k) (.of Unit) h)
    exact finrank_zero_of_subsingleton

/-- Balls tell graphs apart: a vertex with a neighbour does not look like an isolated one. -/
theorem not_sameBall_bot {V : Type} {G : SimpleGraph V} {v w : V} (h : G.Adj v w) :
    ¬SameBall 1 G v (⊥ : SimpleGraph Unit) () := fun ⟨e, _⟩ =>
  h.ne <| congrArg Subtype.val <| e.injective <|
    Subsingleton.elim (e ⟨v, by simp⟩) (e ⟨w, mem_ball_succ.2 ⟨h.toWalk, le_rfl⟩⟩)

/-- A single edge that carries the integer `a`. -/
abbrev edge (a : ℤ) : WeightedGraph where
  Vertex := Fin 2
  graph := ⊤
  weight _ _ := a
  weight_symm _ _ := rfl

/-- An edge and a single vertex do not have the same local limit. -/
theorem not_sameLocalLimit :
    ¬SameLocalLimit (fun _ => (edge 1).toFiniteGraph) fun _ => { Vertex := Unit, graph := ⊥ } := by
  intro h
  obtain ⟨x, first, second⟩ := h 1 Unit ⊥ ()
  have same := (tendsto_const_nhds_iff.1 first).trans (tendsto_const_nhds_iff.1 second).symm
  have none : IsEmpty {v // SameBall 1 (edge 1).graph v (⊥ : SimpleGraph Unit) ()} :=
    ⟨fun ⟨v, hv⟩ => not_sameBall_bot (G := (⊤ : SimpleGraph (Fin 2))) (w := v + 1) (by fin_cases v <;> decide) hv⟩
  have all : Nonempty {v // SameBall 1 (⊥ : SimpleGraph Unit) v (⊥ : SimpleGraph Unit) ()} := ⟨(), .refl, rfl⟩
  simp [FiniteGraph.frequency, Nat.card_pos.ne'] at same

/-- Balls tell the integers on the edges apart. -/
theorem sameWeightedBall_edge (a b : ℤ) (v : Fin 2) :
    SameWeightedBall 1 (edge a).graph (edge a).weight v (edge b).graph (edge b).weight v ↔ b = a :=
  have adj : (⊤ : SimpleGraph (Fin 2)).Adj v (v + 1) := by revert v; decide
  ⟨fun ⟨_, _, h⟩ => h ⟨v, by simp⟩ ⟨v + 1, mem_ball_succ.2 ⟨adj.toWalk, le_rfl⟩⟩ adj,
    fun h => ⟨.refl, rfl, fun _ _ _ => h⟩⟩

/-- An edge has full rank modulo `p`, unless `p` divides its integer. -/
theorem normalizedRank_edge (a : ℤ) (p : ℕ) [Fact p.Prime] :
    (edge a).normalizedRank p = if (a : ZMod p) = 0 then 0 else 1 := by
  have entries : (edge a).normalizedRank p = ((!![0, a; a, 0] : Matrix _ _ (ZMod p)).rank : ℝ) / 2 := by
    rw [WeightedGraph.normalizedRank]
    congr 3
    · ext v w; fin_cases v <;> fin_cases w <;> simp [edge]
    · simp [edge]
  rw [entries]
  split_ifs with h
  · rw [h, show (!![0, 0; 0, 0] : Matrix _ _ (ZMod p)) = 0 by ext v w; fin_cases v <;> fin_cases w <;> rfl]
    simp
  · rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [h]))]
    simp

end Lueck
