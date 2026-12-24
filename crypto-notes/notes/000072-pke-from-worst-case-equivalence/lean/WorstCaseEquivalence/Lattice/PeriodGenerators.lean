import WorstCaseEquivalence.Background.Subspaces
import WorstCaseEquivalence.Lattice.DualLattice

/-!
# Generators of the lattice of periods (Lemma 7.5)

To draw a random point, generators are as good as a basis, so no Hermite normal form is needed. Write matrices as integer
combinations of the set `Γ` that spans the group. The coefficients of the equations are then a subspace modulo `q`, which
linear algebra finds.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Matrix PermGroups

section Mathematics
variable {n q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] [Coded ι]

/-- Generators of the integer vectors that lie in `V` modulo `q`. -/
private def lifts (V : Submodule (𝔽 q) (ι → 𝔽 q)) (j : ι ⊕ ι) (i : ι) : ℤ :=
  j.elim (fun j => if j = i then (q : ℤ) else 0) fun j => ((generatorMatrix V j i).val : ℤ)

private theorem lifts_mem (V : Submodule (𝔽 q) (ι → 𝔽 q)) : ∀ j, (fun i => (lifts V j i : 𝔽 q)) ∈ V
  | .inl j => by convert V.zero_mem using 2; simp [lifts]
  | .inr j => by simpa [lifts] using generatorMatrix_mem V j

private theorem mem_span_lifts {V : Submodule (𝔽 q) (ι → 𝔽 q)} {c : ι → ℤ} (h : (fun i => (c i : 𝔽 q)) ∈ V) :
    c ∈ Submodule.span ℤ (Set.range (lifts V)) := by
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((span_generatorMatrix V).ge h)
  choose y hy using fun i => (CharP.intCast_eq_zero_iff (𝔽 q) q (c i - ∑ j, (x j).val * lifts V (.inr j) i)).1 <| by
    simpa [lifts, sub_eq_zero] using (congrFun hx i).symm
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨Sum.elim y fun j => (x j).val, funext fun i => ?_⟩
  rw [eq_add_of_sub_eq (hy i), mul_comm]
  simp [lifts]

variable (R : Type) [CommRing R] (Γ : Finset (Perm (Fin n))) (D₁ D₂ : LinearCode (𝔽 q) (Fin n))

private def combination : (Γ → R) →ₗ[R] Square R n := Fintype.linearCombination R fun g => permMatrix R g.1

private theorem combination_apply (c : Γ → R) : combination R Γ c = of fun i j => ∑ g : Γ, if i = g.1 j then c g else 0 := by
  ext i j
  simp [combination, Fintype.linearCombination_apply, Matrix.sum_apply, permMatrix_apply]

/-- The coefficients of the equations. -/
private def relations : Submodule (𝔽 q) (Γ → 𝔽 q) := (equations ⊤ D₁ D₂).comap (combination _ Γ)

variable (q) in
private def dualPoint : (Γ → ℤ) →ₗ[ℤ] Square ℚ n :=
  AddMonoidHom.toIntLinearMap (.mk' (fun c => (q : ℚ)⁻¹ • castMatrix ℚ (combination ℤ Γ c)) (by simp))

variable {R Γ D₁ D₂} {G : Subgroup (Perm (Fin n))}

private theorem combination_mem (subset : ∀ g ∈ Γ, g ∈ G) (c : Γ → R) : combination R Γ c ∈ groupAlgebra R G := by
  rw [combination, Fintype.linearCombination_apply]
  exact sum_mem fun g _ => Subalgebra.smul_mem _ (groupAlgebra.perm_mem (subset g.1 g.2)) _

private theorem mem_dualLattice_iff (hΓ : Spans Γ G) {ξ : Square ℚ n} :
    ξ ∈ dualLattice G D₁ D₂ ↔ ∃ c : Γ → ℤ, (fun g => (c g : 𝔽 q)) ∈ relations Γ D₁ D₂ ∧ dualPoint q Γ c = ξ := by
  have iff (c : Γ → ℤ) :
      castMatrix (𝔽 q) (combination ℤ Γ c) ∈ equations G D₁ D₂ ↔ (fun g => (c g : 𝔽 q)) ∈ relations Γ D₁ D₂ := by
    rw [show castMatrix (𝔽 q) (combination ℤ Γ c) = combination _ Γ fun g => (c g : 𝔽 q) by ext; simp [combination_apply]]
    exact ⟨fun h => ⟨combination_mem (by simp) _, h.2⟩, fun h => ⟨combination_mem hΓ.subset _, h.2⟩⟩
  refine ⟨fun ⟨Y, hY, h, eq⟩ => ?_, fun ⟨c, h, eq⟩ => ⟨_, combination_mem hΓ.subset c, (iff c).2 h, eq⟩⟩
  obtain ⟨c, rfl⟩ := hΓ.mem_iff.1 hY
  exact ⟨c, (iff c).1 h, eq⟩

private theorem span_generators (hΓ : Spans Γ G) (E : Square ℚ n) : Submodule.span ℤ (Set.range fun j : Γ × (Γ ⊕ Γ) =>
    characterValue G E j.1.1 * dualPoint q Γ (lifts (relations Γ D₁ D₂) j.2)) = periodLattice G E D₁ D₂ := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j =>
    characterValue_mul_mem (hΓ.subset _ j.1.2) ((mem_dualLattice_iff hΓ).2 ⟨_, lifts_mem _ _, rfl⟩))) (Submodule.span_le.2 ?_)
  rintro _ ⟨h, hh, ξ, hξ, rfl⟩
  obtain ⟨c, hc, rfl⟩ := (mem_dualLattice_iff hΓ).1 hξ
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (mem_span_lifts hc)
  obtain ⟨y, hy⟩ := (hΓ.mem_iff (R := ℤ)).1 (groupAlgebra.perm_mem hh)
  have expand : characterValue G E h = ∑ g, y g • characterValue G E g.1 := by
    simp only [characterValue, ← classAverageMap_apply, ← castMatrix_permMatrix (R := ℚ), ← hy, map_sum, map_zsmul,
      Finset.smul_sum, smul_comm (frameRatio G E)]
  simp only [expand, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine sum_mem fun j _ => sum_mem fun g _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(g, j), rfl⟩))

end Mathematics

variable {α : Type} {e : α → Tree} {n q : α → ℕ} [∀ a, Fact (q a).Prime] {G : ∀ a, Subgroup (Perm (Fin (n a)))}
  {Γ : ∀ a, Finset (Perm (Fin (n a)))} {D₁ D₂ : ∀ a, LinearCode (𝔽 (q a)) (Fin (n a))}

private theorem ptime_relations (hn : PTime e n) (hq : BTime e q) (hΓ : PTime e Γ) (h₁ : PTime e D₁) (h₂ : PTime e D₂) :
    PTime e fun a => relations (Γ a) (D₁ a) (D₂ a) := by
  have hF := pfield_primeField hq
  have add := hF.add
  have mul := hF.mul
  have listed := Listed.coeFinset hΓ
  obtain ⟨M, hM, span⟩ : ∃ M : ∀ a, Square (𝔽 (q a)) (n a), PTime e M ∧ ∀ a, Submodule.span _ (Set.range fun i => M a i) = D₂ a :=
    ⟨_, ptime_generatorMatrix h₂, fun _ => span_generatorMatrix _⟩
  let v a (j : Fin (n a) ⊕ Fin (n a)) : Fin (n a) → 𝔽 (q a) := j.elim (fun i => Pi.single i 1) fun i => M a i
  refine ptime_constrained (fun a j => ⟨⟨fun c => combination _ (Γ a) c *ᵥ v a j, by simp [add_mulVec]⟩, by simp [smul_mulVec]⟩)
    (fun a j => j.elim (fun _ => D₁ a) fun _ => ⊥) hF (by polytime) (by polytime) (by polytime)
    (by simp only [LinearMap.coe_mk, AddHom.coe_mk, combination_apply]; polytime) (by polytime) fun a c => ⟨?_, fun h => ?_⟩
  · rintro h (i | i)
    exacts [h.2.1 _, h.2.2 _ ((span a).le (Submodule.subset_span ⟨i, rfl⟩))]
  refine ⟨combination_mem (by simp) c, fun x => ?_, fun x hx =>
    (Submodule.span_le (p := LinearMap.ker (combination _ (Γ a) c).mulVecLin)).2 (Set.range_subset_iff.2 fun i => h (.inr i))
      ((span a).ge hx)⟩
  rw [pi_eq_sum_univ' x, ← mulVecLin_apply]
  simp only [map_sum, map_smul]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (h (.inl i))

private theorem ptime_lifts {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
    {V : ∀ a, Submodule (𝔽 (q a)) (ι a → 𝔽 (q a))} (hι : Listed e ι) (hq : BTime e q) (hV : PTime e V) :
    PTime e fun a j i => Binary.mk (lifts (V a) j i) :=
  PTime.congr (f := fun a (j : ι a ⊕ ι a) i => j.elim (fun j => Binary.mk (if j = i then (q a : ℤ) else 0))
    fun j => Binary.mk ((generatorMatrix (V a) j i).val : ℤ)) (by polytime) fun a => funext fun j => by cases j <;> rfl

private theorem ptime_dualPoint {c : ∀ a, Γ a → Binary ℤ} (hn : PTime e n) (hq : BTime e q) (hc : PTime e c) :
    PTime e fun a => dualPoint (q a) (Γ a) fun g => (c a g).val := by
  have listed := hc.listed
  refine ptime_ratMatrix_smul (.fin hn) hq.natCastRat.invRat (ptime_ratMatrix (.fin hn) (.fin hn) ?_)
  simp only [castMatrix_apply, combination_apply, of_apply]
  polytime

/-- Generators of the lattice of periods are found in polynomial time. -/
theorem exists_period_generators {ratio : α → ℚ} (hn : PTime e n) (hq : BTime e q) (hG : PTime e G) (hΓ : PTime e Γ)
    (hratio : BTime e ratio) (h₁ : PTime e D₁) (h₂ : PTime e D₂) :
    ∃ t : ∀ a, Γ a × (Γ a ⊕ Γ a) → Square ℚ (n a), PTime e t ∧ ∀ a E, Spans (Γ a) (G a) → ratio a = frameRatio (G a) E →
      Submodule.span ℤ (Set.range (t a)) = periodLattice (G a) E (D₁ a) (D₂ a) := by
  have listed := Listed.coeFinset hΓ
  have points : PTime e fun a j => dualPoint (q a) (Γ a) (lifts (relations (Γ a) (D₁ a) (D₂ a)) j) :=
    .lam (listed.sum listed)
      (ptime_dualPoint hn.weaken hq.weaken (ptime_lifts listed hq (ptime_relations hn hq hΓ h₁ h₂)).unlam :)
  have values : PTime e fun a (h : Γ a) => ratio a • classAverage (G a) (permMatrix ℚ h.1) :=
    .lam listed (ptime_ratMatrix_smul (.fin hn.weaken) hratio.weaken
      (ptime_classAverage_rat hn.weaken hG.weaken (ptime_permMatrix (.const 0) (.const 1) hn.weaken (.subtypeVal .var))))
  have product (u : ∀ a, Γ a → Square ℚ (n a)) (ξ : ∀ a, Γ a ⊕ Γ a → Square ℚ (n a)) (hu : PTime e u) (hξ : PTime e ξ) :
      PTime e fun a (j : Γ a × (Γ a ⊕ Γ a)) => u a j.1 * ξ a j.2 :=
    .lam (by polytime) (ptime_ratMatrix_mul (by polytime) (by polytime) (by polytime))
  exact ⟨_, product _ _ values points, fun a E spans eq => by simpa only [eq, characterValue] using span_generators spans E⟩

end WorstCaseEquivalence
