import Froberg.Dual.DirectSums
/-!
# Leading coefficients

A subspace of a direct sum need not be a sum of subspaces. But it has the same dimension as the sum of its spaces of
leading coefficients, so it can be counted one summand at a time.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]

/-- The leading coefficients at `a`: the values there of the elements of `P` that vanish at all lower indices. -/
def leading {I : Type} [LinearOrder I] (P : Submodule F (I → M)) (a : I) : Submodule F M :=
  (jointKernel P fun i : {i // i < a} => (LinearMap.proj i.1 : (I → M) →ₗ[F] M)).map (LinearMap.proj a)

theorem mem_leading {I : Type} [LinearOrder I] {P : Submodule F (I → M)} {a : I} {m : M} :
    m ∈ leading P a ↔ ∃ φ ∈ P, (∀ i < a, φ i = 0) ∧ φ a = m :=
  ⟨fun ⟨φ, h, e⟩ => ⟨φ, h.1, fun i hi => h.2 ⟨i, hi⟩, e⟩,
    fun ⟨φ, h, h', e⟩ => ⟨φ, ⟨h, fun i => h' i.1 i.2⟩, e⟩⟩

variable {I : Type} [LinearOrder I] {P : Submodule F (I → M)}

theorem leading_mono {Q : Submodule F (I → M)} (h : P ≤ Q) (a : I) : leading P a ≤ leading Q a := by
  intro m hm
  obtain ⟨φ, hφ, h'⟩ := mem_leading.1 hm
  exact mem_leading.2 ⟨φ, h hφ, h'⟩

theorem leading_diag {Q : Submodule F (I → M)} {f : End F M} (h : ∀ φ ∈ P, diag I f φ ∈ Q) {a : I}
    {m : M} (hm : m ∈ leading P a) : f m ∈ leading Q a := by
  obtain ⟨φ, hφ, h0, rfl⟩ := mem_leading.1 hm
  exact mem_leading.2 ⟨_, h φ hφ, fun i hi => by rw [diag_apply, h0 i hi, map_zero], rfl⟩

theorem leading_le {T : Submodule F M} {a : I} (h : ∀ φ ∈ P, φ a ∈ T) : leading P a ≤ T := by
  intro m hm
  obtain ⟨φ, hφ, _, rfl⟩ := mem_leading.1 hm
  exact h φ hφ

instance [FiniteDimensional F P] (a : I) : FiniteDimensional F (leading P a) := by rw [leading]; infer_instance

/-- The leading coefficients account for all of `P`, if `J` contains every index at which `P` is nonzero. -/
theorem dim_le_sum_leading (P : Submodule F (I → M)) [FiniteDimensional F P] (J : Finset I)
    (h : ∀ φ ∈ P, ∀ a ∉ J, φ a = 0) : dim P ≤ ∑ a ∈ J, dim (leading P a) := by
  induction J using Finset.induction_on_min generalizing P with
  | empty => simp [P.eq_bot_iff.2 fun φ hφ => funext fun a => h φ hφ a (Finset.notMem_empty a)]
  | insert a s later ih =>
    let N := P ⊓ LinearMap.ker (LinearMap.proj a : (I → M) →ₗ[F] M)
    calc dim P ≤ dim N + dim (leading P a) := dim_le_add P N _ (.proj a) (fun φ hφ h0 => ⟨hφ, h0⟩) fun φ hφ =>
          mem_leading.2 ⟨φ, hφ, fun i hi => h φ hφ i (by grind), rfl⟩
      _ ≤ ∑ i ∈ s, dim (leading N i) + dim (leading P a) := by
          gcongr
          refine ih N fun φ hφ i hi => ?_
          obtain rfl | ne := eq_or_ne i a
          exacts [hφ.2, h φ hφ.1 i (by simp [hi, ne])]
      _ ≤ ∑ i ∈ insert a s, dim (leading P i) := by
          rw [Finset.sum_insert fun h => (later a h).false, add_comm]
          gcongr with i
          exact dim_mono (leading_mono inf_le_left i)

/-- They never account for more than `P`. -/
theorem sum_leading_le_dim (P : Submodule F (I → M)) [FiniteDimensional F P] (J : Finset I) :
    ∑ a ∈ J, dim (leading P a) ≤ dim P := by
  induction J using Finset.induction_on_min generalizing P with
  | empty => exact dim_nonneg _
  | insert a s later ih =>
    let P₀ := jointKernel P fun i : {i // i < a} => (LinearMap.proj i.1 : (I → M) →ₗ[F] M)
    let N := P₀ ⊓ LinearMap.ker (LinearMap.proj a : (I → M) →ₗ[F] M)
    have count : dim P₀ = dim N + dim (leading P a) := dim_split P₀ _
    have smaller : dim P₀ ≤ dim P := dim_mono (jointKernel_le _ _)
    have rest : ∑ i ∈ s, dim (leading P i) ≤ ∑ i ∈ s, dim (leading N i) :=
      Finset.sum_le_sum fun i hi => dim_mono fun m hm => by
        obtain ⟨φ, hφ, hz, e⟩ := mem_leading.1 hm
        exact mem_leading.2 ⟨φ, ⟨⟨hφ, fun j => hz j.1 (j.2.trans (later i hi))⟩, hz a (later i hi)⟩, hz, e⟩
    rw [Finset.sum_insert fun h => (later a h).false]
    linarith [ih N]

end Froberg.Dual
