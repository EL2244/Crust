import Join.ColumnKnowledge
import Join.HidingCompleteness
/-! The protocol concretely: parts by Frobenius classes, pad gates, trace classes. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof

section itp
variable {B L Gt : Type} [Field B] [Field L] [Algebra B L] [Fintype Gt] (p : Gt ↪ B)
noncomputable def itp (w : Gt → B) : B[X] := Lagrange.interpolate univ p w
/-- The Lagrange weight of gate g at ρ. -/
noncomputable def lag (g : Gt) (ρ : L) : L := aeval ρ (Lagrange.basis univ p g)
theorem itp_sum (w : Gt → B) (ρ : L) : aeval ρ (itp p w) = ∑ g, algebraMap B L (w g) * lag p g ρ := by
  simp [itp, lag, Lagrange.interpolate_apply]
theorem itp_deg (w : Gt → B) : (itp p w).degree < Fintype.card Gt := Lagrange.degree_interpolate_lt _ p.injective.injOn
theorem itp_eval (w : Gt → B) (g) : (itp p w).eval (p g) = w g :=
  Lagrange.eval_interpolate_at_node _ p.injective.injOn (mem_univ g)
theorem quot [Nonempty Gt] (x b c : Gt → B) (h : ∀ g, x g * b g = c g) :
    ∃ q : B[X], q.natDegree < Fintype.card Gt ∧ itp p x * itp p b - itp p c = Lagrange.nodal univ p * q := by
  obtain ⟨q, e⟩ : Lagrange.nodal univ p ∣ itp p x * itp p b - itp p c :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C p.injective) fun g => dvd_iff_isRoot.2 (by simp [itp_eval, h])
  have c0 := Fintype.card_pos (α := Gt)
  refine ⟨q, ?_, e⟩
  by_cases q0 : q = 0
  · simpa [q0] using c0
  have i : ∀ w, (itp p w).natDegree ≤ Fintype.card Gt - 1 := fun w => Hide.nd (itp_deg p w) (by omega)
  have a := natDegree_sub_le (itp p x * itp p b) (itp p c)
  have m := natDegree_mul_le (p := itp p x) (q := itp p b)
  rw [e, natDegree_mul Lagrange.nodal_ne_zero q0, Lagrange.natDegree_nodal, card_univ] at a
  have := i x; have := i b; have := i c
  omega
end itp

/-- Each point has full degree over B and no two are conjugate. -/
def Apart (B : Type) {L S : Type} [Field B] [Field L] [Algebra B L] (r : S → L) : Prop :=
  (∀ σ, (minpoly B (r σ)).natDegree = finrank B L) ∧ Function.Injective fun σ => minpoly B (r σ)
/-- The pad gates reach every value at the points, once. -/
theorem cauchy {B L G0 Gp S : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype G0] [Fintype Gp]
    [Fintype S] (p : G0 ⊕ Gp ↪ B) (h1 : 1 < finrank B L) (hc : Fintype.card Gp = finrank B L * Fintype.card S)
    {r : S → L} (ap : Apart B r) :
    Function.Bijective fun (u : Gp → B) (σ : S) => ∑ g, algebraMap B L (u g) * lag p (.inr g) (r σ) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun u u' e => ?_, by
    simp [hc, Module.card_eq_pow_finrank (K := B) (V := L), pow_mul]⟩
  let z : G0 ⊕ S → L := Sum.elim (fun g => algebraMap B L (p (.inl g))) r
  have int : ∀ a : L, IsIntegral B a := fun a => .of_finite B a
  have dg : ∀ g, (minpoly B (z (.inl g))).natDegree = 1 := fun g => by simp [z, minpoly.eq_X_sub_C]
  have inj : Function.Injective fun i => minpoly B (z i) := by
    rintro (g | σ) (g' | σ') h
    · simpa [z, minpoly.eq_X_sub_C] using h
    · exact absurd ((dg g).symm.trans ((congrArg natDegree h).trans (ap.1 σ'))) h1.ne
    · exact absurd ((dg g').symm.trans ((congrArg natDegree h.symm).trans (ap.1 σ))) h1.ne
    · exact congrArg _ (ap.2 h)
  have dv : ∏ i, minpoly B (z i) ∣ itp p (Sum.elim 0 (u - u')) := by
    refine Fintype.prod_dvd_of_coprime (fun i j ij => (minpoly.irreducible (int _)).coprime_iff_not_dvd.2 fun h =>
      ij (inj (eq_of_monic_of_associated (minpoly.monic (int _)) (minpoly.monic (int _))
        ((minpoly.irreducible (int _)).associated_of_dvd (minpoly.irreducible (int _)) h)))) fun i => minpoly.dvd _ _ ?_
    rcases i with g | σ
    · simp [z, aeval_algebraMap_apply_eq_algebraMap_eval, itp_eval]
    · have := congrFun e σ
      simp only at this
      simp [z, itp_sum, sub_mul, sum_sub_distrib, this]
  have f0 := eq_zero_of_dvd_of_degree_lt dv (by
    have mo := monic_prod_of_monic univ (fun i => minpoly B (z i)) fun i _ => minpoly.monic (int _)
    rw [degree_eq_natDegree mo.ne_zero, natDegree_prod_of_monic _ _ fun i _ => minpoly.monic (int _), Fintype.sum_sum_type]
    simp only [dg, show ∀ σ, (minpoly B (z (.inr σ))).natDegree = finrank B L from ap.1]
    simpa [hc, mul_comm] using itp_deg p (Sum.elim 0 (u - u')))
  refine funext fun g => sub_eq_zero.1 ?_
  have := itp_eval p (Sum.elim 0 (u - u')) (.inr g)
  rw [f0, eval_zero] at this
  exact this.symm

/-- Automorphisms of L that keep B; class o is the identity. -/
structure Tw (B L J : Type) [Field B] [Field L] [Algebra B L] where
  ψ : J → L ≃+* L
  φ : J → B ≃+* B
  comm : ∀ j b, ψ j (algebraMap B L b) = algebraMap B L (φ j b)
  o : J
  ψo : ∀ y, ψ o y = y
theorem Tw.φo {B L J : Type} [Field B] [Field L] [Algebra B L] (τ : Tw B L J) (b : B) : τ.φ τ.o b = b :=
  (algebraMap B L).injective (by rw [← τ.comm, τ.ψo])

section frob
variable (K B L : Type) [Field K] [Field B] [Field L] [Algebra K B] [Algebra K L] [Algebra B L] [IsScalarTower K B L]
  [Fintype K] [Fintype B] [Fintype L]
open FiniteField
theorem frob_pow (j : ℕ) (y : L) : (frobeniusAlgEquivOfAlgebraic K L ^ j) y = y ^ Fintype.card K ^ j := by
  rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate]
/-- The powers y ↦ y^(|K|^j), j < [B:K]. -/
noncomputable def frob : Tw B L (Fin (finrank K B)) where
  ψ j := (frobeniusAlgEquivOfAlgebraic K L ^ j.1).toRingEquiv
  φ j := (frobeniusAlgEquivOfAlgebraic K B ^ j.1).toRingEquiv
  comm j b := (frob_pow K L j _).trans ((map_pow _ _ _).symm.trans (congrArg _ (frob_pow K B j b).symm))
  o := ⟨0, finrank_pos⟩
  ψo _ := rfl
variable {K B L}
/-- Every K-linear map from B to L is a sum over the classes. -/
theorem frob_span (f : B →ₗ[K] L) : ∃ c : Fin (finrank K B) → L, ∀ b,
    f b = ∑ j, c j * algebraMap B L ((frob K B L).φ j b) ∧
    f b = ∑ j, (frob K B L).ψ j (((frob K B L).ψ j).symm (c j) * algebraMap B L b) := by
  let s : Fin (finrank K B) → B →ₐ[K] L := fun j =>
    (IsScalarTower.toAlgHom K B L).comp (frobeniusAlgEquivOfAlgebraic K B ^ j.1).toAlgHom
  have li := (linearIndependent_algHom_toLinearMap K B L).comp s fun i j h =>
    (bijective_frobeniusAlgEquivOfAlgebraic_pow K B).1 (AlgEquiv.ext fun b =>
      (algebraMap B L).injective (DFunLike.congr_fun h b))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1
    (li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, finrank_linearMap_self]) ▸ Submodule.mem_top (x := f))
  have e : ∀ b, f b = ∑ j, c j * algebraMap B L ((frob K B L).φ j b) := fun b => by
    rw [← hc, LinearMap.sum_apply]; rfl
  exact ⟨c, fun b => ⟨e b, by simp only [e, map_mul, RingEquiv.apply_symm_apply, Tw.comm]⟩⟩
/-- So every K-linear form in the cells has coefficients by class and cell (L = B for gates, L for claims). -/
theorem frob_form {Wc : Type} [Fintype Wc] (f : (Wc → B) →ₗ[K] L) : ∃ c : Fin (finrank K B) → Wc → L, ∀ w,
    f w = ∑ j, ∑ a, c j a * algebraMap B L ((frob K B L).φ j (w a)) := by
  choose c hc using fun a => frob_span (f.comp (LinearMap.single K (fun _ => B) a))
  refine ⟨fun j a => c a j, fun w => ?_⟩
  rw [sum_comm, ← univ_sum_single w, map_sum, univ_sum_single]
  exact sum_congr rfl fun a _ => (hc a (w a)).1
end frob

section trace
variable {B L S : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L]
/-- In characteristic 2, with [L:B] a power of 2, nonzero and distinct traces keep the points apart. -/
theorem apart_of_trace [CharP B 2] {e : ℕ} (he : finrank B L = 2 ^ e) {r : S → L} (h0 : ∀ σ, Algebra.trace B L (r σ) ≠ 0)
    (hi : Function.Injective fun σ => Algebra.trace B L (r σ)) : Apart B r := by
  have one : ∀ σ, finrank (IntermediateField.adjoin B {r σ}) L = 1 := fun σ => by
    obtain ⟨i, -, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
      (he ▸ Dvd.intro_left _ (finrank_mul_finrank B (IntermediateField.adjoin B {r σ}) L))
    rcases i with _ | i
    · exact h
    · exact (h0 σ (by rw [trace_eq_finrank_mul_minpoly_nextCoeff, h]; simp [CharTwo.two_eq_zero])).elim
  refine ⟨fun σ => ?_, fun σ σ' h => hi ?_⟩
  · rw [← IntermediateField.adjoin.finrank (.of_finite B _), ← finrank_mul_finrank B (IntermediateField.adjoin B {r σ}) L,
      one, mul_one]
  · simp only at h
    simp only [trace_eq_finrank_mul_minpoly_nextCoeff, one, h]
/-- The class of the points whose trace has tag c. -/
noncomputable def cls (L : Type) [Field L] [Algebra B L] [Fintype L] {A : Type} [AddCommGroup A] (tag : B →+ A) (c : A) :
    Finset L := {r | tag (Algebra.trace B L r) = c}
theorem cls_card {A : Type} [AddCommGroup A] [Fintype A] (tag : B →+ A) (ht : Function.Surjective tag) (c : A) :
    #(cls L tag c) * Fintype.card A = Fintype.card L := by
  let f : L →+ A := tag.comp (Algebra.trace B L).toAddMonoidHom
  have sf : Function.Surjective f := ht.comp (Algebra.trace_surjective B L)
  rw [← card_univ (α := L), card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp), mul_comm, ← card_univ,
    ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun a _ => AddMonoidHom.card_fiber_eq_of_mem_range f (sf c) (sf a)
theorem cls_apart [CharP B 2] {e : ℕ} (he : finrank B L = 2 ^ e) {A : Type} [AddCommGroup A] (tag : B →+ A) {c : S → A}
    (c0 : ∀ σ, c σ ≠ 0) (ci : Function.Injective c) (r : ∀ σ, cls L tag (c σ)) : Apart B fun σ => (r σ : L) :=
  have h : ∀ σ, tag (Algebra.trace B L (r σ)) = c σ := fun σ => (mem_filter.1 (r σ).2).2
  apart_of_trace he (fun σ z => c0 σ (by rw [← h, z, map_zero])) fun σ σ' z => ci ((h σ).symm.trans ((congrArg tag z).trans (h σ')))
end trace
end LoggedLedger.ApprovalProof
