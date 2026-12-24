import Shared.Algebra.Fields.Basic
import Shared.LinearAlgebra.Subspaces

/-!
# Fixed vectors in characteristic `p`

A linear map `σ` of order `p` has `(σ - 1) ^ p = 0`, so it fixes at least a fraction `1 / p` of the dimension of any
invariant subspace. Hence a finite vector space `A` that acts linearly fixes at least a fraction `1 / |A|`.
-/

namespace Tanner
open Module

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem finrank_le_mul_finrank_inf_ker (f : End F V) (n : ℕ) (C : Submodule F V) (invariant : ∀ v ∈ C, f v ∈ C)
    (nilpotent : ∀ v ∈ C, (f ^ n) v = 0) : finrank F C ≤ n * finrank F (C ⊓ LinearMap.ker f : Submodule F V) := by
  induction n generalizing C with
  | zero => rw [C.eq_bot_iff.2 nilpotent, finrank_bot, zero_mul]
  | succ n ih =>
    have image_le : C.map f ≤ C := Submodule.map_le_iff_le_comap.2 invariant
    have image := ih (C.map f) (fun v hv => ⟨v, image_le hv, rfl⟩) (by rintro _ ⟨v, hv, rfl⟩; exact nilpotent v hv)
    have kernel := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker f) image_le)
    rw [← Submodule.finrank_map_add_finrank_inf_ker f C, Nat.succ_mul]
    exact Nat.add_le_add_right (image.trans (Nat.mul_le_mul_left n kernel)) _

/-- If `A` acts on `C`, then it fixes a subspace of dimension at least `dim C / |A|`. -/
theorem exists_fixed_subspace [Fintype F] {A : Type} [AddCommGroup A] [Module F A] [Fintype A]
    (σ : AddChar A (End F V)) (C : Submodule F V) (invariant : ∀ a, ∀ v ∈ C, σ a v ∈ C) :
    ∃ C' ≤ C, (∀ a, ∀ v ∈ C', σ a v = v) ∧ finrank F C ≤ Fintype.card A * finrank F C' := by
  obtain ⟨p, _, -, hp, -⟩ := FiniteField.card' F
  have := Fact.mk hp
  have := charP_of_injective_algebraMap (algebraMap F (Polynomial F)).injective p
  have add := σ.map_add_eq_mul
  have nsmul := σ.map_nsmul_eq_pow
  have nilpotent (a : A) : (σ a - 1) ^ p = 0 := by
    have order : σ a ^ p = 1 := by rw [← nsmul, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero]; simp
    simpa [order] using congrArg (Polynomial.aeval (σ a)) (sub_pow_char (p := p) (.X : Polynomial F) 1)
  -- Take the members of a basis of A over the prime field one after another.
  let _ : Module (ZMod p) A := .compHom A (ZMod.castHom dvd_rfl F)
  let basis := finBasis (ZMod p) A
  have partly (I : Finset (Fin (finrank (ZMod p) A))) : ∃ C' ≤ C, (∀ a, ∀ v ∈ C', σ a v ∈ C') ∧
      (∀ k ∈ I, ∀ v ∈ C', σ (basis k) v = v) ∧ finrank F C ≤ p ^ I.card * finrank F C' := by
    induction I using Finset.induction_on with
    | empty => exact ⟨C, le_rfl, invariant, by simp, by simp⟩
    | insert k I hk ih =>
      obtain ⟨C', le, invariant, fixed, large⟩ := ih
      have mem_ker (v : V) : v ∈ LinearMap.ker (σ (basis k) - 1) ↔ σ (basis k) v = v := sub_eq_zero
      refine ⟨C' ⊓ LinearMap.ker (σ (basis k) - 1), inf_le_left.trans le, fun a v hv => ⟨invariant a v hv.1, ?_⟩,
        (Finset.forall_mem_insert ..).2 ⟨fun v hv => (mem_ker v).1 hv.2, fun j hj v hv => fixed j hj v hv.1⟩, ?_⟩
      · refine (mem_ker _).2 ?_
        rw [← End.mul_apply, ← add, add_comm, add, End.mul_apply, (mem_ker v).1 hv.2]
      · rw [Finset.card_insert_of_notMem hk, pow_succ, mul_assoc]
        exact large.trans (Nat.mul_le_mul_left _ (finrank_le_mul_finrank_inf_ker _ p C'
          (fun v hv => C'.sub_mem (invariant _ v hv) hv) fun v _ => by rw [nilpotent]; rfl))
  obtain ⟨C', le, -, fixed, large⟩ := partly .univ
  refine ⟨C', le, fun a v hv => ?_, by simpa [card_eq_pow_finrank (K := ZMod p) (V := A)] using large⟩
  rw [← basis.sum_repr a]
  refine Finset.sum_induction _ (σ · v = v) (fun a a' h h' => by rw [add, End.mul_apply, h', h]) (by simp)
    fun k hk => ?_
  rw [← ZMod.natCast_zmod_val (basis.repr a k), Nat.cast_smul_eq_nsmul, nsmul, End.pow_apply]
  exact Function.iterate_fixed (fixed k hk v hv) _

end Tanner
