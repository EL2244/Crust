import Froberg.Background.ModSquares
import Froberg.Elementary.Semicontinuity
/-!
# Mixing two tuples (Lemma 6.3)

Place two tuples on different tensor factors, and move along the line (1 - s) Aᵢ ⊗ Id + s Id ⊗ Bᵢ. At its ends
the cokernel is a sum of copies of the cokernel of A or of B. At a general point it is at least as small as
both.
-/
noncomputable section
namespace Froberg
open Module Submodule Matrix Filter
open PowerSeries (coeff)

variable {F R α ι ι' κ : Type*} [Field F] [CommRing R] [Algebra F R] {forms : ℕ → Submodule F R}
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ] (pairs : κ ≃ ι × ι')

/-- The matrix A ⊗ Id. Its rows and columns are labelled by `κ`, which enumerates the pairs of indices. -/
def onLeft : Matrix ι ι R →ₐ[R] Matrix κ κ R :=
  ((kroneckerAlgEquiv ι ι' R).trans (reindexAlgEquiv R R pairs.symm)).toAlgHom.comp Algebra.TensorProduct.includeLeft

/-- The matrix Id ⊗ B. -/
def onRight : Matrix ι' ι' R →ₐ[R] Matrix κ κ R := onLeft (pairs.trans (Equiv.prodComm ι ι'))

theorem onLeft_apply (A : Matrix ι ι R) (a b : κ) :
    onLeft pairs A a b = if (pairs a).2 = (pairs b).2 then A (pairs a).1 (pairs b).1 else 0 := by
  simp [onLeft, one_apply]

theorem onLeft_scalar (f : R) : onLeft pairs (f • 1 : Matrix ι ι R) = f • 1 :=
  (map_smul (onLeft pairs) f 1).trans (congrArg (f • ·) (map_one (onLeft pairs)))

theorem onLeft_mul_self {A : Matrix ι ι R} {f : R} (h : A * A = f • 1) : onLeft pairs A * onLeft pairs A = f • 1 := by
  rw [← map_mul, h, onLeft_scalar]

theorem commute_onLeft_onRight (A : Matrix ι ι R) (B : Matrix ι' ι' R) :
    Commute (onLeft pairs A) (onRight pairs B) := by
  ext a b
  simp only [Matrix.mul_apply, onRight, onLeft_apply, ← pairs.symm.sum_comp, Fintype.sum_prod_type]
  simp [mul_comm]

theorem HasDegree.onLeft {A : Matrix ι ι R} {d : ℕ} (h : HasDegree forms A d) :
    HasDegree forms (onLeft pairs A) d := fun a b => by
  rw [onLeft_apply]
  split_ifs
  exacts [h _ _, zero_mem _]

/-- The cokernel of the Aᵢ ⊗ Id is a sum of copies of the cokernel of the Aᵢ. -/
theorem normalizedSeries_onLeft_le [ConnectedGrading forms] [Nonempty ι'] (A : α → Matrix ι ι R) :
    normalizedSeries forms (fun i => onLeft pairs (A i)) ≼ normalizedSeries forms A := fun e => by
  let copy (k : ι') : (ι → R) →ₗ[F] κ → R := .pi fun a => if (pairs a).2 = k then .proj (pairs a).1 else 0
  have copy_apply (k v a) : copy k v a = if (pairs a).2 = k then v (pairs a).1 else 0 := by
    simp only [copy, LinearMap.pi_apply]
    split_ifs <;> rfl
  have acts (i k v) : onLeft pairs (A i) *ᵥ copy k v = copy k (A i *ᵥ v) := by
    ext a
    simp only [mulVec, dotProduct, onLeft_apply, copy_apply, ← pairs.symm.sum_comp, Fintype.sum_prod_type]
    simp
  have count := dimModulo_le_sum Finset.univ copy (fun _ => free forms ι e)
    (fun _ => span F {w | ∃ i v, A i *ᵥ v = w}) (V' := free forms κ e)
    (N' := span F {w | ∃ i v, onLeft pairs (A i) *ᵥ v = w})
    (fun k _ _ _ hv => (map_span_le (copy k) _ _).2 (by
      rintro _ ⟨i, v, rfl⟩
      exact subset_span ⟨i, _, acts i k v⟩) (mem_map_of_mem hv))
    fun E _ h v hv => by
      rw [show v = ∑ k, copy k fun a => v (pairs.symm (a, k)) by ext; simp [copy_apply]]
      exact sum_mem fun k hk => h k hk _ (mem_vectors.2 fun _ => mem_vectors.1 hv _)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at count
  simp only [normalizedSeries, PowerSeries.coeff_mk]
  rw [Fintype.card_congr pairs, Fintype.card_prod, Nat.cast_mul, mul_comm, ← div_div]
  gcongr
  rw [div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)]
  exact_mod_cast count

/-- The Kronecker sum (1 - s) A ⊗ Id + s Id ⊗ B. -/
def pencil (s : F) (A : Matrix ι ι R) (B : Matrix ι' ι' R) : Matrix κ κ R :=
  (1 - s) • onLeft pairs A + s • onRight pairs B

theorem HasDegree.pencil {A : Matrix ι ι R} {B : Matrix ι' ι' R} {d : ℕ} (hA : HasDegree forms A d)
    (hB : HasDegree forms B d) (s : F) : HasDegree forms (pencil pairs s A B) d := fun a b =>
  add_mem (smul_mem _ _ (hA.onLeft pairs a b)) (smul_mem _ _ (hB.onLeft _ a b))

/-- **Lemma 6.3.** Over Rₙ, a general Kronecker sum has a normalized series of at most those of both its ends. -/
theorem eventually_pencil_le [Nonempty ι] [Nonempty ι'] {n : ℕ} {A : α → Matrix ι ι (ModSquares F n)}
    {B : α → Matrix ι' ι' (ModSquares F n)} {d : α → ℕ} (hA : ∀ i, HasDegree (ModSquares.forms F n) (A i) (d i))
    (hB : ∀ i, HasDegree (ModSquares.forms F n) (B i) (d i)) :
    ∀ᶠ s : F in cofinite,
      let H := normalizedSeries (ModSquares.forms F n) fun i => pencil pairs s (A i) (B i)
      H ≼ normalizedSeries (ModSquares.forms F n) A ∧ H ≼ normalizedSeries (ModSquares.forms F n) B := by
  let H (s : F) := normalizedSeries (ModSquares.forms F n) fun i => pencil pairs s (A i) (B i)
  have degree (s : F) (i) := (hA i).pencil pairs (hB i) s
  have general (s₀ : F) : ∀ᶠ s in cofinite, H s ≼ H s₀ := by
    have each (e : ℕ) := eventually_cokerDim_le (fun s i => act F (pencil pairs s (A i) (B i)))
      (fun s i => (degree s i).raises) (fun i v => (IsPolynomial.segment _ _).congr fun s => by
        rw [act_apply, pencil, add_mulVec, smul_mulVec, smul_mulVec]) s₀ e
    -- Above degree n the ring is zero, so only finitely many degrees matter.
    filter_upwards [(eventually_all_finset (Finset.range (n + 1))).2 fun e _ => each e] with s hs e
    rw [coeff_normalizedSeries (degree s), coeff_normalizedSeries (degree s₀)]
    gcongr
    obtain le | lt := le_or_gt e n
    · exact hs e (Finset.mem_range.2 (by omega))
    · refine (dimModulo_le_finrank _ _).trans ?_
      rw [finrank_vectors, ModSquares.finrank_forms, Nat.choose_eq_zero_of_lt lt]
      exact Nat.zero_le _
  filter_upwards [general 0, general 1] with s h₀ h₁
  refine ⟨h₀.trans ?_, h₁.trans ?_⟩
  · simpa [H, pencil] using normalizedSeries_onLeft_le pairs A
  · simpa [H, pencil, onRight] using normalizedSeries_onLeft_le (pairs.trans (Equiv.prodComm ι ι')) B

namespace CommutingTuple
variable {d : α → ℕ}

/-- The mixture of two commuting tuples is a commuting tuple. -/
def mix (A B : CommutingTuple forms d) (s : F) : CommutingTuple forms d where
  size := A.size * B.size
  size_pos := Nat.mul_pos A.size_pos B.size_pos
  matrix i := pencil finProdFinEquiv.symm s (A.matrix i) (B.matrix i)
  degree i := HasDegree.pencil _ (A.degree i) (B.degree i) s
  commute i l := by
    refine .add_left (.add_right ?_ ?_) (.add_right ?_ ?_) <;> refine .smul_left (.smul_right ?_ _) _
    exacts [(A.commute i l).map _, commute_onLeft_onRight _ _ _, (commute_onLeft_onRight _ _ _).symm,
      (B.commute i l).map _]

/-- Some mixture is at least as good as both tuples, in every degree. -/
theorem exists_mix_le [Infinite F] {n : ℕ} (A B : CommutingTuple (ModSquares.forms F n) d) :
    ∃ s, (A.mix B s).series ≼ A.series ∧ (A.mix B s).series ≼ B.series :=
  (eventually_pencil_le finProdFinEquiv.symm A.degree B.degree).exists

end CommutingTuple
end Froberg
