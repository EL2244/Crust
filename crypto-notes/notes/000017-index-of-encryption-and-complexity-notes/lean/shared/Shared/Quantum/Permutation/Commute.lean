import Shared.Quantum.Permutation.Oracles

/-! # Compression in a family acts on one member

So it changes no answer of another member, and the compressions of different members commute. -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset Function
variable {Φ Z A E M : Type} {O : IdealOracle Φ Z A E} {p p' : M × Z} {I I' : Finset (M × E)}

theorem mem_forget_of_ne {e : M × E} (ne : e.1 ≠ p.1) : e ∈ (O.family M).forget p I ↔ e ∈ I := by
  by_cases database : (O.family M).IsDatabase I
  · exact database.mem_forget.trans (and_iff_left fun _ same => ne (congrArg Prod.fst same))
  · rw [forget_of_not_isDatabase database]

variable [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]

open Classical in
theorem lookup_eq_of_compress_ne_zero (ne : p'.1 ≠ p.1) (h : (O.family M).compress p I I' ≠ 0) :
    (O.family M).lookup p' I = (O.family M).lookup p' I' := by
  have same := not_not.1 (mt (compressAlong_apply_of_ne ((O.family M).forget_forget p)) h)
  have entries : (fun a => (O.family M).entry p' a ∈ I) = fun a => (O.family M).entry p' a ∈ I' := by
    ext a
    rw [← mem_forget_of_ne (O := O) (e := (O.family M).entry p' a) ne, same]
    exact mem_forget_of_ne ne
  exact congrArg (fun P : A → Prop => if h : ∃ a, P a then some h.choose else none) entries

theorem compress_family_update {K : M → Finset E} (database : ∀ m, O.IsDatabase (K m)) (m : M) (z : Z)
    (h : Ket (Finset (M × E))) : ((O.family M).compress (m, z) *ᵥ h) (slices.symm K) =
      ∑ J, O.compress z (K m) J * h (slices.symm (update K m J)) := by
  have mem (K : M → Finset E) (m e) : (m, e) ∈ slices.symm K ↔ e ∈ K m := by simp [slices]
  have member := compressAlong_mulVec_map (O.forget_forget z) ((O.family M).forget_forget (m, z))
    ⟨fun J => slices.symm (update K m J), slices.symm.injective.comp (update_injective K m)⟩
    (fun J => ?_) (fun I J same => ?_) h (K m)
  · rwa [Function.Embedding.coeFn_mk, update_eq_self] at member
  · have both : (O.family M).IsDatabase (slices.symm (update K m J)) ↔ O.IsDatabase J := by
      rw [isDatabase_family, slice_slices_symm, forall_update_iff K fun _ => O.IsDatabase]
      exact and_iff_left fun m _ => database m
    show (O.family M).forget (m, z) (slices.symm (update K m J)) = slices.symm (update K m (O.forget z J))
    by_cases hJ : O.IsDatabase J
    · ext ⟨m', e⟩
      rw [(both.2 hJ).mem_forget, mem, mem]
      by_cases same : m' = m <;> simp [same, family, hJ.mem_forget]
    · rw [forget_of_not_isDatabase hJ, forget_of_not_isDatabase (mt both.1 hJ)]
  · refine ⟨slice I m, Finset.ext fun ⟨m', e⟩ => (mem _ _ _).trans ?_⟩
    by_cases ne : m' = m
    · simp [ne]
    · rw [← mem_forget_of_ne (O := O) (p := (m, z)) (e := (m', e)) ne, same]
      simp [mem, ne]

theorem compress_comm [Fintype A] (ne : p.1 ≠ p'.1) (h : Ket (Finset (M × E))) :
    (O.family M).compress p *ᵥ (O.family M).compress p' *ᵥ h = (O.family M).compress p' *ᵥ (O.family M).compress p *ᵥ h := by
  ext I
  by_cases database : (O.family M).IsDatabase I
  · obtain ⟨K, rfl⟩ := slices.symm.surjective I
    rw [isDatabase_family, slice_slices_symm] at database
    have expand {p p' : M × Z} (ne : p.1 ≠ p'.1) :
        ((O.family M).compress p *ᵥ (O.family M).compress p' *ᵥ h) (slices.symm K) = ∑ J, ∑ J', O.compress p.2 (K p.1) J *
          (O.compress p'.2 (K p'.1) J' * h (slices.symm (update (update K p.1 J) p'.1 J'))) := by
      refine (compress_family_update database p.1 p.2 _).trans (sum_congr rfl fun J _ => ?_)
      by_cases same : O.forget p.2 (K p.1) = O.forget p.2 J
      · have hJ : O.IsDatabase J := isDatabase_forget.1 (same ▸ isDatabase_forget.2 (database p.1))
        rw [compress_family_update ((forall_update_iff K fun _ => O.IsDatabase).2 ⟨hJ, fun m _ => database m⟩) p'.1 p'.2,
          update_of_ne ne.symm, mul_sum]
      · simp [compress, compressAlong_apply_of_ne (O.forget_forget p.2) same]
    rw [expand ne, expand ne.symm, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_left_comm, update_comm ne]
  · simp only [compress_mulVec_of_not_isDatabase _ database]

end Shared.Quantum.IdealOracle
