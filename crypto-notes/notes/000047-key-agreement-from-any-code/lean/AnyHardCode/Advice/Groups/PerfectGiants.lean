import AnyHardCode.Advice.Groups.Giants
import Shared.Algebra.Groups.AlternatingAut

/-! # Perfect giants

A perfect giant is the alternating group, up to the kernel of its action. We carry three facts over from that group: it is
simple, the stabilizer of a point is its own normalizer, and automorphisms only rename the points. -/

namespace AnyHardCode.Advice.IsGiant
open Equiv Finset MulAction PermGroups
open Subgroup (normalizer)
open scoped Pointwise

variable {V : Type} [Fintype V] {s : Scale V} {N : Subgroup (Perm V)} {S : Finset (Set (Perm V))} (giant : IsGiant s N S)
include giant

/-- A giant is doubly transitive. -/
theorem exists_sending (p q r : S) : ∃ n ∈ N, n • q.1 = r ∧ (p ≠ q → p ≠ r → n • p.1 = p) := by
  classical
  obtain ⟨σ, even, agrees⟩ := alternatingGroup.exists_eqOn (swap q r) (s := {p, q})
    (by linarith [card_le_two (a := p) (b := q), giant.seven_le])
  obtain ⟨n, hn, acts⟩ := giant.alternating even
  exact ⟨n, hn, by simp +contextual [← acts, agrees, swap_apply_of_ne_of_ne]⟩

/-- The stabilizer of a point fixes no other point, so it is its own normalizer. -/
theorem mem_normalizer_iff (p : S) {n : Perm V} (hn : n ∈ N) :
    n ∈ normalizer (N ⊓ stabilizer (Perm V) p.1 : Subgroup (Perm V)) ↔ n • p.1 = p := by
  classical
  refine ⟨fun normalizes => by_contra fun moved => ?_, fun fixes => Subgroup.le_normalizer ⟨hn, fixes⟩⟩
  let q : S := ⟨n • p, giant.invariant n hn p p.2⟩
  obtain ⟨r, notP, notQ⟩ := ENat.exists_ne_ne_of_three_le (by simpa using le_trans (by norm_num) giant.seven_le) p q
  obtain ⟨d, hd, sends, fixes⟩ := giant.exists_sending p q r
  have conjugate := (Subgroup.mem_normalizer_iff''.1 normalizes d).1 ⟨hd, fixes (fun h => moved congr($h.1).symm) notP.symm⟩
  exact notQ (Subtype.ext (sends.symm.trans (mem_stabilizer_smul_iff.2 conjugate.2)))

variable (perfect : ⁅N, N⁆ = N)
include perfect

open Classical in
/-- A perfect giant induces no odd permutation. -/
theorem exists_onto : ∃ ψ : N →* alternatingGroup S, Function.Surjective ψ ∧ (∀ n p, ((ψ n).1 p).1 = n.1 • p.1) ∧
    ∀ n, ψ n = 1 ↔ n.1 ∈ fixing N S := by
  have := Subgroup.isPerfect_iff.2 perfect
  have even (n : N) : giant.invariant.toPermHom n ∈ alternatingGroup S :=
    Abelianization.commutator_subset_ker (Perm.sign.comp giant.invariant.toPermHom) Group.IsPerfect.mem_commutator
  refine ⟨.codRestrict _ _ even, fun σ => ?_, fun n => restrictTo_apply (giant.invariant n n.2), fun n => ?_⟩
  · exact (giant.invariant.range_toPermHom.ge (giant.alternating σ.2)).imp fun _ => Subtype.ext
  · rw [← MonoidHom.mem_ker, MonoidHom.ker_codRestrict, giant.invariant.ker_toPermHom, Subgroup.mem_subgroupOf]

/-- The alternating group is simple. -/
theorem simple (U : Subgroup (Perm V)) (le : U ≤ N) (normal : N ≤ normalizer U) : U ≤ fixing N S ∨ U ⊔ fixing N S = N := by
  obtain ⟨ψ, -, acts, kernel⟩ := giant.exists_onto perfect
  refine or_iff_not_imp_left.2 fun moves => (sup_le le fixing_le).antisymm fun n hn => ?_
  obtain ⟨u, hu, same⟩ := (giant.of_normal le normal moves).alternating (ψ ⟨n, hn⟩).2
  refine mul_inv_cancel_left u n ▸ Subgroup.mul_mem_sup hu (mem_fixing.2 ⟨mul_mem (inv_mem (le hu)) hn, fun p hp => ?_⟩)
  rw [mul_smul, inv_smul_eq_iff, ← same ⟨p, hp⟩, acts]

/-- Every automorphism of the alternating group renames the points, so it sends the stabilizer of a point to a conjugate. -/
theorem exists_conjugate (p : S) {h : Perm V} (hN : h ∈ normalizer N) (hK : h ∈ normalizer (fixing N S)) :
    ∃ n ∈ N, n⁻¹ * h ∈ normalizer (N ⊓ stabilizer (Perm V) p.1 : Subgroup (Perm V)) := by
  classical
  obtain ⟨ψ, onto, acts, kernel⟩ := giant.exists_onto perfect
  let φ := N.normalizerMonoidHom ⟨h, hN⟩
  have same : ψ.ker = (ψ.comp φ.toMonoidHom).ker := Subgroup.ext fun n => (kernel n).trans ((hK n).trans (kernel (φ n)).symm)
  have onto' : Function.Surjective (ψ.comp φ.toMonoidHom) := onto.comp φ.surjective
  obtain ⟨e, renames⟩ := alternatingGroup.exists_equiv_of_mulEquiv giant.seven_le
    ((QuotientGroup.liftEquiv _ onto rfl).symm.trans (QuotientGroup.liftEquiv _ onto' same))
  obtain ⟨n, hn, sends, -⟩ := giant.exists_sending p p (e p)
  refine ⟨n, hn, Subgroup.mem_normalizer_fintype fun d ⟨hd, fixes⟩ => ⟨(mul_mem (inv_mem (N.le_normalizer hn)) hN d).1 hd, ?_⟩⟩
  have renamed : (ψ (φ ⟨d, hd⟩)).1 (e p) = e p := by
    have := renames (QuotientGroup.liftEquiv _ onto rfl (⟨d, hd⟩ : N)) p
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at this
    exact this.trans (congrArg e (Subtype.ext ((acts ⟨d, hd⟩ p).trans fixes)))
  have : h * d * h⁻¹ ∈ stabilizer (Perm V) (n • p.1) := sends ▸ (acts _ _).symm.trans congr($renamed.1)
  simpa [mul_assoc] using mem_stabilizer_smul_iff.1 this

end AnyHardCode.Advice.IsGiant
