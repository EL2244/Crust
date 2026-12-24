import ClosedProofsGrinding
import StaggeredTrees
import StaggeredPairwiseClasses
import StaggeredRowCertificates

/-! Compress with the staggered pin, closed: raw coins, queries, thresholds, state restoration. -/
open Polynomial Finset Module
namespace SampledLists
open UniformProbability (Pr Pr_false)
theorem CertST.raw {F ι R K0 : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    [Field K0] [Algebra F K0] [Fintype K0] {n k a L t D' s0 t' : ℕ} {e0 e1 e2 : ℚ}
    (H : CertST n k a L t D' s0 t' e0 e1 e2) (hF : Fintype.card F = 2 ^ L) (hK : finrank F K0 = t)
    (hι : Fintype.card ι = n) {δ : ℚ} (h1 : 2 ^ (L * t - 1) ≤ xiB (2 ^ L) t)
    (h2 : 1 - (xiB (2 ^ L) t : ℚ) / ((2 ^ L) ^ t : ℕ) ≤ δ) (x : ι → F) (v : ι → R → F) :
    PinST (fun (ω : K0 × (R → K0)) (_ : Unit) => ω.1) (fun ω _ => ω.2) x v (k - 1) a D' s0 t' (e0 + δ) e1 e2 := by
  classical
  have : Module.Finite F K0 := Module.Finite.of_finite
  have c := xi_card hK
  rw [hF] at c
  refine PinST.widen (f := fun ω : Unit → Xi F K0 t × (R → K0) => ((ω ()).1.1, (ω ()).2))
    (fun a b e => funext fun _ => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg Prod.snd e :))
    (le_trans ?_ h2) (H F ι R K0 _ _ _ hF hK hι twoWise_unif (fun ξ h => (mem_filter.1 h).2) (h1.trans c) x v)
  refine (Pr_step (fun ξ : K0 => ξ ∉ Xi F K0 t) _ (c := 0) le_rfl fun ξ h =>
    le_of_eq (Pr_false fun φ n => n ⟨fun _ => (⟨ξ, not_not.1 h⟩, φ), rfl⟩)).trans ?_
  have k := card_filter_add_card_filter_not (s := (univ : Finset K0)) fun ξ => ξ ∈ Xi F K0 t
  rw [filter_univ_mem, card_univ] at k
  unfold Pr
  rw [add_zero, ← hF, ← hK, ← Module.card_eq_pow_finrank, hK, hF, le_sub_iff_add_le', ← add_div,
    div_le_one (by exact_mod_cast Fintype.card_pos)]
  norm_cast
  exact le_trans (add_le_add c (by convert le_rfl)) k.le

namespace BuiltInstances
open Pt MaskedFront Fold PinProtocolCounts
variable {F K Wr Tm X U ι J Ω Kp K0 R W : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra Z2 K]
  [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype Ω]
  [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp] [Fintype R]
  [Field K0] [Algebra F K0] [Fintype K0] [AddCommGroup W] [Module K W] {l d0 b D : ℕ} (S : TS F Kp J U b D)
/-- compressTab with the round of γ1 (threshold of the pin round) -/
theorem st_top {fr : X → Pt (St K W Wr Tm l)} {cst emb} {ξ : Ω → Unit → K0} {φ : Ω → Unit → R → K0} {Rel}
    {L a q s0 tp tg tq : ℕ} {ε1 ε1' ε2 : ℚ} (Dom : Finset F) (hF : Fintype.card F = 2 ^ L)
    (hK : Fintype.card K = 2 ^ 128) (hd : d0 ≤ 32) (hz : 0 < xiB (2 ^ L) D)
    (H : Holds id (S.treeS ι fr cst emb (fun Q : powersetCard q Dom => Q.1) ξ φ Rel a s0 ε1 ε1' ε2
      (((a - 1).choose q : ℚ) / Dom.card.choose q)))
    (hl : ∀ S, (∀ ε ∈ [(1 : ℚ), 2, 3, d0], ε / Fintype.card K ∈ S) → ∀ st, LabS S (fr st))
    (ht : ∀ z ∈ (ε1', tp) :: compressTab Dom.card a q (L * D) (2 * (D * Fintype.card J - 1) + s0) (xiB (2 ^ L) D) 32
      tp tg tq ε1 ε2, 0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132) {thr : ℚ → ℕ}
    (hg : ∀ z ∈ (ε1', tp) :: compressTab Dom.card a q (L * D) (2 * (D * Fintype.card J - 1) + s0) (Xi F Kp D).card d0
      tp tg tq ε1 ε2, thr z.1 ≤ z.2) (Nn : Type) {t' t v}
    (w : Wid True (S.treeS ι fr cst emb (fun Q : powersetCard q Dom => Q.1) ξ φ Rel a s0 ε1 ε1' ε2
      (((a - 1).choose q : ℚ) / Dom.card.choose q)) t') (hv : SRVal id [grindT Nn True thr t'] t v) :
    v ≤ t * (1 / 2 ^ 132) := by
  have : Module.Finite F Kp := Module.Finite.of_finite
  have cp : 2 ^ (L * D) = Fintype.card Kp := by rw [Module.card_eq_pow_finrank (K := F), S.hK, hF, pow_mul]
  have c := xi_card S.hK
  rw [hF] at c
  refine sr_grindT Nn (P := id) trivial (by positivity) (List.forall_mem_map.2 fun z e => ?_) (w.ok trivial
    (S := ((ε1', tp) :: compressTab Dom.card a q (L * D) (2 * (D * Fintype.card J - 1) + s0) (Xi F Kp D).card d0
      tp tg tq ε1 ε2).map (·.1)) ⟨H, ?_⟩) hv
  · have k : 0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132 := by
      revert z
      simp only [compressTab, List.forall_mem_cons] at ht ⊢
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ht
      exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, ⟨by positivity, le_trans (by gcongr) a9.2⟩,
        ⟨by positivity, le_trans (by gcongr) a10.2⟩, a11⟩
    exact le_trans (by have := k.1; have := hg z e; gcongr) k.2
  · rw [compressTab, cp, ← hK]
    exact .round (by simp) fun _ _ => .round (by simp) fun _ _ => .round (by simp) fun _ _ =>
      LabS.bind (LabS.bind ((hl _ (by simp) _).bind fun _ => .ret) fun _ =>
      .round (by simp) fun _ _ => (lab_desc _ (by simp) _ _).bind fun _ => .ret) fun _ =>
      .round (by simp) fun _ _ => .round (by simp) fun _ _ => .round (by simp) fun _ _ => .ret
end BuiltInstances
end SampledLists
#print axioms SampledLists.CertST.raw
#print axioms SampledLists.BuiltInstances.st_top
