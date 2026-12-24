import LpnToLwe.Basic.Instances
import LpnToLwe.Garbling.Hiding

/-!
# A shared solution is a shared instance

A garbled circuit is a homogeneous system `U x + e = 0` whose solution is 1 at the constant wire. If the solution is
divided into shares, none of which helps to tell `U` from uniform, then moving the column of the constant wire to the
right-hand side gives a shared instance.
-/

noncomputable section
namespace LpnToLwe
open Matrix Finset

variable {Q : ℕ} [NeZero Q] {ι Col Share : Type} [Fintype ι] [Fintype Col] [Fintype Share] [Nonempty Share]
  {S L : ℕ} {ε η : ℝ} {γ : ℕ∞}

/-- Here `μ` is the joint law of the shares and of the columns of `U`. -/
theorem HasInstance.of_sharedSolution (μ : Law ((Share → (Col → ZMod Q) × (ι → ZMod Q)) × (Col → ι → ZMod Q)))
    (one : Col)
    (solves : ∀ p ∈ μ.support, (∑ i, p.1 i).1 one = 1 ∧ ∑ c, (∑ i, p.1 i).1 c • p.2 c + (∑ i, p.1 i).2 = 0)
    (hides : ∀ i, RandomGiven S (L * ε) (μ.map fun p => (p.1 i, p.2)))
    (noise : ∀ i, NoiseLevel η (μ.map fun p => (p.1 i).2)) (light : ∀ i, ∀ p ∈ μ.support, weight (p.1 i).1 ≤ γ)
    (hη : 0 ≤ η) (length : Fintype.card Col ≤ L) : HasInstance Q ι S ε (Fintype.card Share) 1 L η γ := by
  classical
  let drop (x : (Col → ZMod Q) × (ι → ZMod Q)) : (univ.erase one → ZMod Q) × (ι → ZMod Q) := (fun c => x.1 c, x.2)
  let others (U : Col → ι → ZMod Q) : Matrix ι (univ.erase one) (ZMod Q) := fun r c => U c r
  have small {F : Finset Share} (h : #F ≤ 1) : ∃ i, F = ∅ ∨ F = {i} :=
    (card_le_one_iff_subset_singleton.1 h).imp fun _ => subset_singleton_iff.1
  refine ⟨⟨univ.erase one, Share, μ.map fun p => (others p.2, fun i => drop (p.1 i))⟩, le_rfl,
    (Fintype.card_coe _).trans_le ((card_le_univ _).trans length), fun F hF => ?_, fun F hF => ?_, fun F hF q hq => ?_⟩
  · have rhs (p) (hp : p ∈ μ.support) : ∑ i, (others p.2 *ᵥ (drop (p.1 i)).1 + (drop (p.1 i)).2) = -p.2 one := by
      obtain ⟨unit, zero⟩ := solves p hp
      rw [← add_sum_erase _ _ (mem_univ one), unit, one_smul, add_assoc, ← sum_coe_sort (univ.erase one)] at zero
      rw [neg_eq_of_add_eq_zero_right zero, sum_add_distrib, ← mulVec_sum]
      ext r
      simp only [others, drop, mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    obtain ⟨i, cases⟩ := small hF
    have onto : Function.Surjective fun U => (others U, -U one) := fun ⟨H, z⟩ =>
      ⟨fun c => if h : c ∈ univ.erase one then (H · ⟨c, h⟩) else -z,
        Prod.ext (funext fun r => funext fun c => by simp only [others, dite_eq_left c.2]) (by simp)⟩
    convert (hides i).map (fun x => if F = ∅ then 0 else drop x) _ (.ite _ (.const _) fun _ _ _ => rfl)
      (.prodMk (fun _ _ _ => rfl) (Affine.apply one).neg) onto using 1
    refine μ.map_congr_support fun p hp => Prod.ext ?_ (Prod.ext rfl (rhs p hp))
    rcases cases with rfl | rfl <;> simp
  · obtain ⟨i, rfl | rfl⟩ := small hF
    · simpa [SharedInstance.error, zero_law] using NoiseLevel.zero.mono hη
    · simpa [SharedInstance.error, drop] using noise i
  · obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 hq
    obtain ⟨i, rfl | rfl⟩ := small hF
    · simp
    · rw [sum_singleton]
      exact ((sum_coe_sort (univ.erase one) fun c => if (p.1 i).1 c = 0 then (0 : ℕ∞) else
        if (p.1 i).1 c = 1 then 1 else ⊤).trans_le (sum_le_sum_of_subset (subset_univ _))).trans (light i p hp)

end LpnToLwe
