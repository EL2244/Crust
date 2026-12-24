import PairwiseLevelRanks

/-! One-wise row weights of a sample. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false)
variable {K : Type} [Field K]

lemma dLT (n : ℕ) : finrank K (degreeLT K n) = n := by simpa using (degreeLTEquiv K n).finrank_eq

variable [Fintype K]

variable {R : Type} [Fintype R]

/-- one-wise seeds with strata -/
theorem gen_wise {F J C : Type} [Field F] [Algebra F K] [Fintype J] [DecidableEq J] [Fintype C]
    {φ : C → R → K} {c0 : ℚ} (W : TwoWise φ c0) (c1 : 0 ≤ c0) (hp : 0 < Fintype.card J) (A : J → Finset K)
    (hA : Pairwise fun j j' => Disjoint (A j) (A j')) (hN : ∀ j, 0 < (A j).card) {D : ℕ}
    (hS : ∀ ξ : J → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) (δm : ℕ) :
    SGen F (fun (ω : ∀ j, A j × C) j => (ω j).1.1) (fun ω j => φ (ω j).2) D δm 0
      fun δ om => Ecal (fun j => (A j).card) δ (c0 + om) := by
  classical
  refine ⟨(Pr_false fun ω h => h (hS _ fun j => (ω j).1.2)).le, fun _ _ _ => by unfold Ecal; positivity,
    fun δ _ b b0 hd om h0 _ => ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 b0
  have ht : (b t).map (algebraMap F K) ≠ 0 := by simpa using ht
  refine (prod_mom' (O := fun j => A j × C) (fun j o => ∑ i, φ o.2 i * aeval o.1.1 (b i) = 0) h0 _
    fun j => ?_).trans (prod_Ecal _ _ hN hp ((roots_sum A hA ht).trans (natDegree_map_le.trans (hd t)))
    (by positivity))
  rw [← add_assoc, ← Pr_sub _ fun a => ((b t).map (algebraMap F K)).eval a = 0]
  exact add_le_add (Pr_step _ _ c1 fun ξ h => by
    exact W.one (fun i => aeval ξ.1 (b i)) fun z => h (by
      rw [eval_map_algebraMap]; exact congrFun z t)) le_rfl
end SampledLists
#print axioms SampledLists.gen_wise
