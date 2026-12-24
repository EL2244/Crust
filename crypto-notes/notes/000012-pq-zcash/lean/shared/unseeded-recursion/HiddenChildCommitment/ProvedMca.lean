import HiddenChildCommitment.BuiltCommitment
import CorrelatedAgreementBound
import ExceptionalChallengeCount
/-! Mutual correlated agreement (MCA) for three commitment levels near the Johnson radius, from the theorem bad_count and integer certificates. -/
open Finset Polynomial Classical
namespace TowerProofs.AgreeCount
theorem mca_of {K : Type} [Field K] [Fintype K] [CharP K 2] {pt : ℕ → K} {n k a B} (m b H) (i : Function.Injective fun x : Fin n => pt x)
    (h : 0 < k ∧ k ≤ a ∧ a ≤ n ∧ CorrAgreeCount.Cert n (k - 1) a m b H ∧ CorrAgreeCount.bound n (k - 1) a b H ≤ B) : MCA pt n k a B := fun u v => by
  obtain ⟨k0, ka, an, c, e⟩ := h
  have d : ∀ p : K[X], p.degree < k ↔ p.natDegree ≤ k - 1 := fun p => by
    by_cases z : p = 0; simp [z]; rw [← natDegree_lt_iff_degree_lt z]; omega
  rw [← Fintype.card_fin n] at an c e
  refine (CorrAgreeCount.bad_count (f := u) (g := v) i (by omega) an 2 m b H _ le_rfl c.count _ fun z y => ?_).trans e
  obtain ⟨I, l, ⟨p, x, w⟩, y⟩ := (mem_filter.1 y).2
  exact ⟨p, (d p).1 x, l.trans (card_le_card fun j o => mem_filter.2 ⟨mem_univ _, w j o⟩), fun ⟨r, s, a, b, t⟩ => y ⟨r, s, (d r).2 a, (d s).2 b, fun j o => t j (w j o)⟩⟩
/-- the premise MCA at the child's three levels -/
theorem mca_hcChild : ∀ u ∈ [s0, s1, so], MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B := by
  have i : ∀ n ≤ 2 ^ 32, Function.Injective fun x : Fin n => ptE x := fun n l x y e => Fin.ext (om_inj cantor 32 le_rfl _ (by omega) _ (by omega) e)
  simp only [List.forall_mem_cons]
  exact ⟨mca_of 6 46 264 (i _ (by decide)) (by decide +kernel), mca_of 8 135 895 (i _ (by decide)) (by decide +kernel), mca_of 5 212 1053 (i _ (by decide)) (by decide +kernel), nofun⟩
#print axioms mca_hcChild
end TowerProofs.AgreeCount
