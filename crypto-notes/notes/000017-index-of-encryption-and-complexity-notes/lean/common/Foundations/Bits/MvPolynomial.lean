import Mathlib
import Foundations.Bits.Degree

/-! The degree of a function of bits equals the smallest degree of a polynomial representing it. -/

noncomputable section

namespace Pke

open MvPolynomial

theorem degLE_iff_mvPolynomial {ι : Type} [Finite ι] {f : (ι → F2) → F2} {d : ℕ} :
    DegLE f d ↔ ∃ p : MvPolynomial ι F2, p.totalDegree ≤ d ∧ ∀ x, f x = MvPolynomial.eval x p := by
  constructor
  · intro h
    induction h using DegLE.induction with
    | monomial T m hT =>
      refine ⟨(∏ i ∈ T, X i.1) * C m, (totalDegree_mul _ _).trans ?_, fun x => by simp [monom, bits, bit]⟩
      simpa using (totalDegree_finsetProd T _).trans (by simpa using hT)
    | zero => exact ⟨0, by simp, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, hp, ep⟩ := hf
      obtain ⟨q, hq, eq⟩ := hg
      exact ⟨p + q, (totalDegree_add p q).trans (max_le hp hq), fun x => by simp [ep, eq]⟩
  · rintro ⟨p, hp, e⟩
    have power (i : ι) (n : ℕ) : DegLE (fun x : ι → F2 => x i ^ n) n := by
      simpa using DegLE.prod (Finset.range n) fun _ _ => degLE_one_iff.2 (IsAffine.apply (δ := fun _ => F2) i)
    refine (DegLE.sum p.support fun s hs => ?_).congr fun x => (e x).trans (eval_eq x p)
    refine ((DegLE.const (d := 0) _).mul (DegLE.prod _ fun i _ => power i (s i))).mono ?_
    exact (Nat.zero_add _).trans_le ((le_totalDegree hs).trans hp)

end Pke
