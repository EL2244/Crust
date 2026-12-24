import Proof.FourthRoot.Inverse
import Proof.SumInverse

/-! # The fourth-root map: relations between inputs, and the mean success rate of the inverse -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

namespace ConstsFourth
variable (k : ConstsFourth C)

private theorem secondPt_not (s : C.F) (b : Bool) : k.secondPt s (!b) = -k.secondPt s b := by
  have : k.secondPt s true = -k.secondPt s false := by unfold secondPt; simpa using k.second_neg _ s _ _
  cases b <;> simp [this]

private theorem coin_neg {u : C.F} (hu : u ≠ 0) {v v' : C.F} (h : v' ^ 2 = v ^ 2) :
    k.coin (-u, v') = ((k.coin (u, v)).1, !(k.coin (u, v)).2) := by
  simp [coin, h, odd_neg_iff hu]

/-- The first point at (-u, ε v) for a sign ε: it is ε times, or in the second branch -ε times, the first point
at (u, v). -/
private theorem firstPt_neg {u v : C.F} (hu : u ≠ 0) (hv : v ≠ 0) :
    k.firstPt (-u, v) = (if IsSquare (g C (k.x0 + k.eta * u ^ 2)) then k.firstPt (u, v) else -k.firstPt (u, v)) ∧
    k.firstPt (-u, -v) = (if IsSquare (g C (k.x0 + k.eta * u ^ 2)) then -k.firstPt (u, v) else k.firstPt (u, v)) := by
  obtain ⟨a1, a2⟩ := k.firstPt_isAff (u := u) hv rfl rfl
  obtain ⟨b1, b2⟩ := k.firstPt_isAff (u := -u) hv (congrArg Prod.fst (k.coin_neg hu rfl)).symm rfl
  obtain ⟨c1, c2⟩ := k.firstPt_isAff (u := -u) (neg_ne_zero.2 hv)
    (congrArg Prod.fst (k.coin_neg hu (neg_sq v))).symm rfl
  have hs : IsSquare (k.coin (u, v)).1 ↔ IsSquare (g C (k.x0 + k.eta * u ^ 2)) := isSquare_mul_sq_iff hv
  simp only [hs, neg_sq] at a1 a2 b1 b2 c1 c2
  split_ifs with q
  · exact ⟨(b1 q).point_eq (a1 q), (c1 q).point_eq (by rw [div_neg]; exact (a1 q).neg)⟩
  · refine ⟨(b2 q).2.point_eq ?_, (c2 q).2.point_eq ?_⟩
    · convert (a2 q).2.neg using 1; rw [← div_neg]; congr 1; ring
    · convert (a2 q).2 using 2; ring

/-- Negating u, and v as well in the first branch, negates the output. -/
theorem mapFourth_neg {u v : C.F} (hu : u ≠ 0) (hv : v ≠ 0) :
    k.mapFourth (-u, if IsSquare (g C (k.x0 + k.eta * u ^ 2)) then -v else v) = -k.mapFourth (u, v) := by
  obtain ⟨h1, h2⟩ := k.firstPt_neg hu hv
  split_ifs at h1 h2 ⊢
  · rw [k.mapFourth_eq (neg_ne_zero.2 hv), k.mapFourth_eq hv, h2, k.coin_neg hu (neg_sq v), secondPt_not]; abel
  · rw [k.mapFourth_eq hv, k.mapFourth_eq hv, h1, k.coin_neg hu rfl, secondPt_not]; abel

/-- With the other sign of v, the first point stays and the second is negated. -/
theorem parts_neg {u v : C.F} (hu : u ≠ 0) (hv : v ≠ 0) :
    let v' := if IsSquare (g C (k.x0 + k.eta * u ^ 2)) then v else -v
    toPt (k.parts (-u) v').1 = toPt (k.parts u v).1 ∧ toPt (k.parts (-u) v').2 = -toPt (k.parts u v).2 := by
  obtain ⟨h1, h2⟩ := k.firstPt_neg hu hv
  have f {u v : C.F} (hv : v ≠ 0) : toPt (k.parts u v).1 = k.firstPt (u, v) := by
    simp only [parts, firstPt, coin, ite_eq_right hv]
  have s {u v : C.F} (hv : v ≠ 0) :
      toPt (k.parts u v).2 = k.secondPt (k.coin (u, v)).1 (k.coin (u, v)).2 := by
    simp only [parts, secondPt, coin, ite_eq_right hv, decide_eq_true_eq]
  intro v'
  simp only [v']
  split_ifs at h1 h2 ⊢
  · rw [f hv, f hv, s hv, s hv, h1, k.coin_neg hu rfl, secondPt_not]; exact ⟨rfl, rfl⟩
  · rw [f (neg_ne_zero.2 hv), f hv, s (neg_ne_zero.2 hv), s hv, h2, k.coin_neg hu (neg_sq v), secondPt_not]
    exact ⟨rfl, rfl⟩

/-- Of the 2 (p - 1) coins with s not 0, a fraction p / 2n succeeds on average over the points. -/
theorem sum_card_sampleFourth : ∑ P, #{c | (k.sampleFourth P c).isSome} = C.p * (C.p - 1) := by
  rw [ExactOn.sum_card_success k.sampleFourth_exact]
  rw [show C.p * (C.p - 1) = #((univ : Finset C.F) ×ˢ univ.erase (0 : C.F)) by
    rw [card_product, card_erase_of_mem (mem_univ _), card_univ, card_F]]
  congr 1; ext; simp

end ConstsFourth
end HashToGroup.Proof
