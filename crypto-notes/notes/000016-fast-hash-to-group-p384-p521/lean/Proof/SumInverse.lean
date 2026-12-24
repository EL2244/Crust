import Proof.Sum
import Proof.Instances

/-! # The inverse of the total branch and of a sum, for p = 7 mod 8 -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

/-- Over all targets, an exact sampler succeeds as often as there are inputs that it serves. -/
theorem ExactOn.sum_card_success {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω] [Nonempty α] [Nonempty β]
    {f : α → β} {S : Set α} {sample : β → Ω → Option α} (h : ∀ y, ExactOn f S y (sample y)) :
    ∑ y, #{ω | (sample y ω).isSome} = #{a | a ∈ S} := by
  simp only [(h _).card_success]
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _]
  exact sum_congr rfl fun y _ => by rw [filter_filter]

namespace Consts

variable {C : Curve} (k : Consts C)

/-- The preimage of P under the total branch that comes from the first or the second source. -/
noncomputable def source (P : C.Point) (c : Bool) : Option C.F :=
  let W := if c then k.eta / (k.x1 - xOf P) else (xOf P - k.x0) / k.eta
  let r := root W
  let t := if c then (if IsSquare (yOf P * r) then r else -r) else (if odd r ↔ ¬IsSquare (yOf P) then r else -r)
  if r ^ 2 = W ∧ (W ≠ 0 ∨ IsSquare (yOf P)) then some t else none

private theorem source_iff (hp : C.p % 8 = 7) {P : C.Point} (hP : P ≠ 0) (c : Bool) (t : C.F) :
    k.source P c = some t ↔
      if c then t ^ 2 = k.eta / (k.x1 - xOf P) ∧ root (-(yOf P * t ^ 3) ^ 2) = yOf P * t ^ 3
      else t ^ 2 = (xOf P - k.x0) / k.eta ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P) := by
  have hy := yOf_ne_zero hP
  cases c <;> simp only [source, Bool.false_eq_true, if_false, if_true, root_neg hp, ne_eq, root_sq_eq_iff hp,
    Option.ite_none_right_eq_some, Option.some.injEq]
  · generalize (xOf P - k.x0) / k.eta = W
    by_cases h0 : W = 0
    · subst h0
      simp only [root_zero, neg_zero, ite_self, pow_eq_zero_iff two_ne_zero, not_true, false_or, true_and]
      exact ⟨fun h => ⟨h.2.symm, by simp [← h.2, not_odd_zero, h.1]⟩,
        fun h => ⟨by simpa [h.1, not_odd_zero] using h.2, h.1.symm⟩⟩
    · have hr := odd_neg_iff (root_ne_zero h0)
      refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ?_⟩
      · subst e; split_ifs with q
        · exact ⟨h.1, q⟩
        · exact ⟨by rw [neg_sq, h.1], by tauto⟩
      · have h1 := root_sq_of_isSquare (a := W) ⟨t, by rw [← h, sq]⟩
        refine ⟨⟨h1, .inl h0⟩, eq_of_sq_eq_of_odd_iff ?_ ?_⟩ <;> split_ifs with q
        · rw [h1, h]
        · rw [neg_sq, h1, h]
        · tauto
        · tauto
  · have h0 := k.otherW_ne_zero hP
    generalize k.eta / (k.x1 - xOf P) = W at h0
    have hr := root_ne_zero h0
    have hn := isSquare_neg_iff (mul_ne_zero hy hr)
    refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ?_⟩
    · subst e; split_ifs with q
      · exact ⟨h.1, (isSquare_mul_cube hr).2 q⟩
      · exact ⟨by rw [neg_sq, h.1], (isSquare_mul_cube (neg_ne_zero.2 hr)).2 (by rw [mul_neg]; exact hn.2 q)⟩
    · have h1 := root_sq_of_isSquare (a := W) ⟨t, by rw [← h, sq]⟩
      refine ⟨⟨h1, .inl h0⟩, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans h1.symm) with rfl | rfl
      · exact if_pos ((isSquare_mul_cube hr).1 e)
      · exact if_neg (hn.1 (by rw [← mul_neg]; exact (isSquare_mul_cube (neg_ne_zero.2 hr)).1 e))

/-- The two sources give every preimage once. -/
theorem source_exact (hp : C.p % 8 = 7) {P : C.Point} (hP : P ≠ 0) :
    ExactOn k.mapTotal Set.univ P (k.source P) := by
  refine ⟨fun c t h => ⟨trivial, (k.mapTotal_eq_iff hP t).2 ?_⟩, fun t _ h => ?_⟩
  · rw [k.source_iff hp hP] at h
    cases c
    exacts [.inl h, .inr h]
  · simp only [k.source_iff hp hP]
    rcases (k.mapTotal_eq_iff hP t).1 h with h | h
    · exact ⟨false, h, fun c e => by cases c; exacts [rfl, (k.bad_disjoint hP h.1 e.1).elim]⟩
    · exact ⟨true, h, fun c e => by cases c; exacts [(k.bad_disjoint hP e.1 h.1).elim, rfl]⟩

variable {α : Type*} (f : α → C.Point)

/-- One try of the inverse of the total branch plus f. The coins are an input of f and a source. -/
noncomputable def trySum (P : C.Point) (c : α × Bool) : Option (C.F × α) :=
  if P - f c.1 = 0 then none else (k.source (P - f c.1) c.2).map (·, c.1)

theorem trySum_exact (hp : C.p % 8 = 7) (P : C.Point) :
    ExactOn (fun c : C.F × α => k.mapTotal c.1 + f c.2) Set.univ P (k.trySum f P) := by
  have key (j c t j') : k.trySum f P (j, c) = some (t, j') ↔
      j = j' ∧ P - f j ≠ 0 ∧ k.source (P - f j) c = some t := by
    simp only [trySum]
    split_ifs with h
    · simp [h]
    · simp [h, and_comm]
  refine ⟨fun ⟨j, c⟩ ⟨t, j'⟩ h => ⟨trivial, ?_⟩, fun ⟨t, j⟩ _ h => ?_⟩
  · obtain ⟨rfl, h0, h⟩ := (key ..).1 h
    exact eq_sub_iff_add_eq.1 ((k.source_exact hp h0).1 c t h).2
  · have e : k.mapTotal t = P - f j := eq_sub_iff_add_eq.2 h
    have h0 : P - f j ≠ 0 := e ▸ k.mapTotal_ne_zero t
    obtain ⟨c, h1, h2⟩ := (k.source_exact hp h0).2 t trivial e
    refine ⟨(j, c), (key ..).2 ⟨rfl, h0, h1⟩, fun ⟨j', c'⟩ h => ?_⟩
    obtain ⟨rfl, -, h⟩ := (key ..).1 h
    rw [h2 c' h]

end Consts
end HashToGroup.Proof
