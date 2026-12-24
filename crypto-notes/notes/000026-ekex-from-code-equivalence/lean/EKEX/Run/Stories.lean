import EKEX.Run.Plans

/-! # With equal coins, the real scripts tell the ideal numbers -/

noncomputable section
namespace EKEX.Parameters
open Matrix Run Schedule
variable (P : Parameters) (a : Bool) (A B N : Fin (P.last + 3) → Value)

theorem ideal_tells : Tells (P.idealScripts N) (P.idealScripts N).1.value (P.idealScripts N).2 :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ h => absurd h Bool.false_ne_true, fun _ => Bool.false_ne_true,
    fun r => ⟨(1, fun _ => false), (wideTurn_one ..).trans (LinearMap.ext fun _ => funext fun _ => (one_mul _).symm)⟩⟩

theorem told_eq {t : ℕ} (h : t ≤ P.last) : told (numbers a A B) t =
    if t % 2 = a.toNat then Secrets.ξ (a, A) t else Secrets.η (a, B) (t + 1) - Λ (Secrets.ξ (a, A)) t := by
  have := a.toNat_le
  simpa only [Nat.cast_succ, add_sub_cancel_right, Λ_eq, show (t + 1 + a.toNat) % 2 = 1 ↔ t % 2 = a.toNat by omega] using
    told_numbers a A B (k := t + 1) (by omega)

theorem real_tells (pos : 0 < P.last) :
    Tells (P.realScripts (a, A) (a, B)) (P.idealScripts (numbers a A B)).1.value (P.idealScripts (numbers a A B)).2 := by
  have := a.toNat_le
  refine ⟨fun r _ h => ?_, fun r _ => ?_, fun r (lt : r < P.last) h => ?_, ?_, (P.ideal_tells _).permutes⟩
  · have own : (P.last - r) % 2 = a.toNat := not_not.1 (mt (P.relays_iff (a, A) r).2 h)
    exact (ite_eq_left own).trans ((P.told_eq a A B (Nat.sub_le ..)).trans (ite_eq_left own)).symm
  · simp only [realScripts, idealScripts, Secrets.bobScript, Secrets.Leads, P.told_eq a A B (Nat.sub_le ..),
      change_numbers a A B (Nat.sub_le P.last r), show (P.last - r + a.toNat) % 2 = 0 ↔ (P.last - r) % 2 = a.toNat by omega]
    by_cases own : (P.last - r) % 2 = a.toNat <;> simp only [own, ite_true, ite_false, neg_mulVec, one_mulVec]
    abel
  · have other : ¬(P.last - (r + 1)) % 2 = a.toNat := (P.relays_iff (a, A) _).1 h
    simp only [realScripts, idealScripts, Secrets.aliceScript, Secrets.Leads, P.told_eq a A B (Nat.sub_le ..),
      change_numbers a A B (Nat.sub_le P.last r), other, show (P.last - r + a.toNat) % 2 = 0 by omega,
      show (P.last - r) % 2 = a.toNat by omega, ite_true, ite_false, one_mulVec]
    rw [show ((P.last - r : ℕ) : ℤ) = (P.last - (r + 1) : ℕ) + 1 by omega]; abel
  · simp only [realScripts, relays_iff]; omega

variable {P} in
theorem claim_eq (s : Secrets P.last) :
    claim s = if s.1 then -(2⁻¹ : F) • (s.2 ⟨0, by omega⟩).second else (s.2 ⟨1, by omega⟩).first := by
  rw [← drawn_eq s, ← drawn_eq s]; rfl

/-- **Each party chose one of the two final numbers,** and these are the same functions of the values in either story. -/
theorem finalNumbers_eq (pos : 0 < P.last) :
    finalNumbers (a, B) (valueIn (P.realScripts (a, A) (a, B)) P.last) = (fun j => claim (j, numbers a A B)) ∧
      claim (a, numbers a A B) = claim (a, A) := by
  have zero : told (numbers a A B) 0 = _ := P.told_eq a A B (Nat.zero_le _)
  have before : told (numbers a A B) (-1) = _ := told_numbers a A B (Nat.zero_le _)
  have claims (j) : claim (j, numbers a A B) =
    if j then -(2⁻¹ : F) • (told (numbers a A B) (-1)).second else (told (numbers a A B) 0).first := rfl
  have none (ξ) : Λbefore ξ 0 = 0 := by ext; simp [Λbefore, convolve, coefficient]
  have one (ξ) : Λ ξ 0 = (2⁻¹ : F) • ξ (-1) := by simp [Λ, Finset.sum_range_succ, coefficient]
  simp only [claims, zero, before, none, one, valueIn, realScripts, Secrets.aliceScript, Secrets.bobScript, Secrets.Leads, Nat.sub_self,
    show P.last - (P.last - 1) = 1 by omega]
  refine ⟨funext fun j => ?_, by cases a <;> simp [claim]⟩
  cases a <;> cases j <;> simp [finalNumbers, Value.first, Value.second, Secrets.ξ] <;> constructor <;> ring

end EKEX.Parameters
