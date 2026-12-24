import EKEX.Program

/-! # The program exists for every order of Alice's search -/

namespace EKEX
open Complexity
variable {P : Protocol} (I : Implementation P)

theorem Implementation.length_records_first (first mem) (H outcome salt) (ls : List (Fin 8)) :
    (({ I with first := first, first_mem := mem } : Implementation P).derive H outcome salt ls).records.length =
      (I.derive H outcome salt ls).records.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [Implementation.derive, Implementation.derive]
    cases outcome l <;> dsimp only <;> (try split_ifs) <;> simp [ih]

/-- Alice may search in any order. -/
theorem programExists_any_order (swap : Bool) : ∃ I₀ : Implementation (eKEX.protocol swap), ∀ first mem,
    let I : Implementation _ := { I₀ with first := first, first_mem := mem }
    I.Admissible ∧ I.TwoParty (244 + swap.toNat) (2 ^ 90) ∧ I.FewQueries (2 ^ 80) ∧ I.Decodable (2 ^ 86) ∧ I.meanBytes ≤ 321 * 10 ^ 9 := by
  obtain ⟨I, ⟨short, efficient, joint, c⟩, twoParty, few, decodable, bytes⟩ := programExists swap
  refine ⟨I, fun first mem => ⟨⟨short, efficient, joint, c.played, c.ideal, c.agree, c.stops_rarely⟩, ?_, few, decodable, le_trans (le_of_eq ?_) bytes⟩⟩
  · have same : ({ I with first := first, first_mem := mem } : Implementation _).sent = I.sent := funext fun o => by cases o <;> rfl
    unfold Implementation.TwoParty at twoParty ⊢
    rw [same]
    exact twoParty
  simp only [Implementation.meanBytes, Implementation.randomSession, ex_law]
  exact Law.ex_congr _ fun x => congrArg (fun n : ℕ => (n : ℝ) * len I.Record / 8) (I.length_records_first first mem ..)

end EKEX
