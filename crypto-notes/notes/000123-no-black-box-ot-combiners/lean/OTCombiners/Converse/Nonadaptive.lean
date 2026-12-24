import OTCombiners.Background.PolyTime
import Shared.Complexity.Classes.Recognized
import Shared.Complexity.PolyTime.Calculus.Matrix
/-!
# Polynomial-time algorithms that ask all their questions at once

The parties of the combiner are of this kind.
-/
noncomputable section
namespace OTCombiners.Converse
open Complexity Shared

variable {Q α β γ : Type} [Coded Q] [Coded α] [Coded β] [Coded γ] {K : ℕ}

/-- Write down a list of questions, ask them, and compute the result from the answers, all in polynomial time. -/
def Nonadaptive (f : (Q → Bitstring) → α → β) : Prop :=
  ∃ (questions : α → List Q) (result : α × List Bitstring → β), PolyTime questions ∧ PolyTime result ∧
    ∀ O x, f O x = result (x, (questions x).map O)

theorem polyTime_of_finite [Finite α] (f : α → β) : PolyTime f :=
  (PTime.finiteCases (f := fun _ => f) (i := fun a => a) (by polytime) fun _ => .const _).polyTime

namespace Nonadaptive
variable {f : (Q → Bitstring) → α → β}

theorem ask {q : α → Q} (hq : PolyTime q) : Nonadaptive fun O x => O (q x) :=
  ⟨fun x => [q x], fun p => p.2.getD 0 [], by polytime, by polytime, fun _ _ => rfl⟩

theorem const (b : β) : Nonadaptive fun (_ : Q → Bitstring) (_ : α) => b :=
  ⟨fun _ => [], fun _ => b, by polytime, by polytime, fun _ _ => rfl⟩

theorem map (hf : Nonadaptive f) (g : α → β → γ) (hg : PolyTime fun p : α × β => g p.1 p.2) :
    Nonadaptive fun O x => g x (f O x) := by
  obtain ⟨questions, result, fast, _, run⟩ := hf
  exact ⟨questions, fun p => g p.1 (result p), fast, by polytime, fun O x => congrArg _ (run O x)⟩

theorem pair {g : (Q → Bitstring) → α → γ} (hf : Nonadaptive f) (hg : Nonadaptive g) :
    Nonadaptive fun O x => (f O x, g O x) := by
  obtain ⟨q, result, _, _, run⟩ := hf
  obtain ⟨q', result', _, _, run'⟩ := hg
  exact ⟨fun x => q x ++ q' x, fun p => (result (p.1, p.2.take (q p.1).length), result' (p.1, p.2.drop (q p.1).length)),
    by polytime, by polytime, fun O x => by simp [run, run']⟩

theorem ofFn {f : (Q → Bitstring) → α → Fin K → β} (h : ∀ r, Nonadaptive (f · · r)) :
    Nonadaptive fun O x => List.ofFn (f O x) := by
  induction K with
  | zero => exact const []
  | succ K ih =>
    simp only [List.ofFn_succ]
    exact ((h 0).pair (ih fun r => h r.succ)).map (fun _ p => p.1 :: p.2) (by polytime)

theorem pi [Inhabited β] {f : (Q → Bitstring) → α → Fin K → β} (h : ∀ r, Nonadaptive (f · · r)) : Nonadaptive f := by
  simpa using (ofFn h).map (fun _ l (r : Fin K) => l.getD r default) (by polytime)

theorem exists_algorithm [Nonempty Q] (hf : Nonadaptive f) :
    ∃ M : OracleAlgorithm α Q Bitstring β, M.IsPolyTime ∧ M.run = f := by
  obtain ⟨questions, result, fast, fast', run⟩ := hf
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let M : OracleAlgorithm α Q Bitstring β :=
    ⟨fun x => (questions x).length, fun x l => (questions x).getD l.length q₀, fun x l => result (x, l)⟩
  have answers (O x) (i : ℕ) (hi : i ≤ (questions x).length) : M.answers O x i = ((questions x).take i).map O := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [OracleAlgorithm.answers, ih (by omega), List.take_succ_eq_append_getElem hi, List.map_append]
      simp [M, Nat.min_eq_left (Nat.le_of_succ_le hi), Nat.lt_of_succ_le hi]
  refine ⟨M, ⟨by dsimp only [M]; polytime, by dsimp only [M]; polytime, fast', ?_⟩, funext₂ fun O x => ?_⟩
  · obtain ⟨c, short⟩ := PBound.add fast.ptime.size (.const (enc q₀).size)
    refine ⟨c, fun x l (hl : l.length < (questions x).length) => ?_⟩
    rw [codeLength_eq, codeLength_eq, show M.query x l = (questions x)[l.length] by simp [M, hl]]
    exact le_trans ((size_enc_le_of_mem (List.getElem_mem hl)).trans (Nat.le_add_right _ _)) (short x)
  · rw [OracleAlgorithm.run, answers O x _ le_rfl, List.take_length, run]

end Nonadaptive
end OTCombiners.Converse
