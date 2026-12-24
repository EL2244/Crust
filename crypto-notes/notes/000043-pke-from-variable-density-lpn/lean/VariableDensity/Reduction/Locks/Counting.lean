import Shared.Complexity.Circuit.Majority
import VariableDensity.Reduction.Reader

/-!
# Counting the votes (Section 4.4)

To open a lock, the program adds up majorities of `R` votes. It takes the copies of one share after the other, so a
counter modulo `R + 1` is enough. The paper first collects the majorities for one bit in the control state. Here they
are added to the string at once.
-/

noncomputable section
namespace VariableDensity
open Complexity Finset

variable {Copy Counter ι A : Type} {R m : ℕ}

/-- A reader can go through a list of copies. -/
theorem Reader.exists_foldl [Zero Counter] [Zero A] (copies : List Copy) (rounds : copies.length = m)
    (step : Copy → F2 → Counter × A → Counter × A) : ∃ M : Reader Copy Counter A m, ∀ votes α,
      copies.foldl (fun memory c => step c (votes c) memory) (0, 0) = (0, α) → M.Finds votes α := by
  subst rounds
  refine ⟨⟨copies.get, fun ρ => step (copies.get ρ)⟩, fun votes α result =>
    ⟨fun n => (copies.take n).foldl (fun memory c => step c (votes c) memory) (0, 0), rfl, fun ρ => ?_,
      by simpa using result⟩⟩
  simp only [List.take_succ_eq_append_getElem ρ.isLt, List.foldl_append]
  rfl

variable [AddCommMonoid A]

/-- The copies come in groups of `R`. Each vote is added to the counter. After the last copy of a group `G`, its
majority `b` adds `effect G b` to the string, and the counter is reset. -/
def tally (effect : ι → F2 → A) : ι × Fin R → F2 → ZMod (R + 1) × A → ZMod (R + 1) × A
  | (G, ρ), vote, (counter, α) =>
    let counter := counter + if vote = 1 then 1 else 0
    if ρ + 1 < R then (counter, α) else (0, α + effect G (if R < 2 * counter.val then 1 else 0))

theorem foldl_tally (effect : ι → F2 → A) (G : ι) (votes : Fin (R + 1) → F2) (α : A) :
    (List.finRange (R + 1)).foldl (fun memory ρ => tally effect (G, ρ) (votes ρ) memory) (0, α) =
      (0, α + effect G (majority votes)) := by
  have early (copies : List (Fin R)) (counter : ZMod (R + 1 + 1)) :
      copies.foldl (fun memory ρ => tally effect (G, ρ.castSucc) (votes ρ.castSucc) memory) (counter, α) =
        (counter + (copies.map fun ρ => if votes ρ.castSucc = 1 then 1 else 0).sum, α) := by
    induction copies generalizing counter with
    | nil => simp
    | cons ρ copies ih => rw [List.foldl_cons, tally, ite_eq_left (by simp), ih, List.map_cons, List.sum_cons, add_assoc counter]
  have counted : (∑ ρ, if votes ρ = 1 then 1 else 0 : ZMod (R + 1 + 1)).val = #{ρ | votes ρ = 1} := by
    rw [sum_boole, ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (by simpa using card_le_univ {ρ | votes ρ = 1}))]
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map, early, zero_add, ← Fin.sum_univ_def, majority,
    Fintype.card_fin, ← counted, Fin.sum_univ_castSucc]
  exact ite_eq_right (lt_irrefl _)

/-- A reader with a counter modulo `R + 1` can add up the effects of all majorities. -/
theorem Reader.exists_majorities [Fintype ι] [NeZero R] (effect : ι → F2 → A) (rounds : Fintype.card (ι × Fin R) = m) :
    ∃ M : Reader (ι × Fin R) (ZMod (R + 1)) A m,
      ∀ votes, M.Finds votes (∑ G, effect G (majority fun ρ => votes (G, ρ))) := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne R)
  let copies (groups : List ι) := groups.flatMap fun G => (List.finRange (R + 1)).map (G, ·)
  obtain ⟨M, finds⟩ := Reader.exists_foldl (m := m) (copies univ.toList) (by simpa [copies] using rounds) (tally effect)
  refine ⟨M, fun votes => finds votes _ ?_⟩
  have total (groups : List ι) (α : A) : (copies groups).foldl (fun memory c => tally effect c (votes c) memory) (0, α) =
      (0, α + (groups.map fun G => effect G (majority fun ρ => votes (G, ρ))).sum) := by
    induction groups generalizing α with
    | nil => simp [copies]
    | cons G groups ih =>
      simp only [copies, List.flatMap_cons, List.foldl_append, List.foldl_map, foldl_tally, List.map_cons, List.sum_cons,
        ← add_assoc]
      exact ih _
  rw [total, zero_add, sum_map_toList]

end VariableDensity
