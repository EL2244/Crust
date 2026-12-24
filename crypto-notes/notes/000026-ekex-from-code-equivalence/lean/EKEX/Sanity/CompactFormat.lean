import EKEX.Statements.Processors
import EKEX.Processor.Examples

/-! # A compact format can show everything

The first 322 GB hold the first batch and the key. The other seven batches follow, if there is a second. -/

noncomputable section
namespace EKEX
open Complexity
variable {P : Protocol} (I : Implementation P)

/-- Every session has a first batch. -/
theorem Implementation.len_record_le : (len I.Record : ℝ) / 8 ≤ I.meanBytes := by
  have first (H outcome salt l later) : 1 ≤ (I.derive H outcome salt (l :: later)).records.length := by
    rw [Implementation.derive]
    cases outcome l with
    | stopped => exact le_rfl
    | completed => dsimp only; split_ifs <;> exact Nat.le_add_left 1 _
  rw [Implementation.meanBytes, Implementation.randomSession, ex_law]
  refine (Law.ex_const _ _).ge.trans (Law.ex_mono _ fun x => div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_) (by norm_num))
  rw [Implementation.session, List.finRange_succ]
  exact Nat.one_le_cast.2 (first ..)

theorem compactShowsAll : CompactShowsAll := fun P I bytes => by
  have record : len I.Record ≤ 8 * 321 * 10 ^ 9 := by
    exact_mod_cast (by linarith [I.len_record_le] : (len I.Record : ℝ) ≤ 8 * 321 * 10 ^ 9)
  obtain ⟨L₁, L₂, h₁, h₂⟩ : ∃ L₁ L₂ : ℕ, L₁ = 40250000000 ∧ L₂ = 281750000000 := ⟨_, _, rfl, rfl⟩
  obtain ⟨head, _, heads⟩ := Unrolling.exists_format (In := Option I.Record × Option Key) (L := L₁) (by rw [h₁]; circuit)
  obtain ⟨tail, _, tails⟩ := Unrolling.exists_format (In := Fin 7 → Option I.Record) (L := L₂) (by rw [h₂]; circuit)
  refine ⟨L₁ + L₂, by omega, fun x => Fin.append (fun i => some ((head (x.1 0, x.2) i).getD fun _ => false))
    fun i => if (x.1 1).isSome then some ((tail (fun l => x.1 l.succ) i).getD fun _ => false) else none, by circuit, fun t key => ?_, ?_⟩
  · refine ⟨if t 1 = none then L₁ else L₁ + L₂, Fin.addCases (fun i => ?_) fun i => ?_, by split_ifs <;> omega⟩ <;>
      obtain h | ⟨_, h⟩ := (t 1).eq_none_or_eq_some <;> simp [h] <;> omega
  have shown {o : Option Cell} {b v} (h : o.map (· b) = some v) : o.getD (fun _ => false) b = v := by cases o <;> simp_all
  rintro (⟨l, j⟩ | j)
  swap
  · obtain ⟨i, b, same⟩ := heads (.inr j)
    exact ⟨i.castAdd L₂, b, fun R key => by simp only [Fin.append_left]; exact shown (same _)⟩
  cases l using Fin.cases with
  | zero =>
    obtain ⟨i, b, same⟩ := heads (.inl j)
    exact ⟨i.castAdd L₂, b, fun R key => by simp only [Fin.append_left]; exact shown (same _)⟩
  | succ l =>
    obtain ⟨i, b, same⟩ := tails ⟨l, j⟩
    refine ⟨i.natAdd L₁, b, fun R key => ?_⟩
    simp only [Fin.append_right]
    split_ifs with second
    · exact shown (same _)
    have ended : R.transcript l.succ = none := List.getElem?_eq_none ((by simpa [Implementation.Result.transcript] using second :
      R.records.length ≤ 1).trans (Nat.le_add_left 1 l))
    change _ = wiresOf (R.transcript l.succ) j
    rw [ended]
    rcases j with _ | _ <;> rfl

end EKEX
