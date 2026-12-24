import SmallMemory.Parties.Compile
import SmallMemory.Parties.Outcomes
import SmallMemory.Parties.Secrets

/-!
# Every easy order gives an efficient protocol

If the timetable can be computed in polynomial time and has polynomially many slots, then Alice and Bob are efficient players.
So an efficient streaming protocol carries out Construction 4.2, with `N poly(n)` steps for each job.
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography

instance : Coded Task := .comap (fun κ => decide (κ = .table)) (by rintro (_ | _) (_ | _) <;> simp)

/-- The timetable is computed in polynomial time from `n` and the number of the job, which is written in binary. The number of
slots is computed in unary, so it is polynomial. -/
structure Timetable.IsEasy (O : ℕ → Timetable) : Prop where
  length ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n : α → ℕ⦄ : PTime e n → BTime e fun a => (O (n a)).length
  lastSlot ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n : α → ℕ⦄ : PTime e n → PTime e fun a => (O (n a)).lastSlot
  task ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n p : α → ℕ⦄ : PTime e n → BTime e p → PTime e fun a => (O (n a)).task (p a)
  level ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n p : α → ℕ⦄ : PTime e n → BTime e p → BTime e fun a => (O (n a)).level (p a)
  vertex ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n p : α → ℕ⦄ : PTime e n → BTime e p → BTime e fun a => (O (n a)).vertex (p a)
  speaker ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n p : α → ℕ⦄ : PTime e n → BTime e p → PTime e fun a => (O (n a)).aliceSpeaks (p a)

section
variable {h : ℕ → ℕ} {O : ℕ → Timetable} (hh : PolyTime h) (easy : Timetable.IsEasy O)
include hh easy

theorem alice_isEfficient : Player.IsEfficient fun n => alice n (h n) (O n) := by
  obtain ⟨length, lastSlot, task, level, vertex, -⟩ := easy
  refine ⟨by polytime, by polytime, PTime.self, by dsimp only; polytime, fun α e n r H s hn hr hs => hashTime_query hn ?_,
    fun α e n r s y hn hr hs hy => ?_, fun α e n r s y w c hn hr hs hy hw hc => ?_⟩
  · polytime [ptime_rowInput, ptime_finOfNat]
  · dsimp only; polytime [ptime_bin, btime_num, btime_size, ptime_finOfNat]
  · dsimp only; polytime [btime_num, ptime_finOfNat]

theorem bob_isEfficient : Player.IsEfficient fun n => bob n (h n) (O n) := by
  obtain ⟨length, lastSlot, task, level, vertex, -⟩ := easy
  refine ⟨by polytime, by polytime, by dsimp only; polytime, by dsimp only; polytime, fun α e n r H s hn hr hs => ?_,
    fun α e n r s y hn hr hs hy => ?_, fun α e n r s y w c hn hr hs hy hw hc => ?_⟩
  · exact hashTime_ite (by polytime)
      (hashTime_table hn (hh.call hn) hs.fst (by polytime) (by polytime) (by polytime [ptime_finOfNat]) (by polytime [btime_size]))
      (hashTime_key hn (hh.call hn) hs.fst hs.snd.snd)
  · dsimp only; polytime [btime_size]
  · dsimp only; polytime [ptime_finOfNat]

end

/-- **The costs of Construction 4.2 in any order.** -/
theorem exists_protocol {h : ℕ → ℕ} (hh : PolyTime h) (O : ∀ n, Order n (h n))
    (easy : Timetable.IsEasy fun n => (O n).toTimetable) :
    ∃ (P : ∀ n, StreamingProtocol (Input n) (Output n)) (k : ℕ → ℕ), StreamingProtocol.IsEfficient P ∧ Shared.PolyBounded k ∧
      ∀ n, (P n).CarriesOut (construction n (h n)) ∧ (P n).steps ≤ 2 ^ (n + 1) * ((O n).length + 1) * k n ∧
        (P n).messages ≤ 1 + changes (O n).aliceSpeaks (O n).length := by
  have ⟨length, _, _, _, _, speaker⟩ := easy
  obtain ⟨P, k, efficient, small, plays⟩ := Dialogue.exists_streaming (fun n => dialogue n (h n) (O n).toTimetable)
    (alice_isEfficient hh easy) (bob_isEfficient hh easy) (by polytime) (by polytime) (by polytime) (by dsimp only; polytime)
    fun _ _ _ _ hn hr => speaker hn (by polytime)
  refine ⟨P, k, efficient, small, fun n => ?_⟩
  obtain ⟨⟨write, injective, same⟩, steps, messages⟩ := plays n
  have two : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow n.succ_ne_zero
  refine ⟨⟨write ∘ (O n).write, injective.comp (O n).write_injective, fun H => by rw [same, run_dialogue]; rfl⟩,
    steps.trans (Nat.mul_le_mul_right _ ?_), messages.trans_eq (congrArg (1 + ·) ?_)⟩
  · simp only [round, Nat.mul_succ]
    omega
  · exact (changes_div _ _ _).trans (congrArg _ (job_round two))

end SmallMemory.Parties
