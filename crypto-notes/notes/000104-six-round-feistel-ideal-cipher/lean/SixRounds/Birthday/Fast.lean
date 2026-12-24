import SixRounds.Birthday.Fast.Tables
import SixRounds.Birthday.Fast.Run
import SixRounds.Birthday.Instances

/-!
# The simulator as a machine with `O(q²)` steps

This is the paper's Lemma 19.4. The automaton of `Fast.Simulator` follows the simulator in `O(q²)` steps (`Fast.Run`). Here we
check that each step takes constant time, and that the two constructions have operations that take constant time.
-/

noncomputable section
namespace SixRounds.Birthday
open Network Cryptography

set_option synthInstance.maxSize 1000

namespace Family
attribute [local instance] Rep.self
variable (F : Family)

/-! ## Storing the state -/

protected abbrev Job (i : F.ι) : Type := Job F.r (F.A i).Key (F.block.Data (F.A i))
protected abbrev Agenda (i : F.ι) : Type := Agenda F.r (F.A i).Key (F.tag.Data (F.A i)) (F.A i).Word (F.block.Data (F.A i))
protected abbrev Worker (i : F.ι) : Type := Worker F.r (F.A i).Key (F.tag.Data (F.A i)) (F.A i).Word (F.block.Data (F.A i))

instance : Rep F.A F.Agenda := .comap F.A fun _ a => (a.awake, a.asleep, a.row, a.column)
instance : Rep F.A F.Worker := .comap F.A fun _ s => (s.memory, s.capacity, s.agenda, s.query, s.moves)

section
variable {F} {α : F.ι → Type} [Rep F.A α] {a : ∀ i, α i → F.Agenda i} {s : ∀ i, α i → F.Worker i} {m n : ∀ i, α i → ℕ}

theorem agenda_fields (h : ConstTime F.A a) :
    ConstTime F.A fun i x => ((a i x).awake, (a i x).asleep, (a i x).row, (a i x).column) := h

theorem worker_fields (h : ConstTime F.A s) :
    ConstTime F.A fun i x => ((s i x).memory, (s i x).capacity, (s i x).agenda, (s i x).query, (s i x).moves) := h

@[const_time] theorem awake (h : ConstTime F.A a) : ConstTime F.A fun i x => (a i x).awake := (agenda_fields h).fst
@[const_time] theorem asleep (h : ConstTime F.A a) : ConstTime F.A fun i x => (a i x).asleep := (agenda_fields h).snd.fst
@[const_time] theorem row (h : ConstTime F.A a) : ConstTime F.A fun i x => (a i x).row := (agenda_fields h).snd.snd.fst
@[const_time] theorem column (h : ConstTime F.A a) : ConstTime F.A fun i x => (a i x).column := (agenda_fields h).snd.snd.snd
@[const_time] theorem memory (h : ConstTime F.A s) : ConstTime F.A fun i x => (s i x).memory := (worker_fields h).fst
@[const_time] theorem capacity (h : ConstTime F.A s) : ConstTime F.A fun i x => (s i x).capacity := (worker_fields h).snd.fst
@[const_time] theorem agenda (h : ConstTime F.A s) : ConstTime F.A fun i x => (s i x).agenda := (worker_fields h).snd.snd.fst
@[const_time] theorem query (h : ConstTime F.A s) : ConstTime F.A fun i x => (s i x).query := (worker_fields h).snd.snd.snd.fst
@[const_time] theorem moves (h : ConstTime F.A s) : ConstTime F.A fun i x => (s i x).moves := (worker_fields h).snd.snd.snd.snd

@[const_time] theorem agenda_mk {S : ∀ i, α i → Finset (F.Job i)} {S' : ∀ i, α i → Finset (F.Point i × F.Job i)}
    (hS : ConstTime F.A S) (hS' : ConstTime F.A S') (hm : ConstTime F.A m) (hn : ConstTime F.A n) :
    ConstTime F.A fun i x => Agenda.mk (S i x) (S' i x) (m i x) (n i x) := hS.pair (hS'.pair (hm.pair hn))

@[const_time] theorem worker_mk {M : ∀ i, α i → F.Memory i} {z : ∀ i, α i → Option (F.Point i)} (hM : ConstTime F.A M)
    (hm : ConstTime F.A m) (ha : ConstTime F.A a) (hz : ConstTime F.A z) (hn : ConstTime F.A n) :
    ConstTime F.A fun i x => Worker.mk (M i x) (m i x) (a i x) (z i x) (n i x) := hM.pair (hm.pair (ha.pair (hz.pair hn)))

end

/-- As records, the jobs come in the order of the simulator's search. -/
theorem picksFirst (i : F.ι) : PicksFirst (Record.least F.A (β := F.Job) i) where
  succeeds mem := mt Record.least_eq_none.1 (Finset.ne_empty_of_mem mem)
  mem found := (Record.least_eq_some.1 found).1
  first found t' mem before := (Record.least_eq_some.1 found).2 t' mem <| by
    obtain ⟨_, _, h⟩ | ⟨_, h⟩ := before
    · exact .left _ _ h
    refine .right _ (Prod.lex_def.2 (.inl (Prod.lex_def.2 ((Prod.lex_def.1 h).imp_right (And.imp_right fun h => ?_)))))
    exact Prod.lex_def.2 ((Prod.lex_def.1 h).imp_right (And.imp_right fun h => Prod.lex_def.2 (.inl h)))

/-- **A machine with `O(q²)` steps does as well as the simulator** whose table has `c q` entries in each round. -/
theorem exists_machine (c : ℕ) : ∃ (M : Machine F.tag F.block) (T : ℕ), ∀ i [Finite (F.block.Data (F.A i))] {C primitive q qS ε},
    Convinces ((F.net i).simulator (c * q)) C primitive (idealCipher _ _) q qS ε →
      ∀ time ≥ T * q ^ 2, Simulates (M.simulator (F.A i) F.r q qS time) C primitive q qS ε := by
  obtain ⟨M, simulates⟩ := Automaton.exists_machine (fun i => (F.net i).automaton (Record.least F.A (β := F.Job) i))
    (F.r * c, F.r) (fun _ x => { memory := ([], x.2), capacity := x.1 - F.r }) F.isRecord.2 (by const_time)
    (by simp only [automaton]; const_time) (by simp only [automaton]; const_time)
    (by simp only [automaton]; const_time) (by simp only [automaton]; const_time)
  refine ⟨M, steps F.r c 1, fun i _ _ _ q _ _ h time enough => simulates i (n := F.r * (c * q) + F.r) (by ring) ?_⟩
  simpa only [Nat.add_sub_cancel] using (F.picksFirst i).convinces ((steps_le ..).trans enough) h

end Family

/-! ## The two constructions -/

/-- Ten Feistel rounds, on every alphabet. -/
abbrev feistelFamily : Family where
  A A := A
  tag := .key
  block := .word ⊗ .word
  net A := feistelNetwork A.Key A.Word
  isRecord := ⟨trivial, trivial, trivial⟩
  width := ⟨2, fun _ => rfl⟩
  flip := .var
  point := show ConstTime (·) fun A (x : _ × _) => (feistelNetwork A.Key A.Word).point x.1 x.2 by
    simp only [feistelNetwork]; const_time
  next := show ConstTime (·) fun A (x : _ × _ × _) => (feistelNetwork A.Key A.Word).next x.1 x.2.1 x.2.2 by
    simp only [feistelNetwork]; const_time
  between := show ConstTime (·) fun A (x : _ × _) => (feistelNetwork A.Key A.Word).between x.1 x.2 by
    simp only [feistelNetwork]; const_time
  solve k _ d := show ConstTime (·) fun A (x : _ × _) => ((feistelNetwork A.Key A.Word).solve d x.1 x.2).getD k 0 by
    interval_cases k <;> cases d <;> simp [feistelNetwork] <;> const_time

/-- Eight Even–Mansour rounds, on every alphabet in which the key can be recovered from an inner round key. -/
abbrev evenMansourFamily : Family where
  ι := {A : Alphabet // ∀ i : Fin 9, i ≠ 0 → i ≠ 8 → ∀ k, A.keyOf i (A.roundKey i k) = k}
  A A := A.1
  tag := .bit
  block := .word
  net A := evenMansourNetwork (A.1.roundKey ·) (A.1.keyOf ·) A.2
  isRecord := ⟨trivial, trivial⟩
  width := ⟨1, fun _ => rfl⟩
  flip := by simp only [evenMansourNetwork]; const_time
  point := by simp only [evenMansourNetwork]; const_time
  next := by simp only [evenMansourNetwork]; const_time
  between := by simp only [evenMansourNetwork]; const_time
  solve k _ d := by interval_cases k <;> simp [evenMansourNetwork] <;> const_time

end SixRounds.Birthday
