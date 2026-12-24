import RamSpace.Background.Machines

/-!
# Long outputs

An output that is too long to be held is printed piece by piece, and the same space serves for every piece.
-/

namespace RamSpace

open Complexity Function

namespace Compile

variable {x l : List Bool} {s k : ℕ} {c : Cmd} {σ τ : State} {v : ℕ → ℕ}

/-- The same state, if the string `o` had been printed beforehand. -/
def State.after (σ : State) (o : List Bool) : State := { σ with output := o ++ σ.output }

/-- A program does not see what has been printed. -/
theorem Runs.after (h : Runs x s c σ τ) (o : List Bool) : Runs x s c (σ.after o) (τ.after o) := by
  induction h with
  | @atom σ a low =>
    exact (Runs.atom (σ := σ.after o) a (by cases a <;> exact low)).cast (by cases a <;> simp [Atom.apply, State.after])
  | seq _ _ a b => exact a.seq b
  | yes test _ a => exact .yes test a
  | no test _ a => exact .no test a
  | done test => exact .done test
  | again test _ _ a b => exact .again test a b

theorem runs_print (h : v k = stringNumber l) :
    Runs x s (printDigits k) (counters 1 v) ((counters 1 (update v k 0)).after l) := by
  suffices run : Runs x s (printDigits k) ((counters 1 v).focus k 0 l) (((counters 1 v).focus k 0 (digits 0)).after l) by
    rwa [focus_counters, ← digits_stringNumber l, focus_self h, digits_stringNumber] at run
  clear h
  induction l with
  | nil => exact .done holds_focus
  | cons b l ih =>
    refine .again holds_focus (.seq ?_ ((runs_pop (b := b)).after [b])) (ih.after [b])
    cases b
    exacts [.no holds_focus (.atom _ fun _ h => h), .yes holds_focus (.atom _ fun _ h => h)]

/-- The counter 0 says how many pieces are left, and the counter 1 which piece is next. -/
def printPieces (piece : Term) : Cmd := times 0 (compile piece [1] 2 ;; printDigits 2 ;; inc 1)

theorem runs_printPieces {piece : Term} {n i r : ℕ} {y : ℕ → List Bool} (short : n < 2 ^ s)
    (ev : ∀ i < n, Eval x s piece [i] (stringNumber (y i))) (sum : i + r = n) (left : v 0 = r) (index : v 1 = i) :
    ∃ v', Runs x s (printPieces piece) (counters 1 v) ((counters 1 v').after ((List.range' i r).flatMap y)) := by
  induction r generalizing i v with
  | zero => exact ⟨v, .done (nonzero_zero left)⟩
  | succ r ih =>
    obtain ⟨v₁, run, val, same⟩ := correct x s piece (ev i (by omega)) (ρ := [1]) 2 (update v 0 r)
      (.cons (by omega) (by simpa) (by omega) .nil)
    obtain ⟨v₂, rest⟩ := ih (i := i + 1) (v := update (update v₁ 2 0) 1 (i + 1)) (by omega) (by simp [same]) (by simp)
    have round := (runs_dec left (by omega)).seq (run.seq ((runs_print val).seq
      ((runs_inc (k := 1) (n := i) (by simpa [same]) (by omega)).after _)))
    exact ⟨v₂, .again (nonzero_succ left) round ((rest.after (y i)).cast (by simp [State.after, List.range'_succ]))⟩

end Compile

open Compile in
/-- If the number of pieces and each piece are computed, a Turing machine prints them all. -/
theorem Context.Computes.exists_printer {α : Type} {x : α → List Bool} {s n : α → ℕ} (y : α → ℕ → List Bool)
    (hn : (initial x s).Computes n) (hy : ((initial x s).ext fun a => Fin (n a)).Computes fun p => y p.1 p.2) :
    ∃ (T : TuringMachine) (c : ℕ), ∀ a, OutputsInSpace T (x a) ((List.range (n a)).flatMap (y a)) (c * s a + c) := by
  obtain ⟨count, c₁, hn⟩ := hn
  obtain ⟨piece, c₂, hy⟩ := hy
  obtain ⟨T, carriesOut⟩ := (compile count [] 0 ;; clear 1 ;; printPieces piece).exists_machine
  obtain ⟨c, hc⟩ : ∃ c, c = c₁ + c₂ * (c₁ + 1) := ⟨_, rfl⟩
  refine ⟨T, c, fun a => ?_⟩
  have counts : Eval (x a) (c * (s a + 1)) count [] (n a) := (hn a).mono (Nat.mul_le_mul_right _ (by omega))
  have pieces (i) (lt : i < n a) : Eval (x a) (c * (s a + 1)) piece [i] (stringNumber (y a i)) :=
    have index : Nat.size i ≤ c₁ * (s a + 1) := Nat.size_le.2 (lt.trans (hn a).lt)
    (hy ⟨a, i, lt⟩).mono <| calc
      c₂ * (s a + Nat.size i + 1) ≤ c₂ * ((c₁ + 1) * (s a + 1)) := Nat.mul_le_mul_left _ (by rw [Nat.succ_mul]; omega)
      _ ≤ c * (s a + 1) := Nat.mul_assoc .. ▸ Nat.mul_le_mul_right _ (by omega)
  obtain ⟨v, run, val, -⟩ := correct _ _ count counts 0 (fun _ => 0) .nil
  obtain ⟨v', print⟩ := runs_printPieces (v := update v 1 0) counts.lt pieces (zero_add _) (by simpa) (by simp)
  have blank : counters 1 (fun _ => 0) = ⟨1, fun _ => [], []⟩ :=
    congrArg (State.mk 1 · []) (funext fun | 0 => rfl | _ + 1 => rfl)
  rw [List.range_eq_range', ← List.append_nil (List.flatMap ..)]
  exact carriesOut _ _ _ (blank ▸ run.seq (runs_clear.seq print))

end RamSpace
