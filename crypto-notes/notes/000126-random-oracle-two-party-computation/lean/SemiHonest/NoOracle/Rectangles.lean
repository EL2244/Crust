import SemiHonest.Background.LookAlike

/-!
# Without an oracle, the transcript is all that passes between the parties

The pairs of tapes that lead to a given transcript form a rectangle. So a party's tape can be drawn afresh, given its own
input and the transcript, without changing anything. It follows that a simulator need only produce the transcript, as in the
proof of Corollary 9.3, and that Alice's output depends on Bob's input only through the transcript.
-/

noncomputable section
namespace SemiHonest
open Classical Cryptography

namespace Party
variable {Z V M X O : Type} (p : Party Z V M X O) (turn : ℕ) (H : Z → V) (x : X) (r : p.Tape) (t : List M)

/-- With the input `x` and the tape `r`, the party would have sent its messages in `t`. -/
def Follows : Prop := ∀ n < t.length, n % 2 = turn → t[n]? = some ((p.say x r (t.take n)).run H)

@[simp] theorem follows_nil : p.Follows turn H x r [] := by simp [Follows]

theorem follows_snoc (m : M) :
    p.Follows turn H x r (t ++ [m]) ↔ p.Follows turn H x r t ∧ (t.length % 2 = turn → (p.say x r t).run H = m) := by
  simp only [Follows, List.length_append, List.length_singleton, Nat.forall_lt_succ_right]
  refine and_congr (forall_congr' fun n => imp_congr_right fun lt => ?_) (by simp [eq_comm (a := m)])
  rw [List.getElem?_append_left lt, List.take_append_of_le_length lt.le]

/-- A random tape, among those that fit the input `x`, the transcript `t` and the output `o`. -/
def explain (o : O) : Law p.Tape := p.tape.cond fun r => p.Follows turn H x r t ∧ (p.output x r t).run H = o

end Party

/-- A sample `r` can be drawn afresh given `T r`. -/
theorem ex_redraw {ρ β : Type} (μ : Law ρ) (T : ρ → β) (fits : β → ρ → Prop) (h : ∀ r r', fits (T r) r' ↔ T r' = T r)
    (φ : β → ρ → ℝ) : (μ.ex fun r => φ (T r) r) = μ.ex fun r => (μ.cond (fits (T r))).ex (φ (T r)) := by
  rw [← μ.ex_ex_cond T φ, Law.ex_map]
  exact μ.ex_congr fun r => by simp only [← h]

namespace Protocol
variable {X Y OA OB : Type} (P : Protocol X Y OA OB) (H : P.Oracle) (x : X) (r : P.alice.Tape) (y : Y) (s : P.bob.Tape)

@[simp] theorem history_length (n : ℕ) : (P.history H x r y s n).length = n := by
  induction n <;> simp [history, *]

/-- **The rectangle property.** The messages are `t` if and only if each party would have sent its own. -/
theorem history_eq_iff_follows (n : ℕ) (t : List P.Message) :
    P.history H x r y s n = t ↔ t.length = n ∧ P.alice.Follows 0 H x r t ∧ P.bob.Follows 1 H y s t := by
  induction n generalizing t with
  | zero => cases t <;> simp [history]
  | succ n ih =>
    obtain rfl | ⟨t, m, rfl⟩ := t.eq_nil_or_concat'
    · simp [history]
    simp only [List.length_append, List.length_singleton, history, List.append_singleton_inj, Party.follows_snoc]
    have := ih t
    grind

theorem history_alice_eq_iff (r' : P.alice.Tape) (n : ℕ) :
    P.alice.Follows 0 H x r' (P.history H x r y s n) ↔ P.history H x r' y s n = P.history H x r y s n := by
  have := (P.history_eq_iff_follows H x r y s n _).1 rfl
  simp [history_eq_iff_follows, this.2.2]

theorem history_bob_eq_iff (s' : P.bob.Tape) (n : ℕ) :
    P.bob.Follows 1 H y s' (P.history H x r y s n) ↔ P.history H x r y s' n = P.history H x r y s n := by
  have := (P.history_eq_iff_follows H x r y s n _).1 rfl
  simp [history_eq_iff_follows, this.2.1]

/-- The transcript and the two outputs, for a given oracle, inputs and tapes. -/
def result : List P.Message × OA × OB :=
  let t := P.history H x r y s P.messages
  (t, (P.alice.output x r t).run H, (P.bob.output y s t).run H)

namespace NoOracle
variable {P} (no : P.NoOracle)

/-- The one oracle on no points. -/
def oracle : P.Oracle := fun z => IsEmpty.elim no z

include no in
theorem queriesAtMost (k : ℕ) : P.QueriesAtMost k := fun _ _ _ => by
  have : IsEmpty P.Point := no
  simp

theorem ex_execute (φ : P.Execution → ℝ) : (P.execute x y).ex φ = P.alice.tape.ex fun r => P.bob.tape.ex fun s =>
    let w := P.result no.oracle x r y s
    φ ⟨no.oracle, w.1, P.alice.view 0 x r w.1 no.oracle, P.bob.view 1 y s w.1 no.oracle, w.2⟩ := by
  refine Eq.trans (Law.ex_congr (unif _) fun H => ?_) (Law.ex_const _ _)
  obtain rfl : H = no.oracle := funext fun z => IsEmpty.elim no z
  rfl

include no in
/-- Without an oracle, the simulators need only produce the transcript. -/
theorem secure_of_transcript {F : Task X Y OA OB} {T : ℕ} {δ : ℝ}
    (simA : X → OA → Law (List P.Message)) (simB : Y → OB → Law (List P.Message))
    (hA : ∀ x y, Close δ ((P.execute x y).map fun e => (e.transcript, e.outputs))
      ((F x y).bind fun o => (simA x o.1).map fun t => (t, o)))
    (hB : ∀ x y, Close δ ((P.execute x y).map fun e => (e.transcript, e.outputs))
      ((F x y).bind fun o => (simB y o.2).map fun t => (t, o))) : P.Secure F T δ := by
  let H := no.oracle
  refine ⟨fun x o => (simA x o).bind fun t => (P.alice.explain 0 H x t o).map fun r => (H, P.alice.view 0 x r t H),
    fun y o => (simB y o).bind fun t => (P.bob.explain 1 H y t o).map fun s => (H, P.bob.view 1 y s t H),
    fun x y => ⟨.of_close ?_, .of_close ?_⟩⟩
  · refine ((Close.of_eq (Law.ext' fun φ => ?_) le_rfl).trans ((hA x y).bind_left fun w =>
      (P.alice.explain 0 H x w.1 w.2.1).map fun r => (H, P.alice.view 0 x r w.1 H, w.2))).mono (zero_add δ).le
    simp only [Law.ex_map, Law.ex_bind, no.ex_execute]
    rw [Law.ex_comm, Law.ex_comm P.alice.tape]
    refine Law.ex_congr _ fun s => ex_redraw _ (P.result H x · y s)
      (fun w r => P.alice.Follows 0 H x r w.1 ∧ (P.alice.output x r w.1).run H = w.2.1) (fun r r' => ?_)
      fun w r => φ (H, P.alice.view 0 x r w.1 H, w.2)
    simp only [result, history_alice_eq_iff]
    grind
  · refine ((Close.of_eq (Law.ext' fun φ => ?_) le_rfl).trans ((hB x y).bind_left fun w =>
      (P.bob.explain 1 H y w.1 w.2.2).map fun s => (H, P.bob.view 1 y s w.1 H, w.2))).mono (zero_add δ).le
    simp only [Law.ex_map, Law.ex_bind, no.ex_execute]
    refine Law.ex_congr _ fun r => ex_redraw _ (P.result H x r y)
      (fun w s => P.bob.Follows 1 H y s w.1 ∧ (P.bob.output y s w.1).run H = w.2.2) (fun s s' => ?_)
      fun w s => φ (H, P.bob.view 1 y s w.1 H, w.2)
    simp only [result, history_bob_eq_iff]
    grind

include no in
/-- Given her input and the transcript, Alice's output does not depend on Bob's input. -/
theorem exists_output_rule : ∃ out : List P.Message → Law OA, ∀ y,
    (P.execute x y).map (·.outputs.1) = ((P.execute x y).map (·.transcript)).bind out := by
  let H := no.oracle
  refine ⟨fun t => (P.alice.tape.cond (P.alice.Follows 0 H x · t)).map fun r => (P.alice.output x r t).run H,
    fun y => Law.ext' fun φ => ?_⟩
  simp only [Law.ex_map, Law.ex_bind, no.ex_execute]
  rw [Law.ex_comm, Law.ex_comm P.alice.tape]
  exact Law.ex_congr _ fun s => ex_redraw _ (P.history H x · y s P.messages) (fun t r => P.alice.Follows 0 H x r t)
    (fun r r' => P.history_alice_eq_iff ..) fun t r => φ ((P.alice.output x r t).run H)

end NoOracle
end Protocol
end SemiHonest
