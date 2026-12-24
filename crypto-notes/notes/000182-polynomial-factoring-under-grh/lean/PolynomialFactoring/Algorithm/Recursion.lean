import Shared.Complexity.PolyTime.Tactic
import Shared.Complexity.PolyTime.Calculus.MoreLists

/-!
# Searches, loops and recursive procedures

Three general rules for polynomial time. In `PTime e f` the machine is given `e a` and computes `f a`. The parameter `a`
can hold more than the machine is given, such as the roots of a polynomial.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity

variable {α : Type} {e : α → Tree} {β σ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (σ a)] {n : α → ℕ}

/-- A search through the numbers below `n` finds one that passes a test, if there is one. -/
theorem exists_ptime_search {P : α → ℕ → Prop} (hn : PTime e n) (hP : PDec (ext e fun _ => ℕ) fun p => P p.1 p.2) :
    ∃ i : α → ℕ, PTime e i ∧ ∀ a, ∀ j < n a, P a j → P a (i a) := by
  classical
  refine ⟨fun a => ((List.range (n a)).find? fun j => decide (P a j)).getD 0, by ptime, fun a j hj h => ?_⟩
  cases found : (List.range (n a)).find? fun j => decide (P a j) with
  | none => exact absurd h (by simpa using List.find?_eq_none.1 found j (List.mem_range.2 hj))
  | some i => simpa only [found, Option.getD_some, decide_eq_true_eq] using List.find?_some found

/-- A loop through a sequence of short values, each of which can be computed by whoever knows the one before. -/
theorem ptime_induction {P : ∀ a, β a → Prop} (x : ∀ a, ℕ → β a) (hn : PTime e n) (small : SmallIf e P)
    (inv : ∀ a i, P a (x a i)) (start : PTime e fun a => x a 0)
    (step : ∀ {α' : Type} {e' : α' → Tree} (ψ : α' → α) (i : α' → ℕ), (PTree e' fun a => e (ψ a)) → PTime e' i →
      (PTime e' fun a => x (ψ a) (i a)) → PTime e' fun a => x (ψ a) (i a + 1)) :
    PTime e fun a => x a (n a) :=
  let ⟨_, hb, le⟩ := small
  PTime.trajectory (σ := x) hn start hb (fun a i _ => le a _ (inv a i))
    (step (α' := Σ a, Fin (n a)) Sigma.fst (fun p => p.2) PTree.self.fst.fst PTree.self.fst.snd PTree.self.snd)

/-- A recursive procedure with states `S` and answers `R`:
```
solve s = if done s then answer s
          else if calls s then solve (resume s (solve (next s)))
          else solve (next s)
``` -/
structure Procedure (S R : Type) where
  done : S → Prop
  answer : S → R
  calls : S → Prop
  next : S → S
  resume : S → R → S

namespace Procedure

variable {S R : Type} (P : Procedure S R) {Solves : S → R → Prop} {cost : S → ℕ}

/-- The procedure is correct, and `cost s` bounds the number of its steps from `s`, those of recursive calls
included. -/
structure Correct (Solves : S → R → Prop) (cost : S → ℕ) : Prop where
  of_done : ∀ s, P.done s → Solves s (P.answer s)
  of_next : ∀ s, ¬P.done s → ¬P.calls s → cost (P.next s) < cost s ∧ ∀ r, Solves (P.next s) r → Solves s r
  of_calls : ∀ s, ¬P.done s → P.calls s → cost (P.next s) < cost s ∧ ∀ r, Solves (P.next s) r →
    cost (P.next s) + cost (P.resume s r) < cost s ∧ ∀ r', Solves (P.resume s r) r' → Solves s r'

open Classical in
/-- One step, on the current state and the stack of the states that wait for an answer. -/
def step (c : S × List S) : S × List S :=
  if P.done c.1 then c.2.head?.elim c fun caller => (P.resume caller (P.answer c.1), c.2.tail)
  else (P.next c.1, if P.calls c.1 then c.1 :: c.2 else c.2)

variable {P}

/-- From any state the stack machine reaches an answer for it, with the stack as it was. -/
theorem Correct.returns (h : P.Correct Solves cost) (s : S) (stack : List S) :
    ∃ t ≤ 2 * cost s, ∃ s', P.step^[t] (s, stack) = (s', stack) ∧ P.done s' ∧ Solves s (P.answer s') := by
  induction hc : cost s using Nat.strong_induction_on generalizing s stack with | _ c ih
  subst hc
  by_cases done : P.done s
  · exact ⟨0, Nat.zero_le _, s, rfl, done, h.of_done s done⟩
  by_cases calls : P.calls s
  · obtain ⟨lt, after⟩ := h.of_calls s done calls
    obtain ⟨t₁, le₁, s₁, run₁, done₁, solves₁⟩ := ih _ lt (P.next s) (s :: stack) rfl
    obtain ⟨lt', back⟩ := after _ solves₁
    obtain ⟨t₂, le₂, s₂, run₂, done₂, solves₂⟩ := ih _ (by omega) (P.resume s (P.answer s₁)) stack rfl
    have push : P.step (s, stack) = (P.next s, s :: stack) := by simp [step, done, calls]
    have pop : P.step (s₁, s :: stack) = (P.resume s (P.answer s₁), stack) := by simp [step, done₁]
    refine ⟨(t₂ + 1) + (t₁ + 1), by omega, s₂, ?_, done₂, back _ solves₂⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply _ t₁, push, run₁,
      Function.iterate_succ_apply, pop, run₂]
  · obtain ⟨lt, back⟩ := h.of_next s done calls
    obtain ⟨t, le, s', run, done', solves⟩ := ih _ lt (P.next s) stack rfl
    exact ⟨t + 1, by omega, s', by simpa [Function.iterate_succ_apply, step, done, calls] using run,
      done', back _ solves⟩

/-- The stack grows by at most one state in each step. -/
theorem length_stack_le (s : S) (t : ℕ) : (P.step^[t] (s, [])).2.length ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize P.step^[t] (s, []) = c at ih
    obtain ⟨s, _ | _⟩ := c <;> unfold step <;> split_ifs <;> simp at ih ⊢ <;> omega

/-- A recursive procedure with short states, quick steps and polynomial cost takes polynomial time. -/
theorem exists_ptime (P : ∀ a, Procedure (σ a) (β a)) {Solves : ∀ a, σ a → β a → Prop} {cost : ∀ a, σ a → ℕ}
    {s : ∀ a, σ a} (correct : ∀ a, (P a).Correct (Solves a) (cost a)) (short : Bounded e σ)
    (done : PDec (ext e σ) fun p => (P p.1).done p.2) (answer : PTime (ext e σ) fun p => (P p.1).answer p.2)
    (calls : PDec (ext e σ) fun p => (P p.1).calls p.2) (next : PTime (ext e σ) fun p => (P p.1).next p.2)
    (resume : PTime (ext (ext e σ) fun p => β p.1) fun p => (P p.1.1).resume p.1.2 p.2)
    (hs : PTime e s) (bound : PBound e fun a => cost a (s a)) :
    ∃ r : ∀ a, β a, PTime e r ∧ ∀ a, Solves a (s a) (r a) := by
  obtain ⟨T, hT, le⟩ := ((PBound.const 2).mul bound).exists_ptime
  have run : PTime e fun a => (P a).step^[T a] (s a, []) :=
    .iterate_of_invariant (P := fun a c => True ∧ c.2.length ≤ T a)
      ((SmallIf.of_bounded (P := fun _ _ => True) short).prod (.length_le hT.pbound short))
      (fun a i hi => ⟨trivial, (length_stack_le _ i).trans hi⟩) (by unfold step; ptime) hT (by ptime)
  refine ⟨_, PTime.subst (f := fun a => (P a).answer) answer run.fst, fun a => ?_⟩
  obtain ⟨t, ht, s', reach, stop, solves⟩ := (correct a).returns (s a) []
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (ht.trans (le a))
  rwa [hk, Function.iterate_add_apply, reach, Function.iterate_fixed (by simp [step, stop])]

end Procedure

end PolynomialFactoring
