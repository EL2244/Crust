import NoAdvice.Method.Hybrids

/-! # Processes with many rounds

The view in the proof of path hiding is built by a recursion along the path, and the proof for circuits follows the
recursion. For algorithms we treat the recursion as a random process and change one round at a time. -/

open scoped Classical

noncomputable section
namespace NoAdvice.Rounds
open Pke Unif

section
variable {σ Ω : Type} [Finite Ω] [Nonempty Ω]

/-- Run the rounds n - 1, …, 0 from the state s, each with fresh coins. -/
def run (step : ℕ → σ → Ω → σ) : ℕ → σ → Law σ
  | 0, s => .pure s
  | n + 1, s => (unif Ω).bind fun ω => run step n (step n s ω)

/-- The same as a loop that is given all the coins. -/
def loop (step : ℕ → σ → Ω → σ) (n : ℕ) (s : σ) (ω : Fin n → Ω) : σ :=
  (List.finRange n).foldl (fun s t => step (n - (t.val + 1)) s (ω t)) s

theorem run_eq (step : ℕ → σ → Ω → σ) (n : ℕ) (s : σ) : run step n s = law (loop step n s) := by
  induction n generalizing s with
  | zero => exact (law_const s).symm
  | succ n ih =>
    rw [run, law_finCons]
    exact Law.bind_congr _ fun ω => (ih _).trans (law_congr fun _ => by simp [loop, List.finRange_succ, List.foldl_map])

theorem run_succ (step : ℕ → σ → Ω → σ) (n : ℕ) (s : σ) :
    run step (n + 1) s = (run (fun t => step (t + 1)) n s).bind fun s => law (step 0 s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact Law.bind_congr (unif Ω) fun _ => ih _
end

variable {α : Type} {e : α → Unif.Tree} {σ σ' Ω Ω' : α → Type} [∀ a, Coded (σ a)] [∀ a, Coded (σ' a)]
  [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
  [∀ a, Coded (Ω' a)] [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)] {n : α → ℕ}

/-- An algorithm can run the process. -/
structure Runs (e : α → Unif.Tree) (step : ∀ a, ℕ → σ a → Ω a → σ a) : Prop where
  states : Bounded e σ
  coins : Coins e Ω
  time : PTime (ext e fun a => ℕ × σ a × Ω a) fun p => step p.1 p.2.1 p.2.2.1 p.2.2.2

variable {step : ∀ a, ℕ → σ a → Ω a → σ a} {step' : ∀ a, ℕ → σ' a → Ω' a → σ' a}

omit [∀ a, Nonempty (Ω a)] in
theorem Runs.pull {α' : Type} {e' : α' → Unif.Tree} (h : Runs e step) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Runs e' fun a => step (φ a) :=
  ⟨h.states.pull φ hφ, h.coins.pull φ hφ, h.time.pull _ (hφ.ext_map fun a => ℕ × σ a × Ω a)⟩

variable [HasInput α]

/-- Starting states that look alike give final states that look alike. -/
theorem Runs.secure (h : Runs e step) (hn : PTime e n) {μ ν : ∀ a, Law (σ a)} (start : Secure e μ ν) :
    Secure e (fun a => (μ a).bind (run (step a) (n a))) fun a => (ν a).bind (run (step a) (n a)) := by
  obtain ⟨states, coins, time⟩ := h
  exact (start.random_map (fun a => loop (step a) (n a)) (by ptime) (by unfold loop; ptime)).congr
    (fun _ => Law.bind_congr _ (run_eq _ _)) fun _ => Law.bind_congr _ (run_eq _ _)

/-- **Simulation, round by round.** If the second process imitates each round of the first, as far as the part π of the
state is concerned, then it imitates all of them. -/
theorem Runs.simulate (h : Runs e step) (h' : Runs e step') (hn : PTime e n) (π : ∀ a, σ a → σ' a)
    (hπ : PTime (ext e σ) fun p => π p.1 p.2)
    (round : Secure (sub (ext e fun a => ℕ × σ a) fun p => p.2.1 < n p.1)
      (fun p => law fun ω => π p.1.1 (step p.1.1 p.1.2.1 p.1.2.2 ω))
      fun p => law (step' p.1.1 p.1.2.1 (π p.1.1 p.1.2.2)))
    {s : ∀ a, σ a} (hs : PTime e s) :
    Secure e (fun a => (run (step a) (n a) (s a)).map (π a)) fun a => run (step' a) (n a) (π a (s a)) := by
  obtain ⟨states, coins, time⟩ := h
  refine (Secure.chain
    (fun a m => (run (fun t => step a (t + m)) (n a - m) (s a)).bind fun s => run (step' a) m (π a s))
    hn ?_).congr (fun _ => rfl) fun a => by rw [Nat.sub_self]; rfl
  -- The rounds above m are drawn.
  let above (a) (m : ℕ) := loop (fun t => step a (t + (m + 1))) (n a - (m + 1)) (s a)
  have time : PTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1 - (p.2 + 1)) → Ω p.1) fun q =>
    above q.1.1 q.1.2 q.2 := by unfold above loop; ptime
  have here := round.pull (e' := ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1 - (p.2 + 1)) → Ω p.1)
    fun q => ⟨⟨q.1.1, q.1.2, above q.1.1 q.1.2 q.2⟩, q.1.2.2⟩
  have one := (h'.pull (e' := ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1 - (p.2 + 1)) → Ω p.1) (fun q => q.1.1)
    (ptree_ext.pull _ ptree_ext)).secure (n := fun q => q.1.2) (by ptime) here
  refine (Secure.bind (μ := fun (p : Σ a, Fin (n a)) ω =>
      (law fun ω' => π p.1 (step p.1 p.2 (above p.1 p.2 ω) ω')).bind (run (step' p.1) p.2))
    (ν := fun p ω => run (step' p.1) (p.2 + 1) (π p.1 (above p.1 p.2 ω))) one).congr (fun ⟨a, m⟩ => ?_)
    fun _ => by rw [run_eq]; rfl
  dsimp only
  rw [show n a - m = n a - (m + 1) + 1 by have := m.2; omega, run_succ, run_eq]
  simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1]
  rfl

end NoAdvice.Rounds
