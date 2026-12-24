import SixRounds.Machines.Dictionaries
import SixRounds.Simulators.Cache

/-!
# From an automaton to a machine

An `Automaton` is a machine written with ordinary types and functions. We give it a cache for the cipher's answers and a limit on
its queries, neither of which costs any further steps. If its parts take constant time, the result is a `Machine`.
-/

noncomputable section
namespace SixRounds
open Cryptography Classical

/-- The parts of a `Machine`, with any type of memory. -/
structure Automaton (S Q R X Y : Type) where
  receive : S → Q → S
  answer : S → Option R
  ask : S → Option X
  step : S → Option Y → S

namespace Automaton
variable {S Q R X Y α : Type} (a : Automaton S Q R X Y) (f : X → Y)

/-- The memory after one step, when the cipher is `f`. -/
def next (s : S) : S := a.step s ((a.ask s).map f)

/-- The automaton with a cache, and a count of the queries that it may still make. -/
def cached [DecidableEq X] : Automaton (S × (Finmap fun _ : X => Y) × ℕ) Q R X Y where
  receive s z := (a.receive s.1 z, s.2)
  answer s := a.answer s.1
  ask s := match a.ask s.1 with
    | none => none
    | some x => if s.2.1.lookup x = none ∧ 0 < s.2.2 then some x else none
  step s answer := match a.ask s.1 with
    | none => (a.step s.1 none, s.2)
    | some x => match answer with
      | none => (a.step s.1 (s.2.1.lookup x), s.2)
      | some y => (a.step s.1 (some y), s.2.1.insert x y, s.2.2 - 1)

/-- The cache is correct, and the budget is enough for the queries of `U` that are missing from it. -/
def Provides [DecidableEq X] (U : Finset X) (c : (Finmap fun _ : X => Y) × ℕ) : Prop :=
  (∀ x y, c.1.lookup x = some y → f x = y) ∧ {x ∈ U | x ∉ c.1}.card ≤ c.2

variable {a f} {U : Finset X}

theorem cached_next [DecidableEq X] {s : S} {c} (h : Provides f U c) (inU : ∀ x ∈ a.ask s, x ∈ U) :
    ∃ c', Provides f U c' ∧ a.cached.next f (s, c) = (a.next f s, c') := by
  cases asks : a.ask s with
  | none => exact ⟨c, h, by simp [next, cached, asks]⟩
  | some x =>
  cases known : c.1.lookup x with
  | some y => exact ⟨c, h, by simp [next, cached, asks, known, h.1 x y known]⟩
  | none =>
    have fewer : {u ∈ U | u ∉ c.1.insert x (f x)}.card < c.2 :=
      (Finset.card_lt_card ⟨fun u => by simp +contextual,
        fun sub => by simpa using sub (Finset.mem_filter.2 ⟨inU x asks, Finmap.lookup_eq_none.1 known⟩)⟩).trans_le h.2
    refine ⟨(c.1.insert x (f x), c.2 - 1), ⟨fun u y => ?_, Nat.le_sub_one_of_lt fewer⟩,
      by simp [next, cached, asks, known, Nat.zero_lt_of_lt fewer]⟩
    by_cases e : u = x
    exacts [by subst e; simp, by simpa [e] using h.1 u y]

variable [Zero R] (a)

/-- Run the automaton until it answers, as in `Machine.work`. -/
def work : ℕ → S → QueryAlg X Y (R × ℕ × S)
  | 0, s => .ret (0, 0, s)
  | time + 1, s =>
    match a.answer s, a.ask s with
    | some w, _ => .ret (w, time, s)
    | none, none => work time (a.step s none)
    | none, some x => .ask x fun y => work time (a.step s (some y))

/-- The simulator that runs the automaton, given the law of its time and its first memory. -/
abbrev simulator (init : Law (ℕ × S)) : Simulator Q R X Y := ⟨ℕ × S, init, fun s z => a.work s.1 (a.receive s.2 z)⟩

variable {a} {s : S} {time : ℕ}

theorem work_of_answer {w : R} (h : a.answer s = some w) : a.work (time + 1) s = .ret (w, time, s) := by simp [work, h]

theorem run_work (h : a.answer s = none) : (a.work (time + 1) s).run f = (a.work time (a.next f s)).run f := by
  cases asks : a.ask s <;> simp [work, next, h, asks]

theorem asked_work (h : a.answer s = none) :
    (a.work (time + 1) s).asked f = (a.ask s).toList ++ (a.work time (a.next f s)).asked f := by
  cases asks : a.ask s <;> simp [work, next, h, asks]

/-! ## The cache and the budget -/

variable [DecidableEq X]

/-- The automaton keeps to its budget. -/
theorem cached_queries (μ) (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α) (s) : (a.cached.simulator μ).queries f D s ≤ s.2.2.2 := by
  have step (s) : (a.cached.ask s).toList.length + (a.cached.next f s).2.2 ≤ s.2.2 := by
    cases asks : a.ask s.1 <;> simp only [next, cached, asks]
    · simp
    · split_ifs <;> simp; omega
  have spent (time s) : ((a.cached.work time s).asked f).length + ((a.cached.work time s).run f).2.2.2.2 ≤ s.2.2 := by
    induction time generalizing s with
    | zero => simp [work]
    | succ time ih =>
      cases done : a.cached.answer s
      · rw [run_work done, asked_work done, List.length_append, add_assoc]
        exact (Nat.add_le_add_left (ih _) _).trans (step s)
      · simp [work_of_answer done]
  induction D generalizing s with
  | ret _ => exact Nat.zero_le _
  | ask z D ih =>
    cases z
    exacts [ih _ _, (Nat.add_le_add_left (ih _ _) _).trans (spent _ _)]

theorem cached_work {c} (h : Provides f U c) (inU : ∀ x ∈ (a.work time s).asked f, x ∈ U) : letI result := (a.work time s).run f
    ∃ c', Provides f U c' ∧ (a.cached.work time (s, c)).run f = (result.1, result.2.1, result.2.2, c') := by
  induction time generalizing s c with
  | zero => exact ⟨c, h, rfl⟩
  | succ time ih =>
    cases done : a.answer s
    · rw [asked_work done, List.forall_mem_append] at inU
      obtain ⟨c', h', e⟩ := cached_next (a := a) (s := s) h (by simpa using inU.1)
      rw [run_work done, run_work (a := a.cached) (s := (s, c)) done, e]
      exact ih h' inU.2
    · exact ⟨c, h, by rw [work_of_answer done, work_of_answer (a := a.cached) (s := (s, c)) done]; rfl⟩

/-- The cache and the budget make no difference to a run whose queries lie in `U`. -/
theorem cached_run (μ ν) (D : QueryAlg (X ⊕ Q) (Y ⊕ R) α) {c} (h : Provides f U c)
    (inU : ∀ x ∈ askedBy (a.simulator μ) f D (time, s), x ∈ U) :
    (a.cached.simulator ν).run f D (time, s, c) = (a.simulator μ).run f D (time, s) := by
  induction D generalizing time s c with
  | ret _ => rfl
  | ask z D ih =>
    obtain x | z := z
    · exact ih _ h inU
    obtain ⟨now, later⟩ := List.forall_mem_append.1 inU
    obtain ⟨c', h', e⟩ := cached_work h now
    exact (congrArg (fun p => (a.cached.simulator ν).run f (D (.inr p.1)) p.2) e).trans (ih _ h' later)

end Automaton

section
variable {Q R K X : Type} [Finite K] [Finite X] {C : (Q → R) → K × Bool × X → X} {primitive : Law (Q → R)} {q qS : ℕ} {ε : ℝ}

theorem Convinces.simulates_cached [Zero R] [DecidableEq K] [DecidableEq X] {S : Type} {a : Automaton S Q R (K × Bool × X) X}
    {μ} (h : Convinces (a.simulator μ) C primitive (idealCipher K X) q qS ε) :
    Simulates (a.cached.simulator (μ.map fun s => (s.1, s.2, ∅, qS))) C primitive q qS ε := fun D hD => by
  refine ⟨fun E _ s hs => ?_, h.advantage_le hD fun E b => ?_⟩
  · obtain ⟨s, -, rfl⟩ := Law.mem_support_map.1 hs
    exact Automaton.cached_queries ..
  · rw [Law.pr_map]
    exact μ.pr_mono fun s hs =>
      (Automaton.cached_run μ _ D ⟨by simp, (Finset.card_filter_le ..).trans hs.2⟩ fun _ h => by simpa using h).trans hs.1

/-- A simulator may store its state in another form. -/
theorem Simulates.recode {S S' : Simulator Q R (K × Bool × X) X} (h : Simulates S C primitive q qS ε) (g : S.State → S'.State)
    (init : S'.init = S.init.map g) (step : ∀ s z, S'.step (g s) z = (S.step s z).map fun p => (p.1, g p.2)) :
    Simulates S' C primitive q qS ε := fun D hD => by
  have same (E s) : S'.run E D (g s) = S.run E D s ∧ S'.queries E D (g s) = S.queries E D s := by
    clear hD
    induction D generalizing s with
    | ret _ => exact ⟨rfl, rfl⟩
    | ask z D ih => cases z <;> simp [Simulator.run, Simulator.queries, step, ih]
  refine ⟨fun E hE s hs => ?_, by simpa only [Simulator.advantage, init, Law.pr_map, same] using (h D hD).2⟩
  obtain ⟨s, mem, rfl⟩ := Law.mem_support_map.1 (init ▸ hs)
  exact (same E s).2.trans_le ((h D hD).1 E hE s mem)

end

/-! ## Machines -/

attribute [local instance] Rep.self

/-- **A family of automata whose parts take constant time gives a machine,** which makes at most `qS` queries and is as convincing
as the automata are in the same number of steps. -/
theorem Automaton.exists_machine {ι : Type 1} {A : ι → Alphabet} {tag block : Shape} {r : ℕ} {S : ι → Type} [Rep A S]
    (a : ∀ i, Automaton (S i) (Fin r × tag.Data (A i) × (A i).Word) (A i).Word
      ((A i).Key × Bool × block.Data (A i)) (block.Data (A i)))
    (coins : ℕ × ℕ) (start : ∀ i, ℕ × List (A i).Word → S i) (isRecord : block.IsRecord) (hstart : ConstTime A start)
    (receive : ConstTime A fun i (x : S i × _) => (a i).receive x.1 x.2) (answer : ConstTime A fun i => (a i).answer)
    (ask : ConstTime A fun i => (a i).ask) (step : ConstTime A fun i (x : S i × _) => (a i).step x.1 x.2) :
    ∃ M : Machine tag block, ∀ i [Finite (block.Data (A i))] {C primitive q qS time ε n}, coins.1 * q + coins.2 = n →
      Convinces ((a i).simulator (law fun ρ : Fin n → (A i).Word => (time, start i (n, List.ofFn ρ))))
        C primitive (idealCipher _ _) q qS ε → Simulates (M.simulator (A i) r q qS time) C primitive q qS ε := by
  have : Record A fun i => block.Data (A i) := ⟨isRecord, fun _ _ _ => id⟩
  have asks {α} [Rep A α] {s : ∀ i, α i → S i} (hs : ConstTime A s) : ConstTime A fun i x => (a i).ask (s i x) := ask.comp hs
  have steps {α} [Rep A α] {s : ∀ i, α i → S i} {y : ∀ i, α i → Option (block.Data (A i))} (hs : ConstTime A s)
    (hy : ConstTime A y) : ConstTime A fun i x => (a i).step (s i x) (y i x) := step.comp (hs.pair hy)
  -- The parts of the cached automaton take constant time too.
  replace hstart : ConstTime A fun i (x : ℕ × ℕ × List (A i).Word) =>
      (start i (x.1, x.2.2), (∅ : Finmap fun _ : (A i).Key × Bool × block.Data (A i) => block.Data (A i)), x.2.1) :=
    .pair (hstart.comp (by const_time)) (by const_time)
  replace receive : ConstTime A fun i (x : _ × _) => (a i).cached.receive x.1 x.2 :=
    (receive.comp (ConstTime.var.fst.fst.pair (.snd .var))).pair (.snd (.fst .var))
  replace answer : ConstTime A fun i => (a i).cached.answer := answer.comp (.fst .var)
  replace ask : ConstTime A fun i => (a i).cached.ask := by
    simp only [cached]
    const_time
    exact asks (by const_time)
  replace step : ConstTime A fun i (x : _ × _) => (a i).cached.step x.1 x.2 := by
    simp only [cached]
    const_time
    all_goals (first | apply steps | apply asks) <;> const_time
  -- The operations that compute them make up the machine, which runs the cached automaton on the codes of its states.
  obtain ⟨⟨_, op₁, hstart⟩, ⟨_, op₂, receive⟩, ⟨_, op₃, answer⟩, ⟨_, op₄, ask⟩, _, op₅, step⟩ :=
    And.intro hstart <| And.intro receive <| And.intro answer <| And.intro ask step
  let M : Machine tag block := ⟨_, coins, ⟨_, op₁⟩, ⟨_, op₂⟩, ⟨_, op₃⟩, ⟨_, op₄⟩, ⟨_, op₅⟩⟩
  refine ⟨M, ?_⟩
  rintro i _ C primitive q qS time ε _ rfl h
  refine h.simulates_cached.recode (fun s => (s.1, Rep.code (A := A) i s.2)) ?_ ?_
  · exact congrArg law (funext fun ρ => congrArg (Prod.mk time) (hstart i (coins.1 * q + coins.2, qS, List.ofFn ρ)))
  · have work (time s) : M.work (A i) time (Rep.code (A := A) i s) =
        ((a i).cached.work time s).map fun p => (p.1, p.2.1, Rep.code (A := A) i p.2.2) := by
      induction time generalizing s with
      | zero => rfl
      | succ time ih =>
        have answer : M.answer.run (A i) _ = (a i).cached.answer s := (answer i s).trans Option.map_id'
        have ask : M.ask.run (A i) _ = (a i).cached.ask s := (ask i s).trans Option.map_id'
        have step (y) : M.step.run (A i) (Rep.code (A := A) i s, y) = Rep.code (A := A) i ((a i).cached.step s y) := by
          cases y
          exacts [step i (s, none), step i (s, some _)]
        rw [Machine.work, Automaton.work, answer, ask]
        cases (a i).cached.answer s <;> cases (a i).cached.ask s <;> simp only [step, ih] <;> rfl
    exact fun s z => (congrArg (M.work (A i) s.1) (receive i (s.2, z))).trans (work ..)

end SixRounds
