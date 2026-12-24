import RamLinearTime.Definitions

/-! # Reducing an automaton is merging its states

An automaton is equivalent to one with `k` states if and only if its reachable states fall into `k` classes that respect acceptance and
the transitions. This is the theorem of Myhill and Nerode, in the form that the reduction needs. -/

namespace RamLinearTime.IncompleteDFA

/-- Two automata are equivalent if they stay in related states, which agree on whether to accept. -/
theorem accepts_eq_of_related {α σ τ : Type} {A : DFA α σ} {B : DFA α τ} (R : σ → τ → Prop) (start : R A.start B.start)
    (step : ∀ q c a, R q c → R (A.step q a) (B.step c a)) (accept : ∀ q c, R q c → (q ∈ A.accept ↔ c ∈ B.accept)) :
    A.accepts = B.accepts :=
  Language.ext fun _ => accept _ _ (List.foldl_rel (r := R) start fun a _ q c => step q c a)

variable {I : IncompleteDFA} {k : ℕ}

theorem code_injective : Function.Injective code := by
  rintro ⟨_, _, _, accepting, l⟩ ⟨_, _, _, accepting', l'⟩ eq
  simp only [code, List.cons_append, List.nil_append, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, length, eq⟩ := eq
  obtain ⟨rfl, same⟩ := List.append_inj eq length
  congr
  clear eq
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons e l ih =>
    rcases l' with _ | ⟨e', l'⟩
    · simp at same
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at same
    rw [ih l' same.2.2.2, Prod.ext same.1 (Prod.ext same.2.1 same.2.2.1)]

/-- A completion `step` of the automaton is mapped by `merge` onto an automaton `small` with `k` states. -/
theorem reducesTo_of_merge (step small : ℕ → ℕ → ℕ) (merge : ℕ → ℕ) (start : I.start < I.states)
    (step_lt : ∀ q, ∀ a < I.letters, step q a < I.states) (merge_lt : ∀ q, merge q < k) (small_lt : ∀ c < k, ∀ a, small c a < k)
    (completes : ∀ e ∈ I.transitions, e.1 < I.states ∧ e.2.1 < I.letters ∧ step e.1 e.2.1 = e.2.2)
    (accepting : ∀ q, q ∈ I.accepting ↔ merge q ∈ I.accepting) (commutes : ∀ q a, merge (step q a) = small (merge q) a) :
    I.ReducesTo k := by
  let A : DFA (Fin I.letters) (Fin I.states) := ⟨fun q a => ⟨_, step_lt q a a.2⟩, ⟨_, start⟩, {q | q.val ∈ I.accepting}⟩
  let B : DFA (Fin I.letters) (Fin k) := ⟨fun c a => ⟨_, small_lt c c.2 a⟩, ⟨_, merge_lt I.start⟩, {c | c.val ∈ I.accepting}⟩
  refine ⟨A, B, accepts_eq_of_related (fun q c => merge q = c) rfl (fun q c a eq => (commutes q a).trans (congrArg (small · a) eq))
    fun q c eq => (accepting q).trans (by rw [eq]; rfl), rfl, fun _ => .rfl, fun e mem => ?_⟩
  obtain ⟨state, letter, eq⟩ := completes e mem
  exact ⟨⟨_, state⟩, ⟨_, letter⟩, Prod.ext rfl (Prod.ext rfl eq.symm)⟩

/-- A completion of the automaton, with a partition of its reachable states into `k` classes. -/
structure Merging (I : IncompleteDFA) (k : ℕ) where
  step : ℕ → ℕ → ℕ
  merge : ℕ → Fin k
  Reachable : ℕ → Prop
  completes : ∀ e ∈ I.transitions, step e.1 e.2.1 = e.2.2
  start : Reachable I.start
  reachable : ∀ {q a}, Reachable q → a < I.letters → Reachable (step q a)
  accepting : ∀ {q q'}, Reachable q → Reachable q' → merge q = merge q' → (q ∈ I.accepting ↔ q' ∈ I.accepting)
  commutes : ∀ {q q' a}, Reachable q → Reachable q' → merge q = merge q' → a < I.letters → merge (step q a) = merge (step q' a)

/-- Two states are merged if they accept the same words. -/
theorem ReducesTo.nonempty_merging (h : I.ReducesTo k) : Nonempty (Merging I k) := by
  obtain ⟨A, B, same, start, accepting, completes⟩ := h
  have : Nonempty (Fin k) := ⟨B.start⟩
  obtain ⟨step, agrees⟩ : ∃ step : ℕ → ℕ → ℕ, ∀ (q : Fin _) (a : Fin _), step q a = A.step q a :=
    ⟨fun q a => if h : q < I.states ∧ a < I.letters then A.step ⟨q, h.1⟩ ⟨a, h.2⟩ else 0, fun q a => dite_eq_left ⟨q.2, a.2⟩⟩
  obtain ⟨merge, merge_eq⟩ : ∃ merge : ℕ → Fin k, ∀ q : Fin I.states, merge q = Function.invFun B.acceptsFrom (A.acceptsFrom q) :=
    ⟨_, Fin.val_injective.extend_apply _ fun _ => B.start⟩
  have faithful (w) : B.acceptsFrom (merge (A.eval w)) = A.acceptsFrom (A.eval w) :=
    merge_eq _ ▸ Function.invFun_eq ⟨B.eval w, by simp only [← Language.leftQuotient_accepts_apply, same]⟩
  have alike {w w'} (eq : merge (A.eval w) = merge (A.eval w')) (v) : v ∈ A.acceptsFrom (A.eval w) ↔ v ∈ A.acceptsFrom (A.eval w') := by
    rw [← faithful, eq, faithful]
  refine ⟨step, merge, fun q => ∃ w, (A.eval w).val = q, fun e mem => ?_, ⟨[], start⟩, ?_, ?_, ?_⟩
  · obtain ⟨q, a, rfl⟩ := completes e mem
    exact agrees q a
  · rintro _ a ⟨w, rfl⟩ lt
    exact ⟨w ++ [⟨a, lt⟩], by simpa using (agrees _ ⟨a, lt⟩).symm⟩
  · rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩ eq
    rw [← accepting, ← accepting]
    exact alike eq []
  · rintro _ _ a ⟨w, rfl⟩ ⟨w', rfl⟩ eq lt
    rw [agrees _ ⟨a, lt⟩, agrees _ ⟨a, lt⟩, merge_eq, merge_eq]
    exact congrArg _ (Language.ext fun v => alike eq (⟨a, lt⟩ :: v))

end RamLinearTime.IncompleteDFA
