import RamLinearTime.Programming.Automaton

/-!
# Building a program stage by stage

We write a program of the shared structured language from the top down. After each part of it something is known about the variables
and arrays that have been used so far, and this puts certain numbers at hand. The next part takes new names, so nothing is ever lost.
The only kind of part that we need is a loop that runs an automaton.
-/

namespace RamLinearTime

open Complexity.WordRAM

/-- What is known, in the situation `a`, about the input and about the variables and arrays whose names are less than `names`. -/
structure Stage (α : Type) where
  names : ℕ
  Holds : α → State ℕ → Prop
  stable : ∀ {a s s'}, Holds a s → s'.input = s.input → (∀ v < names, s'.var v = s.var v ∧ s'.arr v = s.arr v) → Holds a s'

/-- The automaton does not look at the number of the step. -/
def Automaton.Steady (A : Automaton) : Prop := ∀ i, A.address i = A.address 0 ∧ A.store i = A.store 0 ∧ A.next i = A.next 0

namespace Stage

variable {α : Type}

/-- The program has reached the stage `S`, has printed nothing, and has not touched the other arrays. -/
structure Ready (S : Stage α) (a : α) (s : State ℕ) : Prop where
  holds : S.Holds a s
  silent : s.output = []
  blank : ∀ v, S.names ≤ v → s.arr v = fun _ => 0

/-- At hand are the values of expressions with a hole. The second component of the situation is the number in the hole. -/
def atHand (S : Stage α) : ConstTime (α × ℕ) where
  Num f := ∀ hole : Expr ℕ, ∃ e : Expr ℕ, ∀ {a s}, S.Holds a s → e.eval s = f (a, hole.eval s)
  const c _ := ⟨.const c, fun _ => rfl⟩
  op o _ _ hf hg hole :=
    let ⟨e, he⟩ := hf hole
    let ⟨e', he'⟩ := hg hole
    ⟨.op o e e', fun h => by rw [Expr.eval, he h, he' h]⟩

variable {S S' S'' : Stage α} {size time : α → ℕ} {f g : α × ℕ → ℕ}

/-- One expression fills the hole of another. -/
theorem num_comp (hf : S.atHand.Num f) (hg : S.atHand.Num g) : S.atHand.Num fun q => f (q.1, g q) := fun hole =>
  let ⟨inner, hinner⟩ := hg hole
  let ⟨e, he⟩ := hf inner
  ⟨e, fun h => by rw [he h, hinner h]⟩

theorem list_input {x : α → List ℕ} (input : ∀ {a s}, S.Holds a s → s.input = x a) : S.atHand.List fun q => x q.1 :=
  ⟨fun _ => ⟨.length, fun h => by rw [Expr.eval, input h]⟩,
    fun _ => num_comp (f := fun q => (x q.1).getD q.2 0) fun hole => ⟨.input hole, fun h => by rw [Expr.eval, input h]⟩⟩

/-- A command leads from `S` to the stronger stage `S'` in `O(time)` steps, and stores only numbers that are polynomial in `size`. -/
structure Leads (size time : α → ℕ) (S S' : Stage α) : Prop where
  holds : ∀ {a s}, S'.Holds a s → S.Holds a s
  command : ∃ (c : Cmd ℕ) (K : ℕ), ∀ {a s}, S.Ready a s →
    c.Ends ((size a + 2) ^ K) s fun s' => S'.Ready a s' ∧ s'.time ≤ s.time + K * (time a + 1)

theorem Leads.refl : Leads size time S S := ⟨id, .skip, 0, fun ready => Cmd.ends_skip.2 ⟨ready, Nat.le_add_right ..⟩⟩

theorem Leads.trans (h : Leads size time S S') (h' : Leads size time S' S'') : Leads size time S S'' := by
  obtain ⟨c, K, first⟩ := h.command
  obtain ⟨c', K', second⟩ := h'.command
  refine ⟨fun holds => h.holds (h'.holds holds), c ;; c', K + K', fun ready => Cmd.ends_seq.2 ?_⟩
  refine ((first ready).of_le (Nat.pow_le_pow_right (by omega) (by omega))).mono fun s' ⟨ready', spent⟩ => ?_
  refine ((second ready').of_le (Nat.pow_le_pow_right (by omega) (by omega))).mono fun s'' ⟨ready'', spent'⟩ => ⟨ready'', ?_⟩
  rw [Nat.add_mul]
  omega

theorem Leads.mono {time' : α → ℕ} {C : ℕ} (h : Leads size time S S') (le : ∀ a, time a + 1 ≤ C * (time' a + 1)) :
    Leads size time' S S' := by
  obtain ⟨c, K, ends⟩ := h.command
  refine ⟨h.holds, c, K * C + K, fun {a _} ready => ?_⟩
  refine ((ends ready).of_le (Nat.pow_le_pow_right (by omega) (by omega))).mono fun s' ⟨ready', spent⟩ => ⟨ready', ?_⟩
  have := Nat.mul_le_mul_left K (le a)
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- What is at hand stays at hand. -/
theorem Leads.num (h : Leads size time S S') (hf : S.atHand.Num f) : S'.atHand.Num f := fun hole =>
  (hf hole).imp fun _ he _ _ holds => he (h.holds holds)

theorem Leads.list {x : α → List ℕ} (h : Leads size time S S') (hx : S.atHand.List fun q => x q.1) : S'.atHand.List fun q => x q.1 :=
  ⟨h.num hx.length, fun _ => num_comp (h.num (hx.getD (i := Prod.snd) fun hole => ⟨hole, fun _ => rfl⟩))⟩

/-! ## Running an automaton -/

/-- Besides what `S` says, the next variable and the next array hold the state and the memory of `A a` after `τ a` steps. The variable
after that is for the value that a step finds. -/
def after (S : Stage α) (A : α → Automaton) (τ : α → ℕ) : Stage α where
  names := S.names + 2
  Holds a s := S.Holds a s ∧ s.var S.names = (A a).state (τ a) ∧ s.arr S.names = (A a).memory (τ a)
  stable := fun ⟨holds, state, memory⟩ input same =>
    ⟨S.stable holds input fun v _ => same v (by omega), (same _ (by omega)).1.trans state, (same _ (by omega)).2.trans memory⟩

variable {A : α → Automaton} {N τ : α → ℕ} (steady : ∀ a, (A a).Steady) (below : ∀ a, (A a).Below (N a))
  (hN : S.atHand.Num fun q => N q.1) (address : S.atHand.Num fun q => (A q.1).address 0 q.2)
  (store : S.atHand.Num fun q => (A q.1).store 0 (q.2 % N q.1) (q.2 / N q.1))
  (next : S.atHand.Num fun q => (A q.1).next 0 (q.2 % N q.1) (q.2 / N q.1))
include steady below hN address store next

/-- One step of an automaton whose three functions are at hand. The state `s` and the value `v` share a hole, as `s + N v`. -/
theorem exists_step : ∃ body : Cmd ℕ, ∀ {a s i}, (S.after A fun _ => i).Ready a s →
    body.Ends (N a) s fun s' => (S.after A fun _ => i + 1).Ready a s' ∧ s'.time = s.time := by
  obtain ⟨bound, hN⟩ := hN (.const 0)
  obtain ⟨cell, address⟩ := address (.var S.names)
  obtain ⟨left, store⟩ := store (.var S.names + bound * .var (S.names + 1))
  obtain ⟨state, next⟩ := next (.var S.names + bound * .var (S.names + 1))
  refine ⟨.set (S.names + 1) (.get S.names cell) ;; .put S.names cell left ;; .set S.names state, ?_⟩
  rintro a s i ⟨⟨holds, current, memory⟩, silent, blank⟩
  have values {s : State ℕ} (holds : S.Holds a s) (current : s.var S.names = (A a).state i)
      (found : s.var (S.names + 1) = (A a).found i) :
      cell.eval s = (A a).cell i ∧ left.eval s = (A a).left i ∧ state.eval s = (A a).state (i + 1) := by
    have lt := (below a).state i
    simp [address holds, store holds, next holds, hN holds, current, found, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt,
      Nat.add_mul_div_left _ _ (below a).pos, Automaton.cell, Automaton.left, Automaton.state_succ, steady a i]
  have found : (Expr.get S.names cell).eval s = (A a).found i := by
    simp only [Expr.eval, address holds, memory, current, Automaton.found, Automaton.cell, (steady a i).1]
  rw [Cmd.ends_seq, Cmd.ends_set, found, Cmd.ends_seq, Cmd.ends_put]
  have holds₁ : S.Holds a (s.set (S.names + 1) ((A a).found i)) := S.stable holds rfl fun v lt => by simp; omega
  obtain ⟨eq, eq', -⟩ := values holds₁ (by simpa using current) (by simp)
  rw [eq, eq', Cmd.ends_set]
  have holds₂ : S.Holds a ((s.set (S.names + 1) ((A a).found i)).put S.names ((A a).cell i) ((A a).left i)) :=
    S.stable holds₁ rfl fun v lt => by simp [lt.ne]
  rw [(values holds₂ (by simpa using current) (by simp)).2.2]
  refine ⟨((below a).memory ..).le, ((below a).store ..).le, ((below a).state _).le,
    ⟨⟨S.stable holds₂ rfl fun v lt => by simp [lt.ne], by simp, ?_⟩, silent, fun v (le : _ + 2 ≤ v) => ?_⟩, rfl⟩
  · funext j
    simp [memory, Automaton.memory_succ, Function.update_apply]
  · simp [show v ≠ S.names by omega, blank v le]

/-- The automaton is run as long as its state is `live`. -/
theorem leads_after {live : α → ℕ → ℕ} {K : ℕ} (test : S.atHand.Num fun q => live q.1 q.2)
    (first : ∀ a, ∀ i ≤ τ a, live a ((A a).state i) = 0 ↔ i = τ a) (small : ∀ a, N a ≤ (size a + 2) ^ K)
    (fast : ∀ a, τ a ≤ K * (time a + 1)) : Leads size time S (S.after A τ) := by
  obtain ⟨body, step⟩ := exists_step steady below hN address store next
  obtain ⟨condition, test⟩ := test (.var S.names)
  refine ⟨And.left, .set S.names (.const 0) ;; .while condition body, K, fun {a s} ready => ?_⟩
  have stops {s i} (le : i ≤ τ a) (ready : (S.after A fun _ => i).Ready a s) : condition.eval s = 0 ↔ i = τ a := by
    rw [test ready.holds.1, Expr.eval, ready.holds.2.1, first a i le]
  rw [Cmd.ends_seq, Cmd.ends_set]
  refine ⟨Nat.zero_le _, .count (fun i s' => (S.after A fun _ => i).Ready a s' ∧ s'.time = s.time + i) (τ a) ?_ ?_ ?_⟩
  · exact ⟨⟨⟨S.stable ready.holds rfl fun v lt => by simp [lt.ne], by simp, ready.blank _ le_rfl⟩, ready.silent,
      fun v le => ready.blank v (Nat.le_of_add_right_le le)⟩, rfl⟩
  · rintro i lt s' ⟨ready', spent⟩
    refine ⟨(stops lt.le ready').not.2 lt.ne, ((step (s := s'.tick) ?_).of_le (small a)).mono fun _ h =>
      ⟨h.1, h.2.trans (congrArg (· + 1) spent)⟩⟩
    exact ⟨Stage.stable _ ready'.holds rfl fun _ _ => ⟨rfl, rfl⟩, ready'.silent, ready'.blank⟩
  · rintro s' ⟨ready', spent⟩
    exact ⟨(stops le_rfl ready').2 rfl, ⟨ready'.holds, ready'.silent, ready'.blank⟩, spent ▸ Nat.add_le_add_left (fast a) _⟩

end Stage

end RamLinearTime
