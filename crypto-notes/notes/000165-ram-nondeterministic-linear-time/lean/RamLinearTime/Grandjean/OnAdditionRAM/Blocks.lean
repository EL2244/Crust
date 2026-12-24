import RamLinearTime.Grandjean.Halting

/-! # Structured programs for the addition RAM

Sequences, conditionals and loops, with rules that keep track of the exact number of steps and of a bound on all numbers. -/

namespace RamLinearTime.OnAdditionRAM

open AdditionRAM

inductive Block
  | instr (i : Instr)
  | seq (b c : Block)
  /-- Compare the registers `r` and `r'`. -/
  | ifEq (r r' : ℕ) (yes no : Block)
  /-- Repeat the body until the registers `r` and `r'` are equal. -/
  | untilEq (r r' : ℕ) (body : Block)

scoped infixr:30 " ;; " => Block.seq

@[simp] def Block.size : Block → ℕ
  | instr _ => 1
  | seq b c => b.size + c.size
  | ifEq _ _ yes no => no.size + yes.size + 3
  | untilEq _ _ body => body.size + 2

/-- The instructions of a block that is placed at the position `pos`. -/
def Block.code (pos : ℕ) : Block → List Instr
  | instr i => [i]
  | seq b c => b.code pos ++ c.code (pos + b.size)
  | ifEq r r' yes no =>
    let leave := Instr.branch 0 0 (pos + (no.size + yes.size + 3))
    .branch r r' (pos + 1 + no.size + 1) :: (no.code (pos + 1) ++ leave :: (yes.code (pos + 1 + no.size + 1) ++ [leave]))
  | untilEq r r' body => .branch r r' (pos + (body.size + 2)) :: (body.code (pos + 1) ++ [.branch 0 0 pos])

theorem Block.length_code (b : Block) (pos : ℕ) : (b.code pos).length = b.size := by
  induction b generalizing pos <;> simp +arith [code, *]

/-- The instructions `l` stand in the program `p` from the position `pos` on. -/
def Placed (p : Program) : ℕ → List Instr → Prop
  | _, [] => True
  | pos, i :: l => p.getD pos .reject = i ∧ Placed p (pos + 1) l

theorem placed_append {p : Program} {pos : ℕ} {l l' : List Instr} :
    Placed p pos (l ++ l') ↔ Placed p pos l ∧ Placed p (pos + l.length) l' := by
  induction l generalizing pos with
  | nil => simp [Placed]
  | cons i l ih => simp [Placed, ih, and_assoc, Nat.add_assoc, Nat.add_comm 1]

theorem placed_suffix (l l' : List Instr) : Placed (l ++ l') l.length l' := by
  induction l' generalizing l with
  | nil => trivial
  | cons i l' ih => exact ⟨by simp, by simpa using ih (l ++ [i])⟩

structure Moment where
  time : ℕ
  (reg mem : ℕ → ℕ)

/-- The computation reaches the position `pos` at the moment `s`, and has had no number above `B`. -/
structure Reaches (p : Program) (x : Input) (guesses : ℕ → ℕ) (B pos : ℕ) (s : Moment) : Prop where
  run : p.run x guesses s.time = ⟨pos, s.reg, s.mem⟩
  small : ∀ t ≤ s.time, ∀ i, (p.run x guesses t).reg i ≤ B ∧ (p.run x guesses t).mem i ≤ B

variable {p : Program} {x : Input} {guesses reg mem : ℕ → ℕ} {B pos t d r r' : ℕ}

theorem Reaches.step {i : Instr} {pos' : ℕ} {reg' mem' : ℕ → ℕ} (h : Reaches p x guesses B pos ⟨t, reg, mem⟩)
    (here : p.getD pos .reject = i) (exec : i.exec (guesses t) ⟨pos, reg, mem⟩ = ⟨pos', reg', mem'⟩)
    (small : (∀ j, reg j ≤ B ∧ mem j ≤ B) → ∀ j, reg' j ≤ B ∧ mem' j ≤ B) : Reaches p x guesses B pos' ⟨t + 1, reg', mem'⟩ := by
  have now : p.run x guesses t = ⟨pos, reg, mem⟩ := h.run
  have next : p.run x guesses (t + 1) = ⟨pos', reg', mem'⟩ := by rw [Program.run, now, Program.fetch, here, exec]
  refine ⟨next, fun t' le => (Nat.le_succ_iff.1 le).elim (h.small t') ?_⟩
  rintro rfl
  rw [next]
  exact small (by simpa only [now] using h.small t le_rfl)

theorem Reaches.branch {target : ℕ} (h : Reaches p x guesses B pos ⟨t, reg, mem⟩) (here : p.getD pos .reject = .branch r r' target) :
    (reg r = reg r' → Reaches p x guesses B target ⟨t + 1, reg, mem⟩) ∧
    (reg r ≠ reg r' → Reaches p x guesses B (pos + 1) ⟨t + 1, reg, mem⟩) := by
  constructor <;> exact fun test => h.step here (by simp [Instr.exec, test]) id

/-- Wherever the block stands in a program, it leads from the moment `s` to one with the property `Q`, with no number above `B`. -/
def Block.Ends (b : Block) (guesses : ℕ → ℕ) (B : ℕ) (s : Moment) (Q : Moment → Prop) : Prop :=
  ∀ ⦃p x pos⦄, Placed p pos (b.code pos) → Reaches p x guesses B pos s → ∃ s', Reaches p x guesses B (pos + b.size) s' ∧ Q s'

namespace Block.Ends

open Function (update)

variable {b c : Block} {s : Moment} {Q Q' : Moment → Prop} {v : ℕ}

theorem mono (h : b.Ends guesses B s Q) (imp : ∀ s', Q s' → Q' s') : b.Ends guesses B s Q' :=
  fun _ _ _ placed start => (h placed start).imp fun s' => .imp_right (imp s')

theorem assign {i : Instr} (exec : ∀ pos, i.exec (guesses t) ⟨pos, reg, mem⟩ = ⟨pos + 1, update reg d v, mem⟩) (le : v ≤ B)
    (post : Q ⟨t + 1, update reg d v, mem⟩) : (instr i).Ends guesses B ⟨t, reg, mem⟩ Q :=
  fun _ _ _ placed start => ⟨_, start.step placed.1 (exec _) (by grind [Function.update_apply]), post⟩

theorem const : v ≤ B → Q ⟨t + 1, update reg d v, mem⟩ → (instr (.const d v)).Ends guesses B ⟨t, reg, mem⟩ Q :=
  assign fun _ => rfl

theorem add : reg r + reg r' ≤ B → Q ⟨t + 1, update reg d (reg r + reg r'), mem⟩ →
    (instr (.add d r r')).Ends guesses B ⟨t, reg, mem⟩ Q :=
  assign fun _ => rfl

theorem load : mem (reg r) ≤ B → Q ⟨t + 1, update reg d (mem (reg r)), mem⟩ → (instr (.load d r)).Ends guesses B ⟨t, reg, mem⟩ Q :=
  assign fun _ => rfl

theorem guess : guesses t ≤ B → Q ⟨t + 1, update reg d (guesses t), mem⟩ → (instr (.guess d)).Ends guesses B ⟨t, reg, mem⟩ Q :=
  assign fun _ => rfl

theorem store (post : Q ⟨t + 1, reg, update mem (reg r) (reg r')⟩) : (instr (.store r r')).Ends guesses B ⟨t, reg, mem⟩ Q :=
  fun _ _ _ placed start => ⟨_, start.step placed.1 rfl (by grind [Function.update_apply]), post⟩

theorem seq (h : b.Ends guesses B s fun s' => c.Ends guesses B s' Q) : (b ;; c).Ends guesses B s Q := by
  intro p x pos placed start
  rw [code, placed_append, length_code] at placed
  obtain ⟨s', middle, rest⟩ := h placed.1 start
  simpa only [size, Nat.add_assoc] using rest placed.2 middle

theorem ifEq (yes : reg r = reg r' → b.Ends guesses B ⟨t + 1, reg, mem⟩ fun s => Q { s with time := s.time + 1 })
    (no : reg r ≠ reg r' → c.Ends guesses B ⟨t + 1, reg, mem⟩ fun s => Q { s with time := s.time + 1 }) :
    (Block.ifEq r r' b c).Ends guesses B ⟨t, reg, mem⟩ Q := by
  intro p x pos placed start
  simp only [code, Placed, placed_append, length_code] at placed
  obtain ⟨test, placedNo, leaveNo, placedYes, leaveYes, -⟩ := placed
  by_cases eq : reg r = reg r'
  · obtain ⟨s', done, post⟩ := yes eq placedYes ((start.branch test).1 eq)
    exact ⟨_, (done.branch leaveYes).1 rfl, post⟩
  · obtain ⟨s', done, post⟩ := no eq placedNo ((start.branch test).2 eq)
    exact ⟨_, (done.branch leaveNo).1 rfl, post⟩

/-- The rule for a loop with exactly `n` iterations, where `I k` holds after `k` of them. -/
theorem untilEq (I : ℕ → Moment → Prop) (n : ℕ) (first : I 0 s)
    (step : ∀ k < n, ∀ s, I k s → s.reg r ≠ s.reg r' ∧
      b.Ends guesses B { s with time := s.time + 1 } fun s => I (k + 1) { s with time := s.time + 1 })
    (last : ∀ s, I n s → s.reg r = s.reg r' ∧ Q { s with time := s.time + 1 }) : (Block.untilEq r r' b).Ends guesses B s Q := by
  intro p x pos placed start
  simp only [code, Placed, placed_append, length_code] at placed
  obtain ⟨test, body, back, -⟩ := placed
  have rounds (k : ℕ) (le : k ≤ n) : ∃ s, Reaches p x guesses B pos s ∧ I k s := by
    induction k with
    | zero => exact ⟨s, start, first⟩
    | succ k ih =>
      obtain ⟨s, head, inv⟩ := ih (by omega)
      obtain ⟨ne, ends⟩ := step k le s inv
      obtain ⟨s', done, inv'⟩ := ends body ((head.branch test).2 ne)
      exact ⟨_, (done.branch back).1 rfl, inv'⟩
  obtain ⟨s, head, inv⟩ := rounds n le_rfl
  exact ⟨_, (head.branch test).1 (last s inv).1, (last s inv).2⟩

end Block.Ends

theorem entry_le (x : Input) (i : ℕ) : x.entries.getD i 0 ≤ x.length := by
  rw [List.getD_eq_getElem?_getD]
  cases h : x.entries[i]?
  exacts [Nat.zero_le _, (x.small _ (List.mem_of_getElem? h)).le]

/-- The program that runs the block, and then accepts if the registers `r` and `r'` are equal. -/
def Block.thenAcceptIfEq (b : Block) (r r' : ℕ) : Program := b.code 0 ++ [.branch r r' (b.size + 2), .reject, .accept]

theorem Reaches.start (room : x.length ≤ B) :
    Reaches p x guesses B 0 ⟨0, fun r => if r = 0 then x.length else 0, fun i => x.entries.getD i 0⟩ := by
  refine ⟨rfl, fun t le i => ?_⟩
  obtain rfl : t = 0 := Nat.le_zero.1 le
  exact ⟨by dsimp only [Program.run]; split <;> omega, (entry_le x i).trans room⟩

/-- A computation that reaches a halting instruction in time is bounded, and that instruction gives its verdict. -/
theorem Reaches.halts {K : ℕ} {s : Moment} (h : Reaches p x guesses (K * x.length) pos s) (early : s.time ≤ K * x.length)
    (halted : p.getD pos .reject ∈ [Instr.accept, .reject]) :
    p.Bounded K x guesses ∧ (p.Accepts x guesses ↔ p.getD pos .reject = .accept) := by
  rw [show p.getD pos .reject = p.fetch (p.run x guesses s.time) by rw [h.run, Program.fetch]] at halted ⊢
  refine ⟨⟨by rwa [run_of_halted halted early], fun t => ?_⟩, fun ⟨t, accept⟩ => ?_, fun accept => ⟨_, accept⟩⟩
  · exact (le_total t s.time).elim (h.small t) fun le => run_of_halted halted le ▸ h.small _ le_rfl
  · rcases le_total t s.time with le | le
    · rwa [run_of_halted (by simp [accept]) le]
    · rwa [run_of_halted halted le] at accept

theorem Block.Ends.decides {b : Block} {K : ℕ} {yes : Prop} (pos : 0 < K)
    (h : b.Ends guesses (K * x.length) ⟨0, fun r => if r = 0 then x.length else 0, fun i => x.entries.getD i 0⟩
      fun s => s.time < K * x.length ∧ (s.reg r = s.reg r' ↔ yes)) :
    (b.thenAcceptIfEq r r').Bounded K x guesses ∧ ((b.thenAcceptIfEq r r').Accepts x guesses ↔ yes) := by
  have placed : Placed (b.thenAcceptIfEq r r') 0 (_ ++ _) := placed_suffix [] (b.thenAcceptIfEq r r')
  generalize b.thenAcceptIfEq r r' = p at placed ⊢
  simp only [placed_append, Placed, length_code, Nat.zero_add] at placed
  obtain ⟨block, test, reject, accept, -⟩ := placed
  obtain ⟨s, done, early, iff⟩ := h (x := x) block (.start (Nat.le_mul_of_pos_left _ pos))
  rw [Nat.zero_add] at done
  by_cases eq : s.reg r = s.reg r'
  · simpa only [accept, ← iff, eq] using ((done.branch test).1 eq).halts early (by rw [accept]; simp)
  · simpa only [reject, ← iff, eq, reduceCtorEq] using ((done.branch test).2 eq).halts early (by rw [reject]; simp)

end RamLinearTime.OnAdditionRAM
