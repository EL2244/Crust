import ConstantNoise.Programming.Branching
import Shared.Probability.MarkovChain

/-! # Loops

A loop needs no counter. A subroutine that runs the body `n` times calls one for `n / 2` twice. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {X : Type}

/-- Apply a random step `n` times: the Markov chain that starts at `x`. -/
def repeated (step : X → Law X) (n : ℕ) (x : X) : Law X := (Law.pure x).steps step n

theorem repeated_zero (step : X → Law X) (x : X) : repeated step 0 x = .pure x := rfl

theorem repeated_add (step : X → Law X) (a b : ℕ) (x : X) :
    repeated step (a + b) x = (repeated step a x).bind (repeated step b) :=
  (Law.steps_add _ step a b).trans (Law.steps_eq_bind _ step b)

theorem repeated_succ (step : X → Law X) (n : ℕ) (x : X) : repeated step (n + 1) x = (step x).bind (repeated step n) :=
  (Law.steps_succ' _ step n).trans (Law.steps_eq_bind _ step n)

theorem repeated_succ' (step : X → Law X) (n : ℕ) (x : X) : repeated step (n + 1) x = (repeated step n x).bind step := rfl

/-- If `g` takes the steps of one loop to those of another, then it does so for the whole loops. -/
theorem repeated_map {Y : Type} {step' : Y → Law Y} (step : X → Law X) (g : X → Y) (h : ∀ x, step' (g x) = (step x).map g)
    (n : ℕ) (x : X) : repeated step' n (g x) = (repeated step n x).map g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeated_succ', ih]; exact Law.bind_congr (repeated step n x) h

variable {src : Source} {P : Code} {W : Set Position} {room t t' line target : ℕ} {stack b : List ℕ} {m : Memory}

/-- A call of a subroutine, and what follows it. -/
theorem Leads.call {Y : Type} {μ : Law X} {post : X → Memory → Prop} {f : X → Law Y} {final : Y → Memory → Prop}
    (text : P[line]? = some (.call target)) (fits : stack.length < room)
    (body : Leads src P W room t (target :: (line + 1) :: stack) ((line + 1) :: stack) m μ post)
    (next : ∀ x ∈ μ.support, ∀ m', (∀ p ∉ W, m' p = m p) → post x m' →
      Leads src P W room t' ((line + 1) :: stack) b m' (f x) final) :
    Leads src P W room (1 + (t + t')) (line :: stack) b m (μ.bind f) final :=
  Leads.step text fits (fun _ => rfl) (fun _ _ => rfl) (body.bind next)

theorem Leads.jump {μ : Law X} {post : X → Memory → Prop} (text : P[line]? = some (.jump target))
    (fits : stack.length < room) (next : Leads src P W room t (target :: stack) b m μ post) :
    Leads src P W room (1 + t) (line :: stack) b m μ post :=
  Leads.step text fits (fun _ => rfl) (fun _ _ => rfl) next

theorem Leads.ret {post : X → Memory → Prop} {x : X} (text : P[line]? = some .ret) (fits : stack.length < room)
    (h : post x m) : Leads src P W room 1 (line :: stack) stack m (.pure x) post :=
  Leads.step (t := 0) text fits (fun _ => rfl) (fun _ _ => rfl) (.pure h)

/-- The subroutine at `line` applies `step` to the value that the memory stands for. -/
def IsSubroutine (src : Source) (P : Code) (W : Set Position) (room time line : ℕ) (standsFor : X → Memory → Prop)
    (step : X → Law X) : Prop :=
  ∀ stack x m, standsFor x m → Leads src P W (stack.length + 1 + room) time (line :: stack) stack m (step x) standsFor

theorem IsSubroutine.called {I : X → Memory → Prop} {step : X → Law X} {room' : ℕ} {x : X}
    (h : IsSubroutine src P W room t target I step) (le : room < room') (now : I x m) :
    Leads src P W (stack.length + 1 + room') t (target :: line :: stack) (line :: stack) m (step x) I :=
  (h _ x m now).mono (fun _ => id) (by rw [List.length_cons]; omega) le_rfl fun _ _ _ _ => id

def loopCode (body : ℕ) : (depth n start : ℕ) → Code
  | 0, _, _ => [.ret]
  | depth + 1, n, start =>
    .call (start + 4) :: .call (start + 4) :: (if n % 2 = 1 then .call body else .jump (start + 3)) :: .ret ::
      loopCode body depth (n / 2) (start + 4)

theorem length_loopCode (body depth n start : ℕ) : (loopCode body depth n start).length = 4 * depth + 1 := by
  induction depth generalizing n start with
  | zero => rfl
  | succ depth ih => simp only [loopCode, List.length_cons, ih]; omega

theorem IsSubroutine.loop {I : X → Memory → Prop} {step : X → Law X} {body depth n start : ℕ}
    (h : IsSubroutine src P W room t body I step) (lt : n < 2 ^ depth) (text : At P start (loopCode body depth n start)) :
    ∃ time, time + 4 ≤ n * t + 5 * 2 ^ depth ∧ IsSubroutine src P W (room + depth) time start I (repeated step n) := by
  induction depth generalizing n start with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact ⟨1, by omega, fun stack x m now => .ret text.1 (by omega) now⟩
  | succ depth ih =>
    obtain ⟨first, second, third, last, rest⟩ := text
    obtain ⟨time, le, half⟩ := ih (n := n / 2) (by omega) rest
    have split : n = n / 2 + (n / 2 + n % 2) := by omega
    refine ⟨1 + (time + (1 + (time + (1 + (n % 2 * t + 1))))), ?_, fun stack x m now => ?_⟩
    · have : n * t = n / 2 * t + (n / 2 * t + n % 2 * t) := by rw [← Nat.add_mul, ← Nat.add_mul, ← split]
      omega
    rw [congrArg (repeated step · x) split, repeated_add]
    refine .call first (by omega) (half.called (by omega) now) fun x _ m _ now => ?_
    rw [repeated_add]
    refine .call second (by omega) (half.called (by omega) now) fun x _ m _ now => ?_
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> rw [e] at third ⊢
    · rw [Nat.zero_mul]
      exact .jump third (by omega) (.ret last (by omega) now)
    · rw [Nat.one_mul]
      exact Leads.call (μ := step x) (f := Law.pure) third (by omega) (h.called (by omega) now) fun x _ m _ now =>
        .ret last (by omega) now

variable {σ α γ : Type} [Store σ] [Bits α] [Bits γ] {c : Cost}

/-- A loop of `n` rounds. The body may read the context `γ`, which is not copied, and it passes on an `α`, which is. -/
theorem Routine.loop {f : σ → γ × α → Law (σ × α)} (h : Routine f c) {n : ℕ} (lt : n < 2 ^ 256) :
    Routine (fun s (p : γ × α) => repeated (fun y => f y.1 (p.1, y.2)) n (s, p.2))
      ⟨(n + 1) * (c.time + 2 * len α + 12), c.length + 2 * len α + 1030, c.wires + 2 * len α, c.room + 257⟩ := by
  intro lay top start input two low _
  obtain ⟨depth, lt, shallow, tight⟩ : ∃ depth, n < 2 ^ depth ∧ depth ≤ 256 ∧ 2 ^ depth ≤ 2 * n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact ⟨0, by simp⟩
    · exact ⟨n.log2 + 1, Nat.lt_log2_self, (Nat.log2_lt pos.ne').2 lt, by have := Nat.log2_self_le pos.ne'; omega⟩
  let order := someOrder α
  let place : Idx α → ℕ := fun j => top + order j
  obtain ⟨head, used₀, room₀, _, sizes₀, -, ⟨_, rfl⟩, copyIn⟩ :=
    RoutineOn.pack (Routine.wiring (σ := σ) (IsProj.id.snd (α := γ × α))) order lay top start input two low trivial
  obtain ⟨body, used, room, _, sizes, -, ⟨-, rfl⟩, run⟩ := RoutineOn.pack h order lay (top + len α)
    (start + head.length + 1 + 1) (Sum.elim (fun i => input (.inl i)) place) (by omega)
    (fun | .inl i => Nat.lt_add_right _ (low _) | .inr j => Nat.add_lt_add_left (order j).2 _) trivial
  simp only [Cost.add_time, Cost.add_length, Cost.add_wires, Cost.add_room] at sizes₀ sizes
  let entry := start + head.length + 1 + 1 + body.length + 1 + 1
  have total : (n + 1) * (c.time + 2 * len α + 12) = n * (c.time + 2 * len α + 2) + 10 * n + c.time + 2 * len α + 12 := by ring
  refine ⟨head ++ .call entry :: .jump (entry + (4 * depth + 1)) :: (body ++ copyWires (len α) top (top + len α) :: .ret ::
      loopCode (start + head.length + 1 + 1) depth n entry), len α + used, room + depth + 1, place,
    by simp only [List.length_append, List.length_cons, length_loopCode]; omega,
    fun j => .inr (.inr (by have := (order j).2; dsimp only [place]; omega)), trivial,
    fun P text src stack s p m ready wires => ?_⟩
  obtain ⟨textHead, call, jump, text⟩ := at_append.1 text
  obtain ⟨textBody, back, ret, textLoop⟩ := at_append.1 text
  let I (y : σ × α) (m : Memory) := lay.Ready src y.1 m ∧ OnWires (fun i => input (.inl i)) p.1 m ∧ OnWires place y.2 m
  -- One round: run the body above the loop variable, and copy the result down.
  have round : IsSubroutine src P (lay.writable top (len α + used)) room (c.time + 2 * len α + 2)
      (start + head.length + 1 + 1) I fun y => f y.1 (p.1, y.2) := by
    intro stack y m ⟨ready, context, now⟩
    refine (Leads.bind (t' := max 1 (len α) + 1) (f := Law.pure) ((run P textBody src stack y.1 (p.1, y.2) m ready
      (context.pair now)).mono (Layout.writable_mono (by omega) (by omega)) le_rfl le_rfl fun _ _ _ _ => id)
      fun y _ m' same now => ?_).le (by simp only [Cost.add_time]; omega)
    have same' {x} := lay.write_same (m := m') (x := x) (le_refl top) (show top + len α ≤ top + (len α + used) by omega)
    exact Leads.compute (t := 1) back (by omega) (fun _ => same') (.ret ret (by omega)
      ⟨(ready.keep two same now.1).keep two same' (now.1.write le_rfl),
        (context.keep (fun _ => low _) same).keep (fun _ => low _) same',
        fun j => (Memory.wire_write_add (order j).2).trans (now.2 j)⟩)
  obtain ⟨time, le, rounds⟩ := round.loop lt textLoop
  rw [show start + List.length (head ++ _) = entry + (4 * depth + 1) by
    simp only [List.length_append, List.length_cons, length_loopCode, entry]; omega]
  refine (Leads.bind (t' := 1 + (time + (1 + 0))) (μ := .pure (s, p.2)) (post := I) (f := repeated _ n)
    ((copyIn P textHead src stack s p m ready wires).mono (Layout.writable_mono le_rfl (by omega)) (by omega) le_rfl
      fun y _ m' same now => ⟨ready.keep two same now.1, fun i => wires.keep low same (.inl i), now.2⟩)
    fun y _ m' _ now => ?_).le (by simp only [Cost.add_time]; omega)
  exact Leads.call (f := Law.pure) call (by omega) (rounds.called (by omega) now) fun y _ m' _ now =>
    .jump jump (by omega) (.pure ⟨now.1.holds, now.2.2⟩)

end ConstantNoise
