import ConstantNoise.Background.Strategies
import ConstantNoise.Programming.Relocation

/-! # Running the attacker as a routine

The solver answers each query by a quick routine, which may ask for a slow one to follow. The slow one is paid from a
potential that the earlier queries have built up. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {Name Q σ α β : Type} [Store σ] [Bits α]

/-- If the query `q` is worth `extra q`, then all queries together are worth at most `B`. -/
def Strategy.Spends (extra : Q → ℕ) : Strategy Q → (B : ℕ) → Prop
  | .output _, _ => True
  | .draw _ next, B => ∀ x, (next x).Spends extra B
  | .ask q next, B => extra q ≤ B ∧ ∀ x, (next x).Spends extra (B - extra q)

/-- The queries to the oracle `o` can be answered as `handle` prescribes. The time is covered by what the attacker is
charged, by `extra` and by the potential `Φ`. The wires and the room are at most `size`. -/
def Answerable (o : Oracle Q) (handle : α → σ → Q → Law (σ × Tape)) (extra : Q → ℕ) (Φ : σ → ℕ) (length size : ℕ) : Prop :=
  ∃ (quick : Port × σ → α → Law ((Port × σ) × Clipped o.answerLength × Str 1)) (slow : Port × σ → α → Law ((Port × σ) × Unit))
    (c d : Cost), Routine quick c ∧ Routine slow d ∧
    (c.length + d.length + o.answerLength + 5 ≤ length ∧ c.wires + o.answerLength + 1 ≤ size ∧ d.wires ≤ size ∧
      c.room ≤ size ∧ d.room ≤ size) ∧
    ∀ port s a,
      (handle a s (o.query port.content) = (quick (port, s) a).bind fun y =>
        if y.2.2 0 = 1 then (slow (port, y.1.2) a).map fun z => (z.1.2, y.2.1) else .pure (y.1.2, y.2.1)) ∧
      (∀ y ∈ (quick (port, s) a).support, c.time + 2 * o.answerLength + 5 + (if y.2.2 0 = 1 then d.time else 0) + Φ y.1.2 ≤
        o.cost + extra (o.query port.content) + Φ s) ∧
      ∀ z ∈ (slow (port, s) a).support, Φ z.1.2 ≤ Φ s

variable {oracles : Name → Oracle Q} {o : Oracle Q} {handle : α → σ → Q → Law (σ × Tape)} {extra : Q → ℕ} {Φ : σ → ℕ}
  {lay : Layout σ} {spaces : List ℕ} {top size : ℕ} {input : Idx α → ℕ} {P : Code}

variable (handle extra Φ lay spaces top size input) in
/-- A call of the subroutine at `line` answers the query in the attacker's array. -/
def Serves (P : Code) (line : ℕ) (o : Oracle Q) : Prop :=
  ∀ src a s m here stack b room budget (rest : σ × Tape → Law σ) final, P[here]? = some (.call line) →
    stack.length + 2 + size ≤ room → lay.Hosts spaces top input src a s m →
    (∀ s' x m', lay.Hosts spaces top input src a s' m' →
      m'.above lay.free = (m.above lay.free).write answerArray o.answerLength x →
      Leads src P (lay.shared spaces top size) room (budget + Φ s') ((here + 1) :: stack) b m' (rest (s', x)) final) →
    Leads src P (lay.shared spaces top size) room
      (o.cost + extra (o.query ((m.above lay.free).read queryArray)) + Φ s + budget) (here :: stack) b m
      ((handle a s (o.query ((m.above lay.free).read queryArray))).bind rest) final

/-- The subroutine runs the quick routine, hands over the answer, and runs the slow routine if it is asked for. -/
theorem Answerable.serves {length : ℕ} (h : Answerable o handle extra Φ length size) (two : 2 ≤ top)
    (low : ∀ i, input i < top) (answers : 2 ∈ spaces) (line : ℕ) :
    ∃ code : Code, code.length ≤ length ∧ ∀ P, At P line code → Serves handle extra Φ lay spaces top size input P line o := by
  obtain ⟨quick, slow, c, d, hquick, hslow, sizes, spec⟩ := h
  obtain ⟨code, used, room₁, _, sizes₁, -, ⟨-, rfl⟩, run⟩ := RoutineOn.pack hquick
    (pairOrder (clippedOrder _) (stringOrder 1)) (lay.withPort spaces) top line input two low trivial
  obtain ⟨code', used', room₂, _, sizes₂, -, -, run'⟩ :=
    hslow (lay.withPort spaces) top (line + code.length + 1 + 1 + 1) input two low trivial
  simp only [Cost.add_length, Cost.add_wires, Cost.add_room] at sizes₁
  refine ⟨code ++ lay.handOver 2 o.answerLength top ::
    .jumpIf (.fixed 4 (top + o.answerLength)) (line + code.length + 1 + 1 + 1) :: .ret :: (code' ++ [.ret]),
    by simp; omega, fun P text src a s m here stack b room budget rest final call fits hosts next => ?_⟩
  obtain ⟨text, copy, test, ret, text'⟩ := at_append.1 text
  obtain ⟨text', ret', -⟩ := at_append.1 text'
  obtain ⟨law, paid, -⟩ := spec ⟨(m.above lay.free).read queryArray⟩ s a
  dsimp only at law paid
  generalize o.cost + extra _ + Φ s = funds at paid ⊢
  obtain ⟨left, rfl⟩ : ∃ left, funds = c.time + 2 * o.answerLength + 4 + left :=
    (Law.support_nonempty _).elim fun y hy => Nat.exists_eq_add_of_le (by have := paid y hy; omega)
  let finish (y : (Port × σ) × Clipped o.answerLength × Str 1) : Law (σ × Tape) :=
    if y.2.2 0 = 1 then (slow (⟨(m.above lay.free).read queryArray⟩, y.1.2) a).map fun z => (z.1.2, y.2.1)
    else .pure (y.1.2, y.2.1)
  rw [law]
  have deep : ((here + 1) :: stack).length = stack.length + 1 := rfl
  -- The quick routine.
  have runQuick := hosts.routine (stack := (here + 1) :: stack) (used := size) (room := room) (run P text) (by omega) (by omega)
  refine (Leads.step call (by omega) (fun _ => rfl) (fun _ _ => rfl)
    (runQuick.bind (t' := max 1 o.answerLength + (1 + (left + budget))) (f := fun y => (finish y).bind rest)
      fun y hy m₁ _ ⟨hosts₁, guest₁, wires⟩ => ?_)).le (by simp only [Instruction.cost, Cost.add_time]; omega)
  -- Hand over the answer, and look at the bit that asks for the slow routine.
  refine (hosts₁.handOver answers copy (by omega) y.2.1 fun i => wires (.inl ⟨i, ()⟩)).bind (f := fun _ => (finish y).bind rest)
    fun _ _ m₂ _ ⟨hosts₂, guest₂, kept⟩ => Leads.step test (by omega) (fun _ => rfl) (fun _ _ => rfl) ?_
  rw [guest₁] at guest₂
  have flag : m₂.read ((Operand.fixed 4 (top + o.answerLength)).position m₂) 0 = y.2.2 0 :=
    (kept _).trans (wires (.inr ⟨0, ()⟩))
  replace paid := paid y hy
  simp only [Instruction.nextLines, flag, finish]
  split_ifs at paid ⊢
  · -- The slow routine. The query is still in its array.
    have runSlow := hosts₂.routine (stack := (here + 1) :: stack) (used := size) (room := room) (run' P text')
      (by omega) (by omega)
    rw [show (m₂.above lay.free).read queryArray = (m.above lay.free).read queryArray by rw [guest₂]; rfl] at runSlow
    refine (runSlow.bind (t' := 1 + (budget + Φ y.1.2)) (f := fun z => rest (z.1.2, y.2.1))
      fun z hz m₃ _ ⟨hosts₃, guest₃, _⟩ => ?_).le (by omega)
    exact Leads.step ret' (by omega) (fun _ => rfl) (fun _ _ => rfl)
      ((next _ _ m₃ hosts₃ (guest₃.trans guest₂)).le (Nat.add_le_add_left ((spec _ _ a).2.2 z hz) _))
  · exact (Leads.step ret (by omega) (fun _ => rfl) (fun _ _ => rfl) (next _ _ m₂ hosts₂ guest₂)).le
      (by simp only [Instruction.cost]; omega)

/-- The run of the relocated text follows the run of the attacker. -/
theorem Runs.relocated {program : List (Instruction Name)} {M T B entry : ℕ} {lines stack : List ℕ} {guest m : Memory}
    {A : Strategy Q} {handler : Name → ℕ} {src : Source} {a : α} {s : σ} (h : Runs oracles program M lines guest T A)
    (text : At P entry (program.map (.relocate lay.free entry handler))) (changes : ∀ i ∈ program, i.changes ∈ spaces)
    (serves : ∀ name, .query name ∈ program → Serves handle extra Φ lay spaces top size input P (handler name) (oracles name))
    (spends : A.Spends extra B) (hosts : lay.Hosts spaces top input src a s m) (view : m.above lay.free = guest) :
    Leads src P (lay.shared spaces top size) (M + stack.length + 2 + size) (T + B + Φ s) (lines.map (entry + ·) ++ stack)
      stack m (A.runWith (handle a) s) (lay.Hosts spaces top input src a) := by
  induction h generalizing B s m with
  | halt => exact .pure hosts
  | @step line lines _ T i next below fetch _ ih =>
    subst view
    have mem := List.mem_of_getElem? fetch
    have here := at_iff.1 text line _ (by rw [List.getElem?_map, fetch]; rfl)
    have fits : (lines.map (entry + ·) ++ stack).length + 2 + size ≤ M + stack.length + 2 + size := by
      obtain ⟨_, -, lt⟩ := below
      simp only [List.length_cons, List.length_append, List.length_map] at lt ⊢; omega
    rw [List.map_cons, List.cons_append]
    by_cases asks : ∃ name, i = .query name
    · obtain ⟨name, rfl⟩ := asks
      exact (serves name mem src a s m _ _ _ _ (T + (B - extra _)) _ _ here fits hosts
        fun s' x m' hosts view => ih x (spends.2 x) hosts view).le (by have := spends.1; simp only [Instruction.cost]; omega)
    obtain ⟨cost, lines', effect⟩ := i.relocate_spec (base := lay.free) (entry := entry) (m := m) oracles src handler
      (not_exists.1 asks) line
    have after (x) := hosts.guest (used := size) (changes i mem) (effect x).2
    simp only [List.map_append, List.append_assoc, ← lines'] at ih
    rw [Nat.add_assoc (i.cost oracles), Nat.add_assoc (i.cost oracles), ← cost]
    cases i with
    | query name => exact (asks ⟨name, rfl⟩).elim
    | draw l target =>
      exact (Leads.instruction (μ := unif (Str l)) (post := fun x m' => lay.Hosts spaces top input src a s m' ∧
          m'.above lay.free = (Instruction.draw l target).effect oracles (m.above lay.free) (tape x))
        here le_rfl (by omega) (·.take l)
        (by simp only [Instruction.relocate, Instruction.outside, Law.map_map, take_tape, Law.map_id])
        fun x => ⟨mem_support_unif _, (after x).1, (after x).2, (effect x).1.trans (Memory.write_congr (take_tape _).symm)⟩).bind
        fun x _ m' _ now => ih _ (spends x) now.1 now.2
    | _ => exact Leads.step here (by omega) (fun _ => rfl) (after 0).1 (ih 0 spends (after 0).2 (effect 0).1)

/-- One subroutine for each of finitely many names of oracles. -/
theorem exists_handlers {length : Name → ℕ} (h : ∀ name, Answerable (oracles name) handle extra Φ (length name) size)
    (two : 2 ≤ top) (low : ∀ i, input i < top) (answers : 2 ∈ spaces) (line : ℕ) (names : Finset Name) :
    ∃ (code : Code) (handler : Name → ℕ), code.length ≤ ∑ name ∈ names, length name ∧ ∀ P, At P line code →
      ∀ name ∈ names, Serves handle extra Φ lay spaces top size input P (handler name) (oracles name) := by
  classical
  induction names using Finset.induction with
  | empty => exact ⟨[], 0, by simp⟩
  | insert name names new ih =>
    obtain ⟨code, handler, short, old⟩ := ih
    obtain ⟨code', short', serves⟩ := (h name).serves (lay := lay) two low answers (line + code.length)
    refine ⟨code ++ code', Function.update handler name (line + code.length),
      by rw [Finset.sum_insert new, List.length_append]; omega, fun P text other mem => ?_⟩
    rcases eq_or_ne other name with rfl | ne
    · simpa using serves P (at_append.1 text).2
    · simpa [ne] using old P (at_append.1 text).1 other (by simpa [ne] using mem)

variable [Bits β] [Format β] [Wired β] {A : β → Strategy Q} {T M B total : ℕ} {given : α → β} {length : Name → ℕ}

/-- Hand over the input, call the attacker, and release its spaces. There are no more of these than instructions in its
text, so its cost covers their release. -/
theorem HasProgram.exists_code (h : HasProgram oracles A T M) (spends : ∀ b, (A b).Spends extra B) (wiring : IsProj given)
    (answerable : ∀ name, Answerable (oracles name) handle extra Φ (length name) size) (enough : bitLength β ≤ size)
    (short : ∀ names : Finset Name, names.card ≤ T → ∑ name ∈ names, length name ≤ total) (two : 2 ≤ top)
    (low : ∀ i, input i < top) (start : ℕ) :
    ∃ code : Code, code.length ≤ total + 2 * T + bitLength β + 5 ∧ ∀ P, At P start code → ∀ src stack s a m,
      lay.Ready src s m → OnWires input a m → Φ s = 0 →
      Leads src P (lay.writable top size) (stack.length + 1 + (T + B + 2 * bitLength β + 5)) (T + B + 2 * bitLength β + 5)
        (start :: stack) ((start + code.length) :: stack) m ((A (given a)).runWith (handle a) s) (lay.Holds src) := by
  classical
  obtain ⟨program, time, cost, runs⟩ := h
  rw [Nat.cast_le] at cost
  obtain ⟨order, bits⟩ := Wired.order (α := β)
  obtain ⟨spaces, inputs, answers, changes, few⟩ : ∃ spaces : List ℕ, 0 ∈ spaces ∧ 2 ∈ spaces ∧
      (∀ i ∈ program, i.changes ∈ spaces) ∧ spaces.length = program.length + 2 :=
    ⟨0 :: 2 :: program.map Instruction.changes, by simp, by simp, fun i hi => .tail _ (.tail _ (List.mem_map_of_mem hi)), by simp⟩
  let names := (program.filterMap fun | .query name => some name | _ => none).toFinset
  have short := short names ((List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (by omega)))
  obtain ⟨head, used, room, _, sizes, -, ⟨-, rfl⟩, gather⟩ :=
    RoutineOn.pack (Routine.wiring (σ := σ) wiring) order lay top start input two low trivial
  simp only [Cost.add_length, Cost.add_wires, Cost.add_room] at sizes
  obtain ⟨handlers, handler, length_handlers, serves⟩ :=
    exists_handlers (lay := lay) answerable two low answers (start + head.length + 1 + 1 + spaces.length + 1) names
  let entry := start + head.length + 1 + 1 + spaces.length + 1 + handlers.length
  refine ⟨head ++ lay.handOver 0 (bitLength β) top ::
    .call entry :: ((spaces.map (lay.free + ·)).map .release ++ .jump (entry + program.length) ::
      (handlers ++ program.map (.relocate lay.free entry handler))),
    by simp only [List.length_append, List.length_cons, List.length_map]; omega,
    fun P text src stack s a m ready wires zero => ?_⟩
  obtain ⟨textHead, copy, call, text⟩ := at_append.1 text
  obtain ⟨releases, jump, text⟩ := at_append.1 text
  simp only [List.length_map] at jump text
  obtain ⟨textHandlers, text⟩ := at_append.1 text
  rw [show start + List.length (head ++ _) = entry + program.length by
    simp only [List.length_append, List.length_cons, List.length_map, entry]; omega]
  -- The attacker's spaces are blank before and after, so their memory is bounded by the time.
  have wasBlank (p : Position) (hp : p.space ∈ spaces.map (lay.free + ·)) : m p = none :=
    (List.mem_map.1 hp).elim fun z h => ready.blank p (.inr (by omega))
  refine (Leads.restore_in_time (W' := lay.shared spaces top size) (room := M + (stack.length + 1) + 2 + size)
    (post := fun s m' => lay.Holds src s m' ∧ ∀ p, p.space ∈ spaces.map (lay.free + ·) → m' p = none) ?_
    fun _ m' now p hp new => ?_).mono (fun _ => id) le_rfl le_rfl fun _ _ _ _ => And.left
  swap
  · obtain ⟨z, mem, e⟩ := hp.resolve_left new
    have mem := List.mem_map.2 ⟨z, mem, e.symm⟩
    rw [now.2 p mem, wasBlank p mem]
  -- Gather the input on consecutive wires.
  refine (Leads.bind (t' := max 1 (bitLength β) + (1 + (time + B + Φ s + (spaces.length + (1 + 0)))))
    (f := fun _ => (A (given a)).runWith (handle a) s)
    ((gather P textHead src stack s a m ready wires).mono (post' := fun _ m' =>
      lay.Ready src s m' ∧ OnWires input a m' ∧ OnWires (fun j => top + order j) (given a) m')
      (fun p hp => .inl (Layout.writable_mono le_rfl (by omega) hp)) (by omega) le_rfl fun y hy m' same now => ?_)
    fun _ _ m₁ same₁ ⟨ready₁, wires₁, gathered⟩ => ?_).le (by simp only [Cost.add_time]; omega)
  · obtain rfl : y = (s, given a) := by simpa [Law.support_pure] using hy
    exact ⟨ready.keep two same now.1, wires.keep low same, now.2⟩
  have hosts₁ : lay.Hosts spaces top input src a s m₁ := ⟨two, low, wires₁, ready₁.constants, Layout.holds_port ready₁.holds,
    fun p hp => ready₁.blank p (hp.imp_right fun h : lay.free + spaces.sum + 2 ≤ _ => by omega)⟩
  -- Hand over the input.
  have onWires (i : Fin (bitLength β)) : m₁.wire (top + i) = tape (given a) i := by
    obtain ⟨j, rfl⟩ := order.surjective i
    exact (gathered j).trans (bits _ j).symm
  refine (hosts₁.handOver inputs copy (by omega) _ onWires).bind (f := fun _ => (A (given a)).runWith (handle a) s)
    fun _ _ m₂ same₂ ⟨hosts₂, guest, _⟩ => ?_
  rw [show m₁.above lay.free = fun _ => none from funext fun p => ready₁.blank _ (.inr (Nat.le_add_right _ _))] at guest
  -- Call the attacker, and release its spaces.
  refine Leads.call (f := Law.pure) call (by omega) ((runs (given a)).relocated (stack := _ :: stack) text changes
    (fun name mem => serves P textHandlers name (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, mem, rfl⟩)))
    (spends _) hosts₂ guest) fun s' _ m₃ same₃ hosts₃ => ?_
  exact (Layout.Holds.releaseGuest (lay := lay) hosts₃.ready.holds.2 releases (by omega) wasBlank
    fun p hp => (same₃ p hp).trans ((same₂ p hp).trans (same₁ p hp))).bind (f := Law.pure)
    fun _ _ _ _ cleared => .jump jump (by omega) (.pure cleared)

/-- **Running the attacker** on blank tables `τ`, whose potential is zero, and then a routine that inspects them. -/
theorem HasProgram.routine {τ γ : Type} [Store τ] [Blank τ] [Bits γ] {handle : α → τ × σ → Q → Law ((τ × σ) × Tape)}
    {Φ : τ × σ → ℕ} (h : HasProgram oracles A T M) (spends : ∀ b, (A b).Spends extra B) (wiring : IsProj given)
    (answerable : ∀ name, Answerable (oracles name) handle extra Φ (length name) size) (enough : bitLength β ≤ size)
    (short : ∀ names : Finset Name, names.card ≤ T → ∑ name ∈ names, length name ≤ total) (zero : ∀ s, Φ (blank, s) = 0)
    {inspect : τ × σ → α → Law ((τ × σ) × γ)} {c : Cost} (last : Routine inspect c) :
    Routine (fun s a => (((A (given a)).runWith (handle a) (blank, s)).bind fun s' => inspect s' a).map fun y => (y.1.2, y.2))
      ⟨T + B + 2 * bitLength β + 5 + c.time + Blank.count τ, total + 2 * T + bitLength β + 5 + c.length + Blank.count τ,
        size + c.wires, T + B + 2 * bitLength β + 5 + c.time + Blank.count τ⟩ := by
  refine StartsBlank.scope (c := ⟨_, _, _, T + B + 2 * bitLength β + 5 + c.room⟩) (fun lay top start input two low => ?_)
    (.inr le_rfl)
  obtain ⟨code, length_code, run⟩ := h.exists_code (lay := lay) spends wiring answerable enough short two low start
  obtain ⟨code', used, room, output, sizes, high, -, run'⟩ := last lay top (start + code.length) input two low trivial
  refine ⟨code ++ code', size + used, T + B + 2 * bitLength β + 5 + room, output, by simp; omega,
    fun j => (high j).imp_right (.imp_right fun _ => by omega), fun P text src stack s a m ready wires => ?_⟩
  rw [at_append] at text
  rw [List.length_append, ← Nat.add_assoc start]
  exact ((run P text.1 src stack _ a m ready wires (zero s)).mono
    (post' := fun s m' => lay.Ready src s m' ∧ OnWires input a m') (Layout.writable_mono le_rfl (by omega)) (by omega) le_rfl
    fun _ _ _ same now => ⟨ready.keep two same now, wires.keep low same⟩).bind fun s' _ m' _ now =>
      (run' P text.2 src stack s' a m' now.1 now.2).mono (Layout.writable_mono le_rfl (by omega)) (by omega) le_rfl
        fun _ _ _ _ => id

end ConstantNoise
