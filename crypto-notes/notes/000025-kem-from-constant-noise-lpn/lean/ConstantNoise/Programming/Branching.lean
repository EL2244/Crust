import ConstantNoise.Programming.Composition
import Shared.Complexity.Math.F2

/-! # Gates, random bits, copying, and branches

These are the smallest routines. Branching on every bit of a short input gives a table in the text of the program, which is
long but is consulted quickly. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {σ α β : Type} [Store σ] [Bits α] [Bits β] {lay : Layout σ} {src : Source} {m : Memory}
  {top used first n : ℕ} {s : σ} {c d : Cost} {x : Tape}

/-! ## Writing to wires -/

theorem Memory.wire_write (i : ℕ) :
    (m.write ⟨4, [], first⟩ n x).wire i = if first ≤ i ∧ i < first + n then x (i - first) else m.wire i := by
  simp only [Memory.wire, Memory.write, true_and]
  split <;> rfl

theorem Memory.wire_write_add {i : ℕ} (h : i < n) : (m.write ⟨4, [], first⟩ n x).wire (first + i) = x i := by
  rw [wire_write, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem Memory.space_write {p : Position} {z : ℕ} (h : z ≠ p.space) : (m.write p n x).space z = m.space z := by
  funext address i
  simp [Memory.space, Memory.write, h]

theorem Layout.Holds.write (h : lay.Holds src s m) {p : Position} (low : p.space ≤ 4) : lay.Holds src s (m.write p n x) := by
  have same (z) : (m.write p n x).space (lay.space z) = m.space (lay.space z) :=
    Memory.space_write (by have := lay.range z; omega)
  simpa only [Layout.Holds, same] using h

theorem Layout.write_same (lo : top ≤ first) (hi : first + n ≤ top + used) :
    ∀ p ∉ lay.writable top used, m.write ⟨4, [], first⟩ n x p = m p :=
  fun _ hp => ite_eq_right fun ⟨a, b, c, d⟩ => hp (.inl ⟨a, b, lo.trans c, d.trans_le hi⟩)

theorem Instruction.effect_compute {op : F2 → F2 → F2} {a b : Operand} :
    (Instruction.compute op n (.fixed 4 first) a b).effect src.oracles m x =
      m.write ⟨4, [], first⟩ n fun i => op (m.read (a.position m) i) (m.read (b.position m) i) := rfl

def copyWires (n target source : ℕ) : Instruction Unit :=
  .compute (fun x _ => x) n (.fixed 4 target) (.fixed 4 source) (.fixed 4 source)

/-- Copy scattered wires to consecutive ones. -/
theorem Leads.gather {P : Code} {start room : ℕ} {stack : List ℕ} (source : ℕ → ℕ) (fits : stack.length < room)
    (le : n ≤ used) (apart : ∀ i < n, source i < top ∨ top + n ≤ source i) (holds : lay.Holds src s m)
    (text : At P start ((List.range n).map fun i => copyWires 1 (top + i) (source i))) :
    Leads src P (lay.writable top used) room n (start :: stack) ((start + n) :: stack) m (.pure ()) fun _ m' =>
      lay.Holds src s m' ∧ (∀ i < n, m'.wire (top + i) = m.wire (source i)) ∧
        ∀ i, i < top ∨ top + n ≤ i → m'.wire i = m.wire i := by
  induction n with
  | zero => exact .pure ⟨holds, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, at_append, List.length_map, List.length_range] at text
    refine (ih (by omega) (fun i hi => by have := apart i (by omega); omega) text.1).bind (f := fun _ => .pure ())
      fun _ _ m' _ ⟨holds, copied, kept⟩ => ?_
    refine Leads.compute (t := 0) text.2.1 fits (fun _ => Layout.write_same (first := top + n) (by omega) (by omega))
      (.pure ⟨holds.write le_rfl, fun i hi => ?_, fun i hi => ?_⟩)
    · refine (Memory.wire_write _).trans ?_
      split
      · obtain rfl : i = n := by omega
        rw [Nat.sub_self]
        exact kept _ (by have := apart i hi; dsimp only [Operand.position]; omega)
      · exact copied i (by omega)
    · exact (Memory.wire_write _).trans ((ite_eq_right (by omega)).trans (kept i (by omega)))

/-- The output lies on the first `n` of the routine's own wires, in the given order. -/
def Packed (order : Idx β ≃ Fin n) (top used : ℕ) (output : Idx β → ℕ) : Prop := n ≤ used ∧ output = fun j => top + order j

def someOrder (β : Type) [Bits β] : Idx β ≃ Fin (len β) := (Fintype.equivFin _).trans (finCongr card_idx)

def stringOrder (n : ℕ) : Idx (Str n) ≃ Fin n := Equiv.sigmaPUnit (Fin n)

variable {req : (Idx α → ℕ) → Prop} {prom : ℕ → ℕ → (Idx β → ℕ) → Prop} {f g : σ → α → Law (σ × β)}

theorem RoutineOn.pack (h : RoutineOn req prom f c) (order : Idx β ≃ Fin n) :
    RoutineOn req (Packed order) f (c + ⟨n, n, n, 0⟩) := fun lay top start input two low ok => by
  obtain ⟨code, used, room, output, sizes, high, -, run⟩ :=
    h lay (top + n) start input (by omega) (fun i => Nat.lt_add_right _ (low i)) ok
  let source (i : ℕ) := if h : i < n then output (order.symm ⟨i, h⟩) else 0
  have apart (i) (hi : i < n) : source i < top ∨ top + n ≤ source i := by
    simp only [source, dite_eq_left hi]
    rcases high (order.symm ⟨i, hi⟩) with h | ⟨j, e⟩ | h
    exacts [.inl (by omega), .inl (e ▸ low j), .inr h.1]
  refine ⟨code ++ (List.range n).map fun i => copyWires 1 (top + i) (source i), n + used, room, fun j => top + order j,
    by simp; omega, fun j => .inr (.inr (by have := (order j).2; dsimp only; omega)), ⟨by omega, rfl⟩,
    fun P text src stack s a m ready wires => ?_⟩
  rw [at_append] at text
  rw [List.length_append, List.length_map, List.length_range, ← Nat.add_assoc start]
  refine ((run P text.1 src stack s a m ready wires).mono (Layout.writable_mono (by omega) (by omega)) le_rfl le_rfl
    fun _ _ _ _ => id).bind (f := Law.pure) fun y _ m' _ now => ?_
  refine (Leads.gather source (by omega) (by omega) apart now.1 text.2).map (fun _ => y) fun _ _ _ _ copied =>
    ⟨copied.1, fun j => ?_⟩
  rw [copied.2.1 _ (order j).2, ← now.2 j]
  simp [source]

/-! ## Single instructions -/

/-- One instruction that writes its result `value` to fresh wires. -/
theorem RoutineOn.instruction {μ : σ → α → Law β} {t : ℕ} (order : Idx β ≃ Fin n)
    (h : ∀ (lay : Layout σ) top input, req input → ∃ i : Instruction Unit, ∀ src s a m, lay.Ready src s m → OnWires input a m →
      i.cost src.oracles ≤ t ∧ (∀ line, i.nextLines m line = [line + 1]) ∧ ∃ value : Tape → β,
        (i.outside src).map value = μ s a ∧ ∀ x, value x ∈ (μ s a).support ∧
          ∃ y, i.effect src.oracles m x = m.write ⟨4, [], top⟩ n y ∧ ∀ j, y (order j) = bit j (value x)) :
    RoutineOn req (Packed order) (fun s a => (μ s a).map fun b => (s, b)) ⟨t, 1, n, 0⟩ := fun lay top start input _ _ ok => by
  obtain ⟨i, spec⟩ := h lay top input ok
  refine ⟨[i], n, 0, fun j => top + order j, ⟨le_rfl, le_rfl, le_rfl⟩,
    fun j => .inr (.inr (by have := (order j).2; dsimp only; omega)), ⟨le_rfl, rfl⟩,
    fun P text src stack s a m ready wires => ?_⟩
  obtain ⟨cost, lines, value, law, effect⟩ := spec src s a m ready wires
  show Leads _ _ _ _ _ _ ([start + 1] ++ stack) _ _ _
  rw [← lines]
  refine Leads.instruction text.1 cost (by omega) (fun x => (s, value x)) (by dsimp only; rw [← law]; rfl) fun x => ?_
  obtain ⟨mem, y, e, bits⟩ := effect x
  rw [e]
  exact ⟨Law.mem_support_map.2 ⟨_, mem, rfl⟩, Layout.write_same le_rfl le_rfl, ready.holds.write le_rfl,
    fun j => (Memory.wire_write_add (order j).2).trans (bits j)⟩

theorem Routine.gate (op : F2 → F2 → F2) :
    Routine (fun (s : σ) (a : F2 × F2) => .pure (s, fun _ : Fin 1 => op a.1 a.2)) ⟨1, 1, 1, 0⟩ := by
  refine RoutineOn.routine (RoutineOn.instruction (μ := fun _ (a : F2 × F2) => .pure fun _ : Fin 1 => op a.1 a.2)
    (stringOrder 1) fun lay top input _ => ?_)
  refine ⟨.compute op 1 (.fixed 4 top) (.fixed 4 (input (.inl ()))) (.fixed 4 (input (.inr ()))),
    fun src s a m _ wires => ⟨le_rfl, fun _ => rfl, fun _ _ => op a.1 a.2, rfl, fun _ =>
      ⟨by simp [Law.support_pure], _, Instruction.effect_compute, fun j => ?_⟩⟩⟩
  rw [Nat.lt_one_iff.1 (stringOrder 1 j).2]
  exact congrArg₂ op (wires (.inl ())) (wires (.inr ()))

theorem Routine.draw (n : ℕ) : Routine (fun (s : σ) (_ : α) => (unif (Str n)).map fun x => (s, x)) ⟨max 1 n, 1, n, 0⟩ :=
  RoutineOn.routine <| RoutineOn.instruction (μ := fun _ _ => unif (Str n)) (stringOrder n)
    fun _ top _ _ => ⟨.draw n (.fixed 4 top), fun _ _ _ _ _ _ => ⟨le_rfl, fun _ => rfl, fun x => x.take n,
      by simp only [Instruction.outside, Law.map_map, take_tape, Law.map_id],
      fun x => ⟨mem_support_unif _, x, rfl, fun _ => rfl⟩⟩⟩

/-! ## Branches -/

/-- Both branches leave their output in the same place. -/
theorem RoutineOn.branch {order : Idx β ≃ Fin n} (i : Idx α) (hf : RoutineOn req (Packed order) f c)
    (hg : RoutineOn req (Packed order) g d) :
    RoutineOn req (Packed order) (fun s a => if bit i a = 1 then f s a else g s a)
      ⟨max c.time d.time + 2, c.length + d.length + 2, max c.wires d.wires, max c.room d.room⟩ := by
  intro lay top start input two low ok
  obtain ⟨no, used, room, _, sizes, -, ⟨enough, rfl⟩, run⟩ := hg lay top (start + 1) input two low ok
  obtain ⟨yes, used', room', _, sizes', -, ⟨-, rfl⟩, run'⟩ := hf lay top (start + 1 + no.length + 1) input two low ok
  refine ⟨.jumpIf (.fixed 4 (input i)) (start + 1 + no.length + 1) ::
      (no ++ .jump (start + 1 + no.length + 1 + yes.length) :: yes),
    max used used', max room room', fun j => top + order j, by simp; omega,
    fun j => .inr (.inr (by have := (order j).2; dsimp only; omega)), ⟨by omega, rfl⟩,
    fun P text src stack s a m ready wires => ?_⟩
  obtain ⟨test, rest⟩ := text
  obtain ⟨textNo, skip, textYes⟩ := at_append.1 rest
  have read : m.read ((Operand.fixed 4 (input i)).position m) 0 = bit i a := wires i
  rw [show start + List.length _ = start + 1 + no.length + 1 + yes.length by simp; omega]
  refine (Leads.step (t := max c.time d.time + 1) test (by omega) (fun _ => rfl) (fun _ _ => rfl) ?_).le
    (by simp only [Instruction.cost, Operand.cost]; omega)
  simp only [Instruction.nextLines, read]
  split
  · exact (run' P textYes src stack s a m ready wires).mono (Layout.writable_mono le_rfl (by omega)) (by omega)
      (by omega) fun _ _ _ _ => id
  · refine Leads.bind (t' := 1) (f := Law.pure) ((run P textNo src stack s a m ready wires).mono
      (Layout.writable_mono le_rfl (by omega)) (by omega) (Nat.le_max_right _ _) fun _ _ _ _ => id) fun y _ m' _ now => ?_
    exact Leads.step (t := 0) skip (by omega) (fun _ => rfl) (fun _ _ => rfl) (.pure now)

/-- A subroutine that branches on each of the bits in `S` and then writes a constant. -/
theorem exists_decisionTree (lay : Layout σ) {input : Idx α → ℕ} (two : 2 ≤ top) (low : ∀ i, input i < top)
    (S : Finset (Idx α)) (start : ℕ) (G : (Idx α → F2) → β) (depends : DependsOn G S) :
    ∃ code : Code, code.length + 1 ≤ 2 ^ S.card * (len β + 2) ∧ ∀ P, At P start code → ∀ src stack s (a : α) m,
      lay.Ready src s m → OnWires input a m →
      Leads src P (lay.writable top (len β)) (stack.length + 1) (S.card + len β + 1) (start :: stack) stack m
        (.pure (s, G (bits a))) fun y m' => lay.Holds src y.1 m' ∧ OnWires (fun j => top + someOrder β j) y.2 m' := by
  classical
  induction S using Finset.induction generalizing start G with
  | empty =>
    obtain ⟨code, used, room, _, sizes, -, ⟨-, rfl⟩, run⟩ :=
      RoutineOn.pack (Routine.wiring (σ := σ) (.const (G 0))) (someOrder β) lay top start input two low trivial
    simp only [Cost.add_length, Cost.add_wires, Cost.add_room] at sizes
    refine ⟨code ++ [.ret], by simp; omega, fun P text src stack s a m ready wires => ?_⟩
    rw [at_append] at text
    rw [depends (x := bits a) (y := 0) (by simp)]
    refine Leads.bind (t' := 1) (μ := .pure (s, G 0)) (f := Law.pure) ((run P text.1 src stack s a m ready wires).mono
      (Layout.writable_mono le_rfl (by omega)) (by omega) (by simp) fun _ _ _ _ => id) fun y _ m' _ now => ?_
    exact Leads.step (t := 0) text.2.1 (by omega) (fun _ => rfl) (fun _ _ => rfl) (.pure now)
  | insert i S new ih =>
    have fixed (start) (b : F2) := ih start (fun x => G (Function.update x i b))
      (by simpa only [Finset.erase_insert new] using depends.update i b)
    obtain ⟨no, short, run⟩ := fixed (start + 1) 0
    obtain ⟨yes, short', run'⟩ := fixed (start + 1 + no.length) 1
    rw [Finset.card_insert_of_notMem new, pow_succ, Nat.mul_right_comm]
    refine ⟨.jumpIf (.fixed 4 (input i)) (start + 1 + no.length) :: (no ++ yes), by simp; omega,
      fun P ⟨test, text⟩ src stack s a m ready wires => ?_⟩
    rw [at_append] at text
    have read : m.read ((Operand.fixed 4 (input i)).position m) 0 = bit i a := wires i
    refine (Leads.step (t := S.card + len β + 1) test (by omega) (fun _ => rfl) (fun _ _ => rfl) ?_).le
      (by simp only [Instruction.cost, Operand.cost]; omega)
    rw [← Function.update_eq_self i (bits a)]
    simp only [Instruction.nextLines, read, show bits a i = bit i a from rfl]
    rcases F2.eq_zero_or_one (bit i a) with e | e <;> rw [e]
    exacts [run P text.1 src stack s a m ready wires, run' P text.2 src stack s a m ready wires]

/-- Any function of a few bits is a decision tree in the text of the program. -/
theorem Routine.decisionTree [Faithful α] [Nonempty α] (F : α → β) :
    Routine (fun (s : σ) a => .pure (s, F a)) ⟨len α + len β + 3, 2 ^ len α * (len β + 2) + 1, len β, 1⟩ := by
  intro lay top start input two low _
  obtain ⟨code, short, run⟩ := exists_decisionTree lay two low Finset.univ (start + 1 + 1)
    (fun x => F (Function.invFun bits x)) (Finset.coe_univ (α := Idx α) ▸ dependsOn_univ _)
  simp only [Finset.card_univ, card_idx, Function.leftInverse_invFun Faithful.inj _] at short run
  refine ⟨.call (start + 1 + 1) :: .jump (start + (code.length + 1 + 1)) :: code, len β, 1, fun j => top + someOrder β j,
    by simp; omega, fun j => .inr (.inr (by have := (someOrder β j).2; dsimp only; omega)), trivial,
    fun P ⟨call, jump, text⟩ src stack s a m ready wires => ?_⟩
  exact (Leads.step call (by simp) (fun _ => rfl) (fun _ _ => rfl)
    ((run P text src ((start + 1) :: stack) s a m ready wires).bind (f := Law.pure) fun y _ m' _ now =>
      Leads.step (t := 0) jump (by simp) (fun _ => rfl) (fun _ _ => rfl) (.pure now))).le
    (by simp only [Instruction.cost]; omega)

end ConstantNoise
