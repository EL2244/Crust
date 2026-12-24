import ConstantNoise.Programming.Branching

/-! # Reading and writing at computed addresses

An instruction works on consecutive bits. So the routines of this file ask for their input on consecutive wires, and leave
their output in the same form. Each is one instruction, and the operations on tables are built from them. -/

noncomputable section
namespace ConstantNoise
open Complexity

/-- An operand, described without reference to a layout. -/
inductive Place (Slot : Type)
  | input (offset : ℕ)
  | fixed (z : Slot) (offset : ℕ)
  | computed (z : Slot) (offset : ℕ) (pointer : Place Slot) (length : ℕ)

variable {σ α β : Type} [Store σ] [Bits α] [Bits β] {n l k : ℕ} {c : Cost}

namespace Place

@[simp] def cost {Z : Type} : Place Z → ℕ
  | computed _ _ pointer length => length + pointer.cost
  | input _ | fixed .. => 0

def read {Z : Type} (M : Z → Space) (x : Tape) : Place Z → Tape
  | input offset => x.drop offset
  | fixed z offset => (M z []).drop offset
  | computed z offset pointer length => (M z (List.ofFn ((pointer.read M x).take length))).drop offset

def operand (lay : Layout σ) (base : ℕ) : Place (Slot σ) → Operand
  | input offset => .fixed 4 (base + offset)
  | fixed z offset => .fixed (lay.space z) offset
  | computed z offset pointer length => .computed (lay.space z) offset (pointer.operand lay base) length

theorem cost_operand (lay : Layout σ) (base : ℕ) (p : Place (Slot σ)) : (p.operand lay base).cost = p.cost := by
  induction p <;> simp [operand, Operand.cost, *]

theorem read_operand (lay : Layout σ) (base : ℕ) (m : Memory) (p : Place (Slot σ)) :
    m.read ((p.operand lay base).position m) = p.read (fun z => m.space (lay.space z)) fun i => m.wire (base + i) := by
  induction p with
  | input offset => exact funext fun i => congrArg m.wire (Nat.add_assoc base offset i)
  | fixed => rfl
  | computed z offset pointer length ih => rw [read, ← ih]; rfl

/-- The first `l` bits at this place are a function `v` of the state and the input, if the input lies in this order. -/
def Shows (p : Place (Slot σ)) (order : Idx α ≃ Fin n) (v : σ → α → Str l) : Prop :=
  ∀ src M s a (x : Tape), Store.Holds src M s → (∀ j, x (order j) = bit j a) → (p.read M x).take l = v s a

theorem Shows.read {p : Place (Slot σ)} {order : Idx α ≃ Fin n} {v : σ → α → Str l} (h : p.Shows order v)
    {lay : Layout σ} {src s m} {base : ℕ} {a : α} (holds : lay.Holds src s m)
    (wires : OnWires (fun j => base + (order j).val) a m) :
    (m.read ((p.operand lay base).position m)).take l = v s a := by
  rw [read_operand, h _ _ _ a (fun i => m.wire (base + i)) holds wires]

end Place

/-- The input lies on consecutive wires. -/
def Consecutive (order : Idx α ≃ Fin n) (input : Idx α → ℕ) : Prop := ∃ base : ℕ, input = fun j => base + (order j).val

variable {order : Idx α ≃ Fin n}

/-- It costs `n` to bring an input into this form. -/
theorem RoutineOn.of_consecutive {prom} {f : σ → α → Law (σ × β)} (h : RoutineOn (Consecutive order) prom f c) :
    Routine f (⟨n, n, n, 0⟩ + c) := by
  have second : RoutineOn (α := α × α) (fun input => Consecutive order fun j => input (Sum.inr j))
      (fun _ _ _ => True) (fun s (p : α × α) => f s p.2) c := fun lay top start input two low ok => by
    obtain ⟨code, used, room, output, sizes, high, -, run⟩ := h lay top start _ two (fun _ => low _) ok
    exact ⟨code, used, room, output, sizes, fun j => (high j).imp_right (.imp_left fun ⟨i, e⟩ => ⟨.inr i, e⟩), trivial,
      fun P text src stack s p m ready wires => run P text src stack s p.2 m ready fun j => wires (.inr j)⟩
  exact ((RoutineOn.pack (Routine.wiring .id) order).seq (final := fun _ _ _ => True) second
    fun top _ _ _ _ packed => ⟨⟨top, packed.2⟩, fun _ _ _ => trivial⟩).le (by simp [Cost.le_iff])

variable {p q : Place (Slot σ)} {u v : σ → α → Str l}

/-- Combine two strings, bit by bit. -/
theorem RoutineOn.compute (op : F2 → F2 → F2) (hp : p.Shows order u) (hq : q.Shows order v) :
    RoutineOn (Consecutive order) (Packed (stringOrder l)) (fun s a => .pure (s, fun i => op (u s a i) (v s a i)))
      ⟨l + p.cost + q.cost + 1, 1, l, 0⟩ := by
  refine RoutineOn.instruction (μ := fun s a => .pure fun i => op (u s a i) (v s a i)) _ ?_
  rintro lay top _ ⟨base, rfl⟩
  refine ⟨.compute op l (.fixed 4 top) (p.operand lay base) (q.operand lay base), fun src s a m ready wires =>
    ⟨by simp only [Instruction.cost, Operand.cost, Place.cost_operand]; omega, fun _ => rfl,
      fun _ i => op (u s a i) (v s a i), rfl, fun _ => ⟨by simp [Law.support_pure], _, Instruction.effect_compute, fun j => ?_⟩⟩⟩
  exact congrArg₂ op (congrFun (hp.read ready.holds wires) j.1) (congrFun (hq.read ready.holds wires) j.1)

theorem RoutineOn.load (hp : p.Shows order u) :
    RoutineOn (Consecutive order) (Packed (stringOrder l)) (fun s a => .pure (s, u s a)) ⟨l + p.cost + 1, 1, l, 0⟩ := by
  refine RoutineOn.instruction (μ := fun s a => .pure (u s a)) _ ?_
  rintro lay top _ ⟨base, rfl⟩
  exact ⟨.compute (fun x _ => x) l (.fixed 4 top) (p.operand lay base) (.fixed 4 0), fun src s a m ready wires =>
    ⟨by simp only [Instruction.cost, Operand.cost, Place.cost_operand]; omega, fun _ => rfl, fun _ => u s a, rfl,
      fun _ => ⟨by simp [Law.support_pure], _, Instruction.effect_compute, fun j => congrFun (hp.read ready.holds wires) j.1⟩⟩⟩

/-- Add a string to the output, without copying it first. -/
theorem RoutineOn.addTo (h : RoutineOn (Consecutive order) (Packed (stringOrder l)) (fun s a => .pure (s, u s a)) c)
    (hp : p.Shows order v) : RoutineOn (Consecutive order) (Packed (stringOrder l)) (fun s a => .pure (s, u s a + v s a))
      (c + ⟨l + p.cost + 1, 1, 0, 0⟩) := fun lay top start input two low ok => by
  obtain ⟨code, used, room, _, sizes, high, ⟨enough, rfl⟩, run⟩ := h lay top start input two low ok
  obtain ⟨base, rfl⟩ := ok
  refine ⟨code ++ [.compute (· + ·) l (.fixed 4 top) (.fixed 4 top) (p.operand lay base)], used, room, _,
    by simp; omega, high, ⟨enough, rfl⟩, fun P text src stack s a m ready wires => ?_⟩
  rw [at_append] at text
  rw [List.length_append, ← Nat.add_assoc start]
  refine (run P text.1 src stack s a m ready wires).bind (f := fun _ => .pure (s, u s a + v s a)) fun y hy m' same now => ?_
  obtain rfl : y = (s, u s a) := by simpa [Law.support_pure] using hy
  refine (Leads.compute (t := 0) text.2.1 (by omega) (fun _ => Layout.write_same (first := top) le_rfl (by omega))
    (.pure ⟨now.1.write le_rfl, fun j => (Memory.wire_write_add j.1.2).trans ?_⟩)).le
    (by simp only [Operand.cost, Place.cost_operand]; omega)
  exact congrArg₂ (· + ·) (now.2 j) (congrFun (hp.read now.1 (wires.keep low same)) j.1)

open Classical in
/-- Write the string at `q` to the slot `z`, under the address at `p`. -/
theorem RoutineOn.store {key : σ → α → Str k} (z : Slot σ) (offset : ℕ) (hp : p.Shows order key) (hq : q.Shows order v)
    (next : σ → α → σ) (cells : ∀ x : Str k, ∀ i < l, Store.cells z (List.ofFn x) (offset + i))
    (holds : ∀ src M s a, Store.Holds src M s → Store.Holds src (fun z' address i =>
      if z' = z ∧ address = List.ofFn (key s a) ∧ offset ≤ i ∧ i < offset + l then tape (v s a) (i - offset)
      else M z' address i) (next s a)) :
    RoutineOn (Consecutive order) (fun _ _ _ => True) (fun s a => .pure (next s a, ()))
      ⟨l + k + p.cost + q.cost + 1, 1, 0, 0⟩ := by
  rintro lay top start _ - - ⟨base, rfl⟩
  refine ⟨[.compute (fun x _ => x) l ((Place.computed z offset p k).operand lay base) (q.operand lay base) (.fixed 4 0)],
    0, 0, Empty.elim, by simp, fun j => j.elim, trivial, fun P text src stack s a m ready wires => ?_⟩
  refine (Leads.step (t := 0) (m₁ := m.write ⟨lay.space z, List.ofFn (key s a), offset⟩ l
    (m.read ((q.operand lay base).position m))) text.1 (by omega) (fun _ => ?_) ?_ (.pure ⟨?_, fun j => j.elim⟩)).le
    (by simp only [Instruction.cost, Operand.cost, Place.cost_operand, Place.cost]; omega)
  · rw [← hp.read ready.holds wires]; rfl
  · refine fun r hr => ite_eq_right fun ⟨space, address, lo, hi⟩ => hr (.inr ⟨z, space, ?_⟩)
    dsimp only at address lo hi
    rw [address, ← Nat.add_sub_cancel' lo]
    exact cells _ _ (by omega)
  · refine cast (congrArg (Store.Holds src · (next s a)) ?_) (holds src _ s a ready.holds)
    funext z' address i
    simp only [Memory.space, Memory.write, lay.injective.eq_iff]
    split
    · rw [← hq.read ready.holds wires, tape_take, ite_eq_left (by omega)]; rfl
    · rfl

end ConstantNoise
