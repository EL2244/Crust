import ConstantNoise.Programming.Loops
import ConstantNoise.Programming.Scopes
import ConstantNoise.Programming.Wiring

/-! # The attacker's code inside a solver

The attacker's text is copied with its lines and address spaces shifted. Each of its queries becomes the call of a
subroutine of the solver. All its other instructions run as they are, and cost the same. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {Name Q σ α : Type} [Store σ] [Bits α] {base entry l : ℕ} {m m' : Memory} {x : Tape}

def Position.shift (base : ℕ) (p : Position) : Position := ⟨base + p.space, p.address, p.offset⟩

def Operand.shift (base : ℕ) : Operand → Operand
  | fixed z offset => fixed (base + z) offset
  | computed z offset pointer length => computed (base + z) offset (pointer.shift base) length

def Operand.space : Operand → ℕ
  | fixed z _ | computed z .. => z

/-- The attacker's view of the memory. -/
def Memory.above (m : Memory) (base : ℕ) : Memory := fun p => m (p.shift base)

/-- The attacker's spaces begin at `base` and its text at `entry`. The subroutine for a query begins at `handler name`. -/
def Instruction.relocate (base entry : ℕ) (handler : Name → ℕ) : Instruction Name → Instruction Unit
  | .compute f l target a b => .compute f l (target.shift base) (a.shift base) (b.shift base)
  | .draw l target => .draw l (target.shift base)
  | .query name => .call (handler name)
  | .release z => .release (base + z)
  | .jump line => .jump (entry + line)
  | .jumpIf b line => .jumpIf (b.shift base) (entry + line)
  | .call line => .call (entry + line)
  | .ret => .ret

/-- The only address space that an instruction can change. -/
def Instruction.changes : Instruction Name → ℕ
  | .compute _ _ target .. | .draw _ target => target.space
  | .release z => z
  | _ => 2

theorem Operand.cost_shift (o : Operand) : (o.shift base).cost = o.cost := by
  induction o <;> simp [shift, cost, *]

theorem Operand.position_shift (o : Operand) : (o.shift base).position m = (o.position (m.above base)).shift base := by
  induction o with
  | fixed => rfl
  | computed z offset pointer length ih => simp only [shift, position, ih]; rfl

theorem Operand.space_shift (o : Operand) : ((o.shift base).position m).space = base + o.space := by cases o <;> rfl

theorem Memory.above_write (p : Position) : (m.write (p.shift base) l x).above base = (m.above base).write p l x := by
  funext q
  simp only [above, write, Position.shift, Nat.add_left_cancel_iff]

theorem Memory.write_congr {p : Position} {y : Tape} (h : x.take l = y.take l) : m.write p l x = m.write p l y :=
  funext fun q => ite_congr rfl (fun inside => congrArg some (congrFun h ⟨q.offset - p.offset, by omega⟩)) fun _ => rfl

/-- An instruction other than a query costs the same after the move, and does the same in the attacker's view. -/
theorem Instruction.relocate_spec (oracles : Name → Oracle Q) (src : Source) (handler : Name → ℕ) {i : Instruction Name}
    (plain : ∀ name, i ≠ .query name) (line : ℕ) :
    (i.relocate base entry handler).cost src.oracles = i.cost oracles ∧
    (i.relocate base entry handler).nextLines m (entry + line) = (i.nextLines (m.above base) line).map (entry + ·) ∧
    ∀ x, ((i.relocate base entry handler).effect src.oracles m x).above base = i.effect oracles (m.above base) x ∧
      ∀ p, p.space ≠ base + i.changes → (i.relocate base entry handler).effect src.oracles m x p = m p := by
  cases i with
  | query name => exact (plain name rfl).elim
  | compute f l target a b =>
    exact ⟨by simp only [relocate, cost, Operand.cost_shift], rfl, fun x =>
      ⟨by simp only [relocate, effect, Operand.position_shift, Memory.above_write]; rfl,
        fun p hp => ite_eq_right fun h => hp (h.1.trans target.space_shift)⟩⟩
  | draw l target =>
    exact ⟨by simp only [relocate, cost, Operand.cost_shift], rfl, fun x =>
      ⟨by simp only [relocate, effect, Operand.position_shift, Memory.above_write],
        fun p hp => ite_eq_right fun h => hp (h.1.trans target.space_shift)⟩⟩
  | release z =>
    exact ⟨rfl, rfl, fun x => ⟨funext fun p => if_congr Nat.add_left_cancel_iff rfl rfl, fun p hp => ite_eq_right hp⟩⟩
  | jumpIf b target =>
    refine ⟨by simp only [relocate, cost, Operand.cost_shift], ?_, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    simp only [relocate, nextLines, Operand.position_shift, List.map, apply_ite (entry + ·)]
    rfl
  | _ => exact ⟨rfl, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

/-! ## The solver's side -/

/-- A tape of which only the first `l` bits lie on wires. -/
def Clipped (_l : ℕ) : Type := Tape

instance : Bits (Clipped l) := ⟨Idx (Str l), fun j s => s j.1.val⟩

def clip (l : ℕ) (s : Tape) : Clipped l := s

def clippedOrder (l : ℕ) : Idx (Clipped l) ≃ Fin l := stringOrder l

/-- The attacker's query array, which the solver's subroutines can read. -/
structure Port where
  content : Tape

instance : Store Port := ⟨Unit, fun _ _ _ => False, fun _ M port => M () [] = port.content⟩

variable {lay : Layout σ} {spaces : List ℕ} {top used : ℕ} {src : Source} {input : Idx α → ℕ} {a : α} {s s' : σ}

/-- The attacker has the `spaces` from `lay.free` on, and the subroutines work above them. -/
def Layout.withPort (lay : Layout σ) (spaces : List ℕ) : Layout (Port × σ) where
  space := Sum.elim (fun _ => lay.free + 1) lay.space
  free := lay.free + spaces.sum + 2
  injective := Function.Injective.sumElim (fun _ _ _ => rfl) lay.injective fun _ z => (Nat.lt_add_right _ (lay.range z).2).ne'
  range
    | .inl _ => show 4 < lay.free + 1 ∧ lay.free + 1 < _ by have := lay.four_lt; omega
    | .inr z => show 4 < lay.space z ∧ lay.space z < _ by have := lay.range z; omega
  four_lt := by have := lay.four_lt; omega

/-- What the solver and the attacker together may change. -/
def Layout.shared (lay : Layout σ) (spaces : List ℕ) (top used : ℕ) : Set Position :=
  {p | p ∈ lay.writable top used ∨ ∃ z ∈ spaces, p.space = lay.free + z}

theorem Layout.withPort_writable {used' : ℕ} (le : used' ≤ used) :
    (lay.withPort spaces).writable top used' ⊆ lay.writable top used := by
  rintro p (⟨a, b, c, d⟩ | ⟨z | z, e, cell⟩)
  exacts [.inl ⟨a, b, c, by omega⟩, cell.elim, .inr ⟨z, e, cell⟩]

theorem Layout.above_same (same : ∀ p ∉ lay.writable top used, m' p = m p) : m'.above lay.free = m.above lay.free := by
  refine funext fun p => same _ ?_
  rintro (⟨e, -⟩ | ⟨z, e, -⟩)
  exacts [(Nat.lt_add_right _ lay.four_lt).ne' e, (Nat.lt_add_right _ (lay.range z).2).ne' e]

/-- While the attacker runs, the solver's wires hold `a` and its tables hold `s`. -/
structure Layout.Hosts (lay : Layout σ) (spaces : List ℕ) (top : ℕ) (input : Idx α → ℕ) (src : Source) (a : α) (s : σ)
    (m : Memory) : Prop where
  two : 2 ≤ top
  low : ∀ i, input i < top
  wires : OnWires input a m
  ready : (lay.withPort spaces).Ready src (⟨(m.above lay.free).read queryArray⟩, s) m

theorem Layout.holds_port (holds : lay.Holds src s m) :
    (lay.withPort spaces).Holds src (⟨(m.above lay.free).read queryArray⟩, s) m :=
  ⟨funext fun i => congrArg (fun i => (m ⟨lay.free + 1, [], i⟩).getD 0) (Nat.zero_add i).symm, holds⟩

/-- Neither side can touch the solver's input, its constants or its blank spaces. -/
theorem Layout.Hosts.keep (h : lay.Hosts spaces top input src a s m) (same : ∀ p ∉ lay.shared spaces top used, m' p = m p)
    (holds : lay.Holds src s' m') : lay.Hosts spaces top input src a s' m' := by
  have four := lay.four_lt
  have kept (p : Position) (hp : p.space = 4 ∧ p.offset < top ∨ p.space = 2 ∨ lay.free + spaces.sum + 2 ≤ p.space) :
      m' p = m p := by
    refine same p ?_
    rintro ((⟨e, -, le, -⟩ | ⟨z, e, -⟩) | ⟨z, mem, e⟩)
    · omega
    · have := lay.range z; omega
    · have := List.le_sum_of_mem mem; omega
  have wire {i} (lt : i < top) : m'.wire i = m.wire i := congrArg (Option.getD · 0) (kept _ (.inl ⟨rfl, lt⟩))
  exact ⟨h.two, h.low, fun i => (wire (h.low i)).trans (h.wires i),
    fun b => (wire ((ZMod.val_lt b).trans_le h.two)).trans (h.ready.constants b), Layout.holds_port holds,
    fun p hp => (kept p (.inr hp)).trans (h.ready.blank p hp)⟩

/-- A change in one of the attacker's spaces does not concern the solver. -/
theorem Layout.Hosts.guest (h : lay.Hosts spaces top input src a s m) {z : ℕ} (mem : z ∈ spaces)
    (same : ∀ p, p.space ≠ lay.free + z → m' p = m p) :
    (∀ p ∉ lay.shared spaces top used, m' p = m p) ∧ lay.Hosts spaces top input src a s m' := by
  have outside : ∀ p ∉ lay.shared spaces top used, m' p = m p := fun p hp => same p fun e => hp (.inr ⟨z, mem, e⟩)
  have tables : (fun z => m'.space (lay.space z)) = fun z => m.space (lay.space z) := by
    funext z address i
    exact congrArg (Option.getD · 0) (same _ (Nat.lt_add_right _ (lay.range z).2).ne)
  exact ⟨outside, h.keep outside (by rw [Layout.Holds, tables]; exact h.ready.holds.2)⟩

variable {P : Code} {stack : List ℕ} {room line : ℕ}

/-- A routine of the solver does not concern the attacker. -/
theorem Layout.Hosts.routine {γ : Type} [Bits γ] {f : Port × σ → α → Law ((Port × σ) × γ)} {used' room' time stop : ℕ}
    {output : Idx γ → ℕ} (h : lay.Hosts spaces top input src a s m)
    (run : Implements P (lay.withPort spaces) ((lay.withPort spaces).writable top used') room' time line stop input output f)
    (few : used' ≤ used) (fits : stack.length + 1 + room' ≤ room) :
    Leads src P (lay.shared spaces top used) room time (line :: stack) (stop :: stack) m
      (f (⟨(m.above lay.free).read queryArray⟩, s) a) fun y m' =>
        lay.Hosts spaces top input src a y.1.2 m' ∧ m'.above lay.free = m.above lay.free ∧ OnWires output y.2 m' := by
  refine (run src stack _ a m h.ready h.wires).mono (fun p hp => .inl (Layout.withPort_writable few hp)) fits le_rfl ?_
  intro y _ m' same ⟨holds, wires⟩
  have same' : ∀ p ∉ lay.writable top used, m' p = m p := fun p hp => same p fun h => hp (Layout.withPort_writable few h)
  exact ⟨h.keep (fun p hp => same' p fun h => hp (.inl h)) holds.2, Layout.above_same same', wires⟩

/-- Copy `l` wires, from `top` on, into the attacker's array in its address space `z`. -/
def Layout.handOver (lay : Layout σ) (z l top : ℕ) : Instruction Unit :=
  .compute (fun x _ => x) l (.fixed (lay.free + z) 0) (.fixed 4 top) (.fixed 4 top)

theorem Layout.Hosts.handOver (h : lay.Hosts spaces top input src a s m) {z : ℕ} (mem : z ∈ spaces)
    (text : P[line]? = some (lay.handOver z l top)) (fits : stack.length < room) (x : Tape)
    (wires : ∀ i : Fin l, m.wire (top + i) = x i) :
    Leads src P (lay.shared spaces top used) room (max 1 l) (line :: stack) ((line + 1) :: stack) m (.pure ()) fun _ m' =>
      lay.Hosts spaces top input src a s m' ∧ m'.above lay.free = (m.above lay.free).write ⟨z, [], 0⟩ l x ∧
        ∀ i, m'.wire i = m.wire i := by
  have effect (y) : (lay.handOver z l top).effect src.oracles m y = m.write (Position.shift lay.free ⟨z, [], 0⟩) l x := by
    simp only [Layout.handOver, Instruction.effect]
    exact Memory.write_congr (funext wires)
  obtain ⟨same, hosts⟩ := h.guest (used := used) (m' := m.write (Position.shift lay.free ⟨z, [], 0⟩) l x) mem
    fun p hp => ite_eq_right fun h => hp h.1
  exact Leads.step (t := 0) text fits effect same (.pure ⟨hosts, Memory.above_write _,
    congrFun₂ (Memory.space_write (Nat.lt_add_right z lay.four_lt).ne) []⟩)

/-- Release the attacker's spaces, which were blank in `m₀`. -/
theorem Layout.Holds.releaseGuest {m₀ : Memory} {W : Set Position} (holds : lay.Holds src s m)
    (text : At P line ((spaces.map (lay.free + ·)).map .release)) (fits : stack.length < room)
    (blank : ∀ p : Position, p.space ∈ spaces.map (lay.free + ·) → m₀ p = none) (same : ∀ p ∉ W, m p = m₀ p) :
    Leads src P W room spaces.length (line :: stack) ((line + spaces.length) :: stack) m (.pure s) fun s m' =>
      lay.Holds src s m' ∧ ∀ p, p.space ∈ spaces.map (lay.free + ·) → m' p = none := by
  have release := Leads.release (src := src) _ fits blank same text
  rw [List.length_map] at release
  refine release.map (fun _ => s) fun _ _ m' _ cleared => ⟨?_, fun p hp => (cleared p).trans (ite_eq_left hp)⟩
  have tables : (fun z => m'.space (lay.space z)) = fun z => m.space (lay.space z) := by
    funext z address i
    refine congrArg (Option.getD · 0) ((cleared _).trans (ite_eq_right fun mem => ?_))
    exact (List.mem_map.1 mem).elim fun _ h => (Nat.lt_add_right _ (lay.range z).2).ne' h.2
  rw [Layout.Holds, tables]
  exact holds

end ConstantNoise
