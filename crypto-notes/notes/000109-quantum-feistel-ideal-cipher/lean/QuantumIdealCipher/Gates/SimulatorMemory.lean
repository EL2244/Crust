import QuantumIdealCipher.Gates.SimulatorCalls
import QuantumIdealCipher.Gates.Dice

/-! # Enlarging the simulator's memory

The port, the table and the pool last from one call to the next. Before a call, the table and the pool are enlarged, and
a set of blank work registers is added. This takes the place of the paper's map Grow (Definition 14.2). Since a table
keeps its entries in its first cells, new cells are simply appended, each with a die in uniform superposition.

The first state of the memory is the enlargement of nothing (`start_eq`), and so it can be prepared. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Matrix Shared.Quantum Complexity
set_option synthInstance.maxSize 4096

section
variable (net : Network) (s₀ L₀ s L : ℕ) (S : Type) (n : ℕ)

/-- The port, the table and the pool. -/
abbrev Lasting : Type := (net.cipherShape.Request × (net.cipherShape.Port → Word n)) ×
  (Labels net.roundShape s × (Cells net.roundShape s → Word n)) × (Pool L → Bool) × (Pool L → Word n)

/-- The work registers. -/
abbrev Passing : Type := ((Labels net.roundShape s × Marks net s) × S) ×
  (Cells net.roundShape s ⊕ Work net s → Word n) × (Reg net s → Word n)

/-- The dice of the new cells, in the lasting table and in the table for the work. Cell `i` has `i + 1` faces. -/
abbrev newDie (i : {i : Fin s // ¬ i.val < s₀} ⊕ Fin s) : ℕ := i.elim (·.val.val) (·.val)

/-- What is random in an enlargement: the new dice, and the new words of the pool. -/
abbrev New : Type := Dice (newDie s₀ s) × ({i : Fin L // ¬ i.val < L₀} → Word n)

variable {net s₀ L₀ s L S n}

/-- The memory consists of the lasting registers and the work registers. -/
def apart : Own net s L S n ≃ Lasting net s L n × Passing net s S n where
  toFun m :=
    (((m.1.1, fun i => m.2 (.inl i)), (m.1.2.1.1.1, fun k => m.2 (.inr (.inl (.inl k)))), m.1.2.1.2,
        fun p => m.2 (.inr (.inr (.inl p)))),
      (m.1.2.1.1.2, m.1.2.2), fun w => m.2 (.inr (.inl (.inr w))), fun w => m.2 (.inr (.inr (.inr w))))
  invFun p := ((p.1.1.1, ((p.1.2.1.1, p.2.1.1), p.1.2.2.1), p.2.1.2),
    Sum.elim p.1.1.2 (Sum.elim (Sum.elim p.1.2.1.2 p.2.2.1) (Sum.elim p.1.2.2.2 p.2.2.2)))
  left_inv _ := Prod.ext rfl (funext fun i => by rcases i with _ | (_ | _) | _ | _ <;> rfl)
  right_inv _ := rfl

/-! ## Changing the size of the table and the pool -/

namespace Lasting
variable (m : Lasting net s L n)

@[simp] abbrev port : net.cipherShape.Request × (net.cipherShape.Port → Word n) := m.1
@[simp] abbrev tag (i : Fin s) : Option net.roundShape.Tag := m.2.1.1.1 i
@[simp] abbrev die (i : Fin s) : Fin (i + 1) := m.2.1.1.2 i
@[simp] abbrev cell (k : Cells net.roundShape s) : Word n := m.2.1.2 k
@[simp] abbrev flag (p : Pool L) : Bool := m.2.2.1 p
@[simp] abbrev pooled (p : Pool L) : Word n := m.2.2.2 p

theorem ext {m m' : Lasting net s L n} (port : m.port = m'.port) (tag : ∀ i, m.tag i = m'.tag i)
    (die : ∀ i, m.die i = m'.die i) (cell : ∀ k, m.cell k = m'.cell k) (flag : ∀ p, m.flag p = m'.flag p)
    (pooled : ∀ p, m.pooled p = m'.pooled p) : m = m' :=
  Prod.ext port (Prod.ext (Prod.ext (Prod.ext (funext tag) (funext die)) (funext cell))
    (Prod.ext (funext flag) (funext pooled)))

variable (s₀ L₀) in
/-- The cells from `s₀` on and the registers of the pool from `L₀` on have not been used. -/
structure Unused : Prop where
  tag : ∀ i : Fin s, ¬ i.val < s₀ → m.tag i = none
  cell : ∀ k : Cells net.roundShape s, ¬ k.1.val < s₀ → m.cell k = 0
  flag : ∀ p : Pool L, ¬ p.2.val < L₀ → m.flag p = p.1
  pooled : ∀ i : Fin L, ¬ i.val < L₀ → m.pooled (false, i) = 0

end Lasting

/-- Keeps the registers that both sizes have, and gives the others their first values. -/
def resize (m : Lasting net s₀ L₀ n) (new : New s₀ L₀ s L n) : Lasting net s L n :=
  (m.port,
    ((fun i => if h : i.val < s₀ then m.tag ⟨i, h⟩ else none,
      fun i => if h : i.val < s₀ then ⟨(m.die ⟨i, h⟩).val, (m.die ⟨i, h⟩).2⟩
        else ⟨(new.1 (.inl ⟨i, h⟩)).val, (new.1 (.inl ⟨i, h⟩)).2⟩),
      fun k => if h : k.1.val < s₀ then m.cell (⟨k.1, h⟩, k.2) else fun _ => 0),
    fun p => if h : p.2.val < L₀ then m.flag (p.1, ⟨p.2, h⟩) else p.1,
    fun p => if h : p.2.val < L₀ then m.pooled (p.1, ⟨p.2, h⟩) else if p.1 = true then new.2 ⟨p.2, h⟩ else fun _ => 0)

/-- The part of a larger memory that a smaller one has. -/
def shrink (m : Lasting net s L n) : Lasting net s₀ L₀ n := resize m (fun _ => 0, fun _ _ => 0)

/-- The work registers before a call. -/
def blankWork (blank : S) (dice : (i : Fin s) → Fin (i + 1)) : Passing net s S n :=
  ((((fun _ => none, dice), none, fun _ => none, fun _ => false, fun _ => false), blank), fun _ _ => 0, fun _ _ => 0)

/-- The memory for a call, from what the last call has left and what is new. -/
def enlarge (blank : S) (p : Lasting net s₀ L₀ n × New s₀ L₀ s L n) : Own net s L S n :=
  apart.symm (resize p.1 p.2, blankWork blank fun i => ⟨(p.2.1 (.inr i)).val, (p.2.1 (.inr i)).2⟩)

/-- Reads the new dice and words back. -/
def newPart (p : Lasting net s L n × Passing net s S n) : New s₀ L₀ s L n :=
  (fun i => ⟨i.elim (fun i => (p.1.die i.val).val) fun i => (p.2.1.1.1.2 i).val, by cases i <;> exact Fin.isLt _⟩,
    fun i => p.1.pooled (true, i.val))

/-- A blank port, an empty table and an untouched pool, with zeros for the dice and the fresh words. -/
def nothing (net : Network) (s L n : ℕ) : Lasting net s L n :=
  (((false, default), fun _ _ => 0), ((fun _ => none, fun _ => 0), fun _ _ => 0), fun p => p.1, fun _ _ => 0)

section Larger
variable (hs : s₀ ≤ s) (hL : L₀ ≤ L)
include hs hL

theorem shrink_resize (m : Lasting net s₀ L₀ n) (new : New s₀ L₀ s L n) : shrink (resize m new) = m := by
  have cells (i : Fin s₀) := i.2.trans_le hs
  have pool (i : Fin L₀) := i.2.trans_le hL
  apply Lasting.ext <;> simp [shrink, resize, cells, pool]

theorem shrink_shrink {s' L' : ℕ} (m : Lasting net s' L' n) :
    (shrink (shrink m : Lasting net s L n) : Lasting net s₀ L₀ n) = shrink m := by
  have cells (i : Fin s₀) := i.2.trans_le hs
  have pool (i : Fin L₀) := i.2.trans_le hL
  apply Lasting.ext <;> simp [shrink, resize, cells, pool]

/-- The unused registers are those up to an intermediate size, and those beyond it. -/
theorem unused_iff {s' L' : ℕ} (hs' : s ≤ s') (hL' : L ≤ L') (m : Lasting net s' L' n) :
    m.Unused s₀ L₀ ↔ (shrink m : Lasting net s L n).Unused s₀ L₀ ∧ m.Unused s L := by
  have cells (i : Fin s) := i.2.trans_le hs'
  have pool (i : Fin L) := i.2.trans_le hL'
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨inner, outer⟩ => ?_⟩
  · exact
    { tag i hi := (dite_eq_left (cells i)).trans (h.tag _ hi)
      cell k hk := (dite_eq_left (cells k.1)).trans (h.cell _ hk)
      flag p hp := (dite_eq_left (pool p.2)).trans (h.flag _ hp)
      pooled i hi := (dite_eq_left (pool i)).trans (h.pooled _ hi) }
  · exact
    { tag i _ := h.tag i (by omega)
      cell k _ := h.cell k (by omega)
      flag p _ := h.flag p (by omega)
      pooled i _ := h.pooled i (by omega) }
  · exact
    { tag i hi := if lt : i.val < s then (dite_eq_left i.2).symm.trans (inner.tag ⟨i, lt⟩ hi) else outer.tag i lt
      cell k hk :=
        if lt : k.1.val < s then (dite_eq_left k.1.2).symm.trans (inner.cell (⟨k.1, lt⟩, k.2) hk) else outer.cell k lt
      flag p hp :=
        if lt : p.2.val < L then (dite_eq_left p.2.2).symm.trans (inner.flag (p.1, ⟨p.2, lt⟩) hp) else outer.flag p lt
      pooled i hi := if lt : i.val < L then (dite_eq_left i.2).symm.trans (inner.pooled ⟨i, lt⟩ hi) else outer.pooled i lt }

theorem undo_enlarge (blank : S) (p : Lasting net s₀ L₀ n × New s₀ L₀ s L n) :
    (shrink (apart (enlarge blank p)).1, newPart (apart (enlarge blank p))) = p := by
  rw [enlarge, Equiv.apply_symm_apply]
  refine Prod.ext (shrink_resize hs hL ..) (Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => dite_eq_right i.2))
  rcases i with i | i
  exacts [congrArg Fin.val (dite_eq_right i.2), rfl]

/-- The enlargements of `m` are the memories that contain `m` and are otherwise unused. -/
theorem exists_enlarge_iff (blank : S) (m : Lasting net s₀ L₀ n) (a : Own net s L S n) :
    (∃ new, enlarge blank (m, new) = a) ↔
      shrink (apart a).1 = m ∧ (apart a).1.Unused s₀ L₀ ∧ ∃ dice, blankWork blank dice = (apart a).2 := by
  simp only [enlarge, Equiv.symm_apply_eq]
  generalize apart a = p
  constructor
  · rintro ⟨new, rfl⟩
    refine ⟨shrink_resize hs hL .., ?_, _, rfl⟩
    constructor <;> exact fun _ new => dite_eq_right new
  obtain ⟨m', work⟩ := p
  rintro ⟨rfl, unused, dice, rfl⟩
  refine ⟨newPart (m', blankWork blank dice), Prod.ext (Lasting.ext rfl ?_ ?_ ?_ ?_ ?_) rfl⟩
  · exact fun i => dite_eq_iff'.2 ⟨fun _ => dite_eq_left i.2, fun new => (unused.tag i new).symm⟩
  · exact fun i => dite_eq_iff'.2 ⟨fun _ => dite_eq_left i.2, fun _ => rfl⟩
  · exact fun k => dite_eq_iff'.2 ⟨fun _ => dite_eq_left k.1.2, fun new => (unused.cell k new).symm⟩
  · exact fun p => dite_eq_iff'.2 ⟨fun _ => dite_eq_left p.2.2, fun new => (unused.flag p new).symm⟩
  · refine fun (upper, i) => dite_eq_iff'.2 ⟨fun _ => dite_eq_left i.2, fun new => ?_⟩
    cases upper
    exacts [(unused.pooled i new).symm, rfl]

end Larger

/-! ## The first state -/

theorem _root_.QuantumIdealCipher.Pool.nonneg_position (p : Pool L) : 0 ≤ p.position ↔ p.1 = true := by
  obtain ⟨_ | _, i⟩ := p <;> simp only [Pool.position, Bool.false_eq_true, ite_true, ite_false, iff_true, iff_false]
  all_goals omega

/-- The port is blank, the table is empty, and the pool has height zero. -/
structure Lasting.Initial (m : Lasting net s L n) : Prop where
  request : m.port.1 = default
  port : ∀ i, m.port.2 i = 0
  tag : ∀ i, m.tag i = none
  cell : ∀ k, m.cell k = 0
  flag : m.flag = Pool.flags L 0
  pooled : ∀ p : Pool L, ¬ 0 ≤ p.position → m.pooled p = 0

theorem Lasting.initial_iff (hs : s₀ = 0) (hL : L₀ = 0) (m : Lasting net s L n) :
    m.Initial ↔ shrink m = nothing net s₀ L₀ n ∧ m.Unused s₀ L₀ := by
  subst hs hL
  have flags : Pool.flags L 0 = Prod.fst := funext fun p => by simp [Pool.flags, Pool.nonneg_position]
  have any {i : ℕ} := Nat.not_lt_zero i
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨blank, unused⟩ => ?_⟩
  · exact Lasting.ext (Prod.ext h.request (funext h.port)) (·.elim0) (·.elim0) (·.1.elim0) (·.2.elim0) (·.2.elim0)
  · exact
    { tag i _ := h.tag i
      cell k _ := h.cell k
      flag p _ := congrFun (h.flag.trans flags) p
      pooled i _ := h.pooled _ (by simp [Pool.nonneg_position]) }
  · exact
    { request := congrArg (·.port.1) blank
      port i := congrArg (·.port.2 i) blank
      tag i := unused.tag i any
      cell k := unused.cell k any
      flag := flags ▸ funext fun p => unused.flag p any
      pooled
        | (false, i), _ => unused.pooled i any
        | (true, i), lower => absurd ((Pool.nonneg_position _).2 rfl) lower }

/-- **The first state of the memory is the enlargement of nothing.** -/
theorem start_eq [Fintype S] [DecidableEq S] (blank : S) : (storage net s L blank).start n =
    basisMap (fun new => enlarge blank (nothing net 0 0 n, new)) *ᵥ uniformKet (New 0 0 s L n) := by
  have injective : Function.Injective fun new : New 0 0 s L n => enlarge blank (nothing net 0 0 n, new) :=
    Function.LeftInverse.injective (g := fun a => newPart (apart a))
      fun _ => congrArg Prod.snd (undo_enlarge s.zero_le L.zero_le blank _)
  rw [← evenOver_range injective]
  refine congrArg evenOver (funext fun a => propext ?_)
  rw [exists_enlarge_iff s.zero_le L.zero_le, ← and_assoc, ← Lasting.initial_iff rfl rfl]
  constructor
  · rintro ⟨⟨request, tags, flags, dice, idle⟩, zero⟩
    exact ⟨⟨request, fun _ => zero _ id, tags, fun _ => zero _ id, flags, fun _ lower => zero _ lower⟩, dice,
      Prod.ext idle (Prod.ext (funext fun _ => (zero _ id).symm) (funext fun _ => (zero _ id).symm))⟩
  · rintro ⟨initial, dice, work⟩
    refine ⟨⟨initial.request, initial.tag, initial.flag, dice, congrArg Prod.fst work⟩, ?_⟩
    rintro (i | (k | w) | p | w) notFresh
    exacts [initial.port i, initial.cell k, (congrArg (·.2.1 w) work).symm, initial.pooled p notFresh,
      (congrArg (·.2.2 w) work).symm]

end

/-! ## In polynomial time -/

variable {α : Type} {e : α → Complexity.Tree} {net : α → Network} [∀ a, Coded (net a).Key] {s₀ L₀ s L n k : α → ℕ}
  {S F : α → Type} [∀ a, Coded (S a)] {O : ∀ a, F a → QGate} {blank : ∀ a, S a} (hnet : PNetwork e net)
  (hs₀ : PTime e s₀) (hL₀ : PTime e L₀) (hs : PTime e s) (hL : PTime e L) (hn : PTime e n)

include hs₀ hL₀ hs hL hn in
theorem prepared_new (hk : PTime e k) : Prepared e O (fun a => uniformKet (New (s₀ a) (L₀ a) (s a) (L a) (n a))) k :=
  .dice_and_words (by ptime) (by unfold newDie; ptime) (by ptime) hn hk

include hs₀ hL₀ hs hL hn in
theorem stored_new : Stored e fun a => New (s₀ a) (L₀ a) (s a) (L a) (n a) := by
  have faces : PTime e fun a => newDie (s₀ a) (s a) := by
    unfold newDie
    ptime
  ptime

include hnet hs

include hn in
theorem stored_passing (hS : Stored e S) : Stored e fun a => Passing (net a) (s a) (S a) (n a) := by ptime

include hL

@[ptime] theorem ptime_apart {m : ∀ a, Own (net a) (s a) (L a) (S a) (n a)} (hm : PTime e m) :
    PTime e fun a => apart (m a) := by
  dsimp only [apart, DFunLike.coe, EquivLike.coe]
  ptime

theorem embeds_apart :
    PEmbedding e fun a => (apart (net := net a) (s := s a) (L := L a) (S := S a) (n := n a)).symm := by
  refine .of_inverse (fun _ => apart) (fun _ _ => rfl) ?_
  dsimp only [apart, Equiv.symm, DFunLike.coe, EquivLike.coe]
  ptime

include hn

theorem stored_lasting : Stored e fun a => Lasting (net a) (s a) (L a) (n a) := by ptime

@[ptime] theorem ptime_nothing : PTime e fun a => nothing (net a) (s a) (L a) (n a) := by
  unfold nothing
  ptime

include hs₀ hL₀ in
@[ptime] theorem ptime_resize {m : ∀ a, Lasting (net a) (s₀ a) (L₀ a) (n a)}
    {new : ∀ a, New (s₀ a) (L₀ a) (s a) (L a) (n a)} (hm : PTime e m) (hnew : PTime e new) :
    PTime e fun a => resize (m a) (new a) := by
  unfold resize Lasting.port Lasting.tag Lasting.die Lasting.cell Lasting.flag Lasting.pooled
  ptime
  · exact PTime.subtypeMk (p := fun (a : {a : Σ a, Fin (s a) // _}) (i : Fin (s a.1.1)) => ¬ i.val < s₀ a.1.1)
      (by ptime)
  · exact PTime.subtypeMk (p := fun (a : {a : Σ a, Pool (L a) // _}) (i : Fin (L a.1.1)) => ¬ i.val < L₀ a.1.1)
      (by ptime)

include hs₀ hL₀ in
theorem embeds_enlarge (hblank : PTime e blank) (cells : ∀ a, s₀ a ≤ s a) (pool : ∀ a, L₀ a ≤ L a) :
    PEmbedding e fun a (p : Lasting (net a) (s₀ a) (L₀ a) (n a) × New (s₀ a) (L₀ a) (s a) (L a) (n a)) =>
      enlarge (blank a) p := by
  have assembles := (embeds_apart (S := S) (n := n) hnet hs hL).computed
  refine .of_inverse (fun _ m => (shrink (apart m).1, newPart (apart m))) (fun a => undo_enlarge (cells a) (pool a) _)
    ?_ ?_
  · unfold enlarge blankWork
    ptime
  · unfold shrink newPart Lasting.die Lasting.pooled
    ptime

/-- The first state of the memory can be prepared with an exponentially small error. -/
theorem prepared_start [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] (hS : Stored e S) (hblank : PTime e blank)
    (hk : PTime e k) : Prepared e O (fun a => (storage (net a) (s a) (L a) (blank a)).start (n a)) k := by
  have fromNothing : PEmbedding e fun a (new : New 0 0 (s a) (L a) (n a)) => (nothing (net a) 0 0 (n a), new) :=
    .of_inverse (fun _ p => p.2) fun _ _ => rfl
  have enlarges :=
    embeds_enlarge hnet (.const 0) (.const 0) hs hL hn hblank (fun _ => Nat.zero_le _) fun _ => Nat.zero_le _
  simp only [start_eq]
  exact (prepared_new (.const 0) (.const 0) hs hL hn hk).map (fromNothing.trans enlarges) (stored_own hnet hs hL hS hn)

end QuantumIdealCipher.Sim
