import ShannonKEM.Quantum.Programs.Embedding
import ShannonKEM.Quantum.Simulation.Knowledge
/-!
# From counts of gates to steps of a program

Give every function of the situation a wire of its own. A step then only ever writes the right value
on a wire, so nothing that is known is lost.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {Ω W V Q Q' ι κ : Type}

/-- Classical steps of the solver. -/
abbrev Steps (W : Type) : Type := List (Step solverQueries.toInterface W)

def Steps.run (l : Steps W) (R : RandomFunction) (s : State W) : State W :=
  l.foldl (Step.run fun _ => R) s

def Steps.cost (l : Steps W) : ℕ := (l.map Step.cost).sum

theorem Steps.run_append (l l' : Steps W) (R s) : Steps.run (l ++ l') R s = l'.run R (l.run R s) :=
  List.foldl_append

theorem Steps.cost_append (l l' : Steps W) : Steps.cost (l ++ l') = l.cost + l'.cost := by
  simp [Steps.cost]

theorem write_at (s : State W) {w : ι → W} (distinct : Injective w) (x : Bits ι) (i : ι) :
    (s.write w x).wires (w i) = x i := distinct.extend_apply x s.wires i

theorem write_elsewhere (s : State W) (w : ι → W) (x : Bits ι) {a : W} (h : ∀ i, w i ≠ a) :
    (s.write w x).wires a = s.wires a := extend_outside x s.wires h

/-- Copy wires or constants to other wires, with one gate each. -/
theorem exists_copy [Fintype ι] (source : ι → W ⊕ Bit) (target : ι → W)
    (apart : ∀ i j, source i ≠ inl (target j)) : ∃ l : Steps W, l.cost ≤ Fintype.card ι ∧
      ∀ R s, l.run R s = s.write target fun i => (s.wires ⧺ id) (source i) := by
  have some (t : Finset ι) : ∃ l : Steps W, l.cost ≤ t.card ∧ ∀ R s, l.run R s =
      ⟨fun w => if ∃ i ∈ t, target i = w then
        extend target (fun i => (s.wires ⧺ id) (source i)) s.wires w else s.wires w, s.memory⟩ := by
    induction t using Finset.induction_on with
    | empty => exact ⟨[], le_rfl, fun _ s => by simp [Steps.run]⟩
    | insert i t new ih =>
      obtain ⟨l, cost, spec⟩ := ih
      obtain ⟨j, hj⟩ : ∃ j, ∀ (x : Bits ι) z, extend target x z (target i) = x j :=
        have used : ∃ j, target j = target i := ⟨i, rfl⟩
        ⟨Classical.choose used, fun _ _ => by rw [extend_def, dite_eq_left used]⟩
      obtain ⟨step, one, writes⟩ : ∃ step : Steps W, step.cost = 1 ∧ ∀ R s,
          step.run R s = s.write (fun _ : Unit => target i) fun _ => (s.wires ⧺ id) (source j) := by
        rcases source j with w | b
        exacts [⟨[.gate (fun a _ => a) w w (target i)], rfl, fun _ _ => rfl⟩,
          ⟨[.gate (fun _ _ => b) (target i) (target i) (target i)], rfl, fun _ _ => rfl⟩]
      refine ⟨l ++ step, by rw [Steps.cost_append, Finset.card_insert_of_notMem new]; omega,
        fun R s => ?_⟩
      rw [Steps.run_append, writes, spec]
      refine congrArg (State.mk · _) (funext fun w => ?_)
      by_cases here : target i = w
      · subst here
        rw [ite_eq_left ⟨i, by simp, rfl⟩, hj]
        refine (Injective.extend_apply (f := fun _ : Unit => target i) (fun _ _ _ => rfl) _ _ ()).trans ?_
        rcases h : source j with w | b
        exacts [ite_eq_right fun ⟨k, _, hk⟩ => apart j k (hk ▸ h), rfl]
      · rw [extend_outside _ _ fun _ => here]
        exact if_congr (by simp [here]) rfl rfl
  obtain ⟨l, cost, spec⟩ := some Finset.univ
  refine ⟨l, cost, fun R s => (spec R s).trans (congrArg (State.mk · _) (funext fun w => ?_))⟩
  split_ifs with h
  exacts [rfl, (extend_outside _ _ fun i hi => h ⟨i, Finset.mem_univ _, hi⟩).symm]

/-- A wire for each function of the situation, and a buffer for the answers of the random function. -/
abbrev Scratch (Ω : Type) : Type := (Ω → Bit) ⊕ Fin 1088

/-- Where the solver keeps what it knows, apart from the place of the program that it runs. -/
structure Layout (Ω V W Q Q' : Type) where
  program : Placement V W Q Q'
  wire : Scratch Ω ↪ W
  memory : Item Ω ↪ List ℕ
  wire_apart : ∀ a b, wire a ≠ program.wire b
  memory_apart : ∀ a b, memory a ≠ program.memory b

namespace Layout
variable (A : Layout Ω V W Q Q') (ω : Ω)

/-- The item is in its place. -/
def Has (s : State W) : Item Ω → Prop
  | .bit g => s.wires (A.wire (inl g)) = g ω
  | .table a b T => ∀ x (o : Fin b), (s.memory (A.memory (.table a b T), List.ofFn x)).getD o 0 = T ω x o

def Holds (K : Set (Item Ω)) (s : State W) : Prop := ∀ i ∈ K, A.Has ω s i

/-- A computation has destroyed nothing that was known, and has left the program alone. -/
structure Learns (s s' : State W) : Prop where
  memory : s'.memory = s.memory
  program : A.program.pull s' = A.program.pull s
  holds : ∀ {K}, A.Holds ω K s → A.Holds ω K s'

variable {A ω} {s s' s'' : State W}

theorem Learns.trans (h : A.Learns ω s s') (h' : A.Learns ω s' s'') : A.Learns ω s s'' :=
  ⟨h'.memory.trans h.memory, h'.program.trans h.program, fun before => h'.holds (h.holds before)⟩

theorem pull_write_wire (w : ι → Scratch Ω) (x : Bits ι) :
    A.program.pull (s.write (fun i => A.wire (w i)) x) = A.program.pull s :=
  congrArg (State.mk · _) (funext fun b => write_elsewhere s _ x fun i => A.wire_apart (w i) b)

theorem Holds.write {K} (h : A.Holds ω K s) (w : ι → W) (x : Bits ι) (other : ∀ i g, w i ≠ A.wire (inl g)) :
    A.Holds ω K (s.write w x)
  | .bit g, known => (write_elsewhere s w x (other · g)).trans (h _ known)
  | .table .., known => h _ known

theorem learns_write (v : Ω → Bits ι) (h : s' = s.write (fun i => A.wire (inl fun ω => v ω i)) (v ω)) :
    A.Learns ω s s' ∧ A.Holds ω (bitsOf v) s' := by
  subst h
  have written (g) (used : ∃ i, A.wire (inl fun ω => v ω i) = A.wire (inl g)) :
      extend (fun i => A.wire (inl fun ω => v ω i)) (v ω) s.wires (A.wire (inl g)) = g ω := by
    rw [extend_def, dite_eq_left used]
    exact congrFun (inl.inj (A.wire.injective used.choose_spec)) ω
  refine ⟨⟨rfl, pull_write_wire _ _, fun before i known => ?_⟩, ?_⟩
  · cases i with
    | table => exact before _ known
    | bit g =>
      by_cases used : ∃ i, A.wire (inl fun ω => v ω i) = A.wire (inl g)
      exacts [written g used, (write_elsewhere s _ _ fun i h => used ⟨i, h⟩).trans (before _ known)]
  · rintro _ ⟨i, rfl⟩
    exact written _ ⟨i, rfl⟩

end Layout

open Layout
variable {R : Ω → RandomFunction} {K T : Set (Item Ω)} {n : ℕ}

theorem Derives.steps (h : Derives R n K T) (A : Layout Ω V W Q Q') : ∃ l : Steps W, l.cost ≤ n ∧
    ∀ ω s, A.Holds ω K s → A.Learns ω s (l.run (R ω) s) ∧ A.Holds ω T (l.run (R ω) s) := by
  induction h with
  | none => exact ⟨[], le_rfl, fun _ _ h => ⟨⟨rfl, rfl, id⟩, h⟩⟩
  | const b =>
    let w := A.wire (inl fun _ => b)
    exact ⟨[.gate (fun _ _ => b) w w w], le_rfl, fun _ _ _ => learns_write _ rfl⟩
  | gate op x =>
    refine ⟨[.gate op (A.wire (inl (x · true))) (A.wire (inl (x · false)))
      (A.wire (inl fun ω => op (x ω true) (x ω false)))], le_rfl, fun ω s h => learns_write _ ?_⟩
    exact congrArg (s.write _) (funext fun _ => congrArg₂ op (h _ ⟨true, rfl⟩) (h _ ⟨false, rfl⟩))
  | query x =>
    let buffer : Fin 1088 ↪ W := Embedding.inr.trans A.wire
    have other (i g) : buffer i ≠ A.wire (inl g) := fun h => inr_ne_inl (A.wire.injective h)
    obtain ⟨l, cost, copies⟩ := exists_copy (fun i => inl (buffer i))
      (fun i => A.wire (inl fun ω => R ω (x ω) i)) fun _ _ h => other _ _ (inl.inj h)
    refine ⟨.ask () (fun i => A.wire (inl (x · i))) buffer :: l, ?_, fun ω s h => ?_⟩
    · rw [Fintype.card_fin] at cost
      show 150562 + l.cost ≤ _
      omega
    have asked : A.Learns ω s (s.write buffer (R ω fun i => s.wires (A.wire (inl (x · i))))) :=
      ⟨rfl, pull_write_wire inr _, fun before => before.write buffer _ other⟩
    refine (learns_write (fun ω => R ω (x ω)) ((copies _ _).trans ?_)).imp_left asked.trans
    exact congrArg (State.write _ _) (funext fun i => (write_at s buffer.injective _ i).trans
      (congrArg (R ω · i) (funext fun j => h _ ⟨j, rfl⟩)))
  | load T x =>
    refine ⟨[.load (A.memory (.table _ _ T)) (List.ofFn fun i => A.wire (inl (x · i)))
      fun o => A.wire (inl fun ω => T ω (x ω) o)], by simp [Steps.cost, Step.cost],
      fun ω s h => learns_write _ (congrArg (s.write _) (funext fun o => ?_))⟩
    rw [List.map_ofFn, show s.wires ∘ (fun i => A.wire (inl (x · i))) = x ω from
      funext fun i => h _ (.inr ⟨i, rfl⟩)]
    exact h _ (.inl rfl) (x ω) o
  | trans _ _ first second =>
    obtain ⟨l, cost, spec⟩ := first
    obtain ⟨l', cost', spec'⟩ := second
    refine ⟨l ++ l', by rw [Steps.cost_append]; omega, fun ω s h => ?_⟩
    rw [Steps.run_append]
    exact (spec' ω _ (spec ω s h).2).imp_left (spec ω s h).1.trans
  | mono _ le before after ih =>
    obtain ⟨l, cost, spec⟩ := ih
    refine ⟨l, cost.trans le, fun ω s h => ?_⟩
    obtain ⟨learns, holds⟩ := spec ω s fun g hg => h g (before hg)
    exact ⟨learns, fun g hg => (after hg).elim (learns.holds h g) (holds g)⟩

/-- Write a known string on some wires of the program. -/
theorem Known.deliver [Fintype κ] {v : Ω → Bits κ} (h : Known R K n v) (A : Layout Ω V W Q Q')
    (output : κ → V) : ∃ l : Steps W, l.cost ≤ n + Fintype.card κ ∧ ∀ ω s, A.Holds ω K s →
      A.Holds ω K (l.run (R ω) s) ∧
      A.program.pull (l.run (R ω) s) = (A.program.pull s).write output (v ω) := by
  obtain ⟨l, cost, computes⟩ := Derives.steps h A
  obtain ⟨l', cost', writes⟩ := exists_copy (fun k => inl (A.wire (inl (v · k))))
    (A.program.wire ∘ output) fun _ _ h => A.wire_apart _ _ (inl.inj h)
  refine ⟨l ++ l', by rw [Steps.cost_append]; omega, fun ω s before => ?_⟩
  obtain ⟨learns, holds⟩ := computes ω s before
  rw [Steps.run_append, writes, A.program.pull_write, learns.program]
  exact ⟨(learns.holds before).write _ _ fun _ _ => (A.wire_apart _ _).symm,
    congrArg (State.write _ output) (funext fun k => holds _ ⟨k, rfl⟩)⟩

/-- Read a string from other wires. -/
theorem Layout.exists_read [Fintype ι] (A : Layout Ω V W Q Q') (u : Ω → Bits ι) (input : ι → W)
    (apart : ∀ a i, A.wire a ≠ input i) : ∃ l : Steps W, l.cost ≤ Fintype.card ι ∧
      ∀ R ω s, s.wires ∘ input = u ω → A.Learns ω s (l.run R s) ∧ A.Holds ω (bitsOf u) (l.run R s) :=
  (exists_copy (fun i => inl (input i)) (fun i => A.wire (inl (u · i)))
    fun _ _ h => apart _ _ (inl.inj h).symm).imp fun _ h =>
    ⟨h.1, fun R _ s given => learns_write u ((h.2 R s).trans (congrArg (s.write _) given))⟩

/-- **A subroutine** reads `u` from some wires of the program, and writes `v` on others. -/
theorem Known.subroutine [Fintype ι] [Fintype κ] {u : Ω → Bits ι} {v : Ω → Bits κ}
    (h : Known R (K ∪ bitsOf u) n v) (A : Layout Ω V W Q Q') (input : ι → V) (output : κ → V) :
    ∃ l : Steps W, l.cost ≤ Fintype.card ι + n + Fintype.card κ ∧
      ∀ ω s, A.Holds ω K s → (A.program.pull s).wires ∘ input = u ω → A.Holds ω K (l.run (R ω) s) ∧
        A.program.pull (l.run (R ω) s) = (A.program.pull s).write output (v ω) := by
  obtain ⟨l, cost, reads⟩ := A.exists_read u (A.program.wire ∘ input) fun _ _ => A.wire_apart _ _
  obtain ⟨l', cost', delivers⟩ := h.deliver A output
  refine ⟨l ++ l', by rw [Steps.cost_append]; omega, fun ω s before given => ?_⟩
  obtain ⟨learns, holds⟩ := reads (R ω) ω s given
  obtain ⟨after, written⟩ := delivers ω _ fun i hi => hi.elim (learns.holds before i) (holds i)
  rw [Steps.run_append, written, learns.program]
  exact ⟨fun i hi => after i (.inl hi), rfl⟩

end ShannonKEM.KEM.Simulation
