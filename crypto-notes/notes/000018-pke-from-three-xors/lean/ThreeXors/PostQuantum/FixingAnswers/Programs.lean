import ThreeXors.PostQuantum.FixingAnswers.Counting
import Shared.Cryptography.ExtraGates.Rules

/-! # Circuits whose gates are looked up in a table

To draw the gates at random, we must separate a circuit from the functions that its extra gates compute. So the gates
get names, and a table holds the answer of every gate to every input. A circuit then becomes a *program*, which reads
the table at most s times. There are few programs, and they do not depend on the table. -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity Cryptography
variable {N : Type} (arity : N → ℕ)

/-- A query consists of the name of a gate and an input to it. A table maps queries to bits. -/
abbrev Query : Type := Σ ν : N, Str (arity ν)

/-- An instruction sees the input and a memory of s bits. It queries one named gate, and then updates the memory. -/
structure Instruction (X : Type) [Bits X] (s : ℕ) : Type where
  /-- The gate that is queried. -/
  name : N
  /-- Computes the input to that gate. -/
  ask : SmallMap (X × Str s) (Str (arity name)) s
  /-- Computes the new memory, given the answer. -/
  next : SmallMap ((X × Str s) × F2) (Str s) s

/-- A program of size s. -/
structure Program (X Y : Type) [Bits X] [Bits Y] (s : ℕ) : Type where
  steps : List (Instruction arity X s)
  short : steps.length ≤ s
  /-- Computes the output from the input and the final memory. -/
  output : SmallMap (X × Str s) Y s

variable {arity} {X Y : Type} [Bits X] [Bits Y] {s : ℕ}

/-- The entry of the table that the instruction reads, for the input x and the memory m. -/
def Instruction.query (i : Instruction arity X s) (x : X) (m : Str s) : Query arity := ⟨i.name, i.ask.1 (x, m)⟩

/-- The memory after running the instructions with the table τ and the input x. -/
def execute (τ : Query arity → F2) (x : X) (steps : List (Instruction arity X s)) (m : Str s) : Str s :=
  steps.foldl (fun m i => i.next.1 ((x, m), τ (i.query x m))) m

/-- The output of the program with the table τ. The memory starts at zero. -/
def Program.eval (P : Program arity X Y s) (τ : Query arity → F2) (x : X) : Y := P.output.1 (x, execute τ x P.steps 0)

/-! ## There are few programs -/

/-- A form of Lemma 30.8(b): if a name takes b bits, then a program of size s takes O(s b + s³) bits. -/
theorem few_programs [Faithful Y] {b : ℕ} (names : Few N b) (narrow : ∀ ν, arity ν ≤ s) (pos : 0 < s) (hX : len X ≤ s)
    (hY : len Y ≤ s) : Few (Program arity X Y s) (s * (b + 44 * s ^ 2 + 1) + 22 * s ^ 2) := by
  have state : len (X × Str s) = len X + s := by simp
  have ask (ν : N) : Few (SmallMap (X × Str s) (Str (arity ν)) s) (22 * s ^ 2) :=
    few_smallMaps (by omega) (by simpa using narrow ν)
  have next : Few (SmallMap ((X × Str s) × F2) (Str s) s) (22 * s ^ 2) :=
    few_smallMaps (by rw [len_prod, len_F2]; omega) (by simp)
  have output : Few (SmallMap (X × Str s) Y s) (22 * s ^ 2) := few_smallMaps (by omega) hY
  have instructions : Few (Instruction arity X s) (b + 44 * s ^ 2) := by
    refine ((names.sigma fun ν => (ask ν).prod next).mono (by omega)).of_injective (fun i => ⟨i.name, i.ask, i.next⟩) ?_
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ same
    cases same
    rfl
  refine ((instructions.lists s).prod output).of_injective (fun P => (⟨P.steps, P.short⟩, P.output)) ?_
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ same
  cases same
  rfl

/-! ## Every circuit is a program

Gate number j becomes an instruction that writes its value to bit j of the memory. An ordinary gate makes an idle
query. -/

/-- Every gate of G that costs at most s has a positive cost, and can be looked up in the table τ. -/
def Tabulates (τ : Query arity → F2) (G : GateSet) (s : ℕ) : Prop :=
  ∀ w k g, G w k g → w + k ≤ s → 0 < w + k ∧ ∃ (ν : N) (f : Str k → Str (arity ν)), IsProj f ∧ ∀ y, g y = τ ⟨ν, f y⟩

/-- After these steps, the wire u is an input, a constant, or one of the bits of memory that they have written. -/
def Stores (τ : Query arity → F2) (steps : List (Instruction arity X s)) (u : X → F2) : Prop :=
  ∃ v : X × Str s → F2, IsProj v ∧
    ∀ x (m : Str s), (∀ j : Fin s, j.1 < steps.length → m j = execute τ x steps 0 j) → v (x, m) = u x

variable {τ : Query arity → F2} {G : GateSet}

/-- One more instruction stores one more wire. -/
theorem exists_longer_steps {steps : List (Instruction arity X s)} {S : Set (X → F2)}
    (stored : ∀ u ∈ S, Stores τ steps u) (room : steps.length < s) (ν : N) {ask : X × Str s → Str (arity ν)}
    (hask : HasCirc ask s) {value : (X × Str s) × F2 → F2} (hvalue : HasCirc value s) (new : X → F2)
    (computes : ∀ x, value ((x, execute τ x steps 0), τ ⟨ν, ask (x, execute τ x steps 0)⟩) = new x) :
    ∃ longer : List (Instruction arity X s), longer.length = steps.length + 1 ∧
      ∀ u ∈ insert new S, Stores τ longer u := by
  -- The new instruction writes its value to the first free bit of the memory, and leaves the others alone.
  let target : Fin s := ⟨steps.length, room⟩
  have write : IsProj fun q : ((X × Str s) × F2) × F2 => Function.update q.1.1.2 target q.2 := by fun_prop
  let i : Instruction arity X s :=
    ⟨ν, ⟨ask, hask⟩, ⟨fun q => Function.update q.1.2 target (value q), hvalue.share (write.hasCirc (s := 0))⟩⟩
  have after (x : X) : execute τ x (steps ++ [i]) 0 = Function.update (execute τ x steps 0) target (new x) := by
    rw [← computes]
    exact List.foldl_append
  have length : (steps ++ [i]).length = steps.length + 1 := List.length_append
  refine ⟨steps ++ [i], length, ?_⟩
  rintro u (rfl | old)
  · refine ⟨fun z => z.2 target, by fun_prop, fun x m agree => ?_⟩
    exact (agree target (length ▸ Nat.lt_succ_self _)).trans (by rw [after, Function.update_self])
  · obtain ⟨v, proj, reads⟩ := stored u old
    refine ⟨v, proj, fun x m agree => reads x m fun j earlier => ?_⟩
    rw [agree j (by omega), after, Function.update_of_ne fun same => earlier.ne (congrArg Fin.val same)]

/-- The wires of a circuit of cost n are stored by at most n instructions, one for each gate. -/
theorem exists_steps [Nonempty N] (table : Tabulates τ G s) {n : ℕ} {S : Set (X → F2)}
    (circuit : AddGatesWith G (inputs X) n S) (cost : n ≤ s) :
    ∃ steps : List (Instruction arity X s), steps.length ≤ n ∧ ∀ u ∈ S, Stores τ steps u := by
  induction circuit with
  | start =>
    refine ⟨[], le_rfl, fun u input => ⟨fun z => u z.1, ?_, fun _ _ _ => rfl⟩⟩
    exact IsProj.comp (g := u) (fun _ => input) IsProj.id.fst
  | @gate n S a b op _ ha hb ih =>
    obtain ⟨steps, short, stored⟩ := ih (by omega)
    -- An ordinary gate is computed from two stored wires, and ignores the answer to its query.
    obtain ⟨va, pa, ra⟩ := stored a ha
    obtain ⟨vb, pb, rb⟩ := stored b hb
    have value : HasCirc (fun q : (X × Str s) × F2 => op (va q.1) (vb q.1)) s :=
      (IsProj.op op (pa.comp IsProj.id.fst) (pb.comp IsProj.id.fst)).mono (by omega)
    obtain ⟨longer, length, all⟩ := exists_longer_steps stored (by omega) (Classical.arbitrary N)
      (IsProj.const 0).hasCirc value (fun x => op (a x) (b x))
      fun x => congrArg₂ op (ra x _ fun _ _ => rfl) (rb x _ fun _ _ => rfl)
    exact ⟨longer, by omega, all⟩
  | @extra n S w k g a neg _ hg ha ih =>
    obtain ⟨steps, short, stored⟩ := ih (by omega)
    -- An extra gate is looked up at its stored wires, some of them negated.
    obtain ⟨pos, ν, f, proj, looksUp⟩ := table w k g hg (by omega)
    choose v pv rv using fun i => stored (a i) (ha i)
    have wires : HasCirc (fun (z : X × Str s) (i : Fin k) => v i z + neg i) s :=
      (HasCirc.pi_const fun i => IsProj.op (· + ·) (pv i) (IsProj.const (neg i))).mono (by rw [Fintype.card_fin]; omega)
    obtain ⟨longer, length, all⟩ := exists_longer_steps stored (by omega) ν (proj.comp_circ wires) IsProj.id.snd.hasCirc
      (fun x => g fun i => a i x + neg i) fun x =>
        (looksUp _).symm.trans (congrArg g (funext fun i => congrArg (· + neg i) (rv i x _ fun _ _ => rfl)))
    exact ⟨longer, by omega, all⟩

/-- A circuit of cost s with gates from the table τ is a program of size s. -/
theorem exists_program [Nonempty N] [AddCommGroup Y] [LinearBits Y] (table : Tabulates τ G s) {A : X → Y}
    (small : HasCircWith G A s) : ∃ P : Program arity X Y s, P.eval τ = A := by
  obtain ⟨n, cost, S, circuit, outputs⟩ := small
  obtain ⟨steps, short, stored⟩ := exists_steps table circuit cost
  choose v proj reads using fun j => stored _ (outputs j)
  let output (z : X × Str s) : Y := (bitsEquiv Y).symm fun j => v j z
  have hbit (j : Idx Y) (z : X × Str s) : bit j (output z) = v j z := bit_bitsEquiv_symm j _
  have wires : IsProj output := fun j => (funext (hbit j) : (fun z => bit j (output z)) = v j) ▸ proj j ()
  refine ⟨⟨steps, short.trans cost, output, wires.hasCirc⟩, funext fun x => Faithful.inj (funext fun j => ?_)⟩
  exact (hbit j _).trans (reads j x _ fun _ _ => rfl)

end ThreeXors.PostQuantum.FixingAnswers
