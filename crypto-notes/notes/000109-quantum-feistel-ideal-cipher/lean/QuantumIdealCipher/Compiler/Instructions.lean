import QuantumIdealCipher.Compiler.Machine
import QuantumIdealCipher.Compiler.Involutions
import Shared.Complexity.Definitions.Encoding

/-! # The circuit for each instruction

The scratch register is a stack of `D` slots with `m` bits each. An instruction at depth `k` reads the slots below `k`,
and uses slot `k` to hold a value that it later erases. Overwriting is done by Bennett's method: compute the new value
beside the old one, and then erase the old one by computing it from the new. -/

noncomputable section
namespace QuantumIdealCipher.Machine
variable {σ : Shape} {C W X I : Type} {L D m : ℕ}

/-! ## The stack -/

/-- A way to write the values of `J` in a slot. -/
structure Codec (J : Type) (m : ℕ) where
  put : J → Word m
  get : Word m → Option J
  get_put : ∀ j, get (put j) = some j

/-- `D` slots of `m` bits. -/
abbrev Stack (D m : ℕ) : Type := Fin D → Word m

/-- The slots below `k`, with the others blank. -/
def below (k : ℕ) (st : Stack D m) : Stack D m := fun i => if i.val < k then st i else 0

/-- The value in slot `k`, or zero if there is no such slot. -/
def slot (k : ℕ) (st : Stack D m) : Word m := ∑ i : Fin D, if i.val = k then st i else 0

/-- Adds `v` to slot `k`. -/
def addSlot (k : ℕ) (v : Word m) (st : Stack D m) : Stack D m := fun i => if i.val = k then st i + v else st i

@[simp] theorem below_addSlot (k : ℕ) (v : Word m) (st : Stack D m) : below k (addSlot k v st) = below k st :=
  funext fun i => by by_cases h : i.val < k <;> simp [below, addSlot, h, ne_of_lt]

@[simp] theorem addSlot_addSlot (k : ℕ) (v : Word m) (st : Stack D m) : addSlot k v (addSlot k v st) = st :=
  funext fun i => by by_cases h : i.val = k <;> simp [addSlot, h, add_add_cancel_right]

/-- The program's own control value, with the flags of the pool. -/
abbrev Flagged (C : Type) (L : ℕ) : Type := C × (Pool L → Bool)

/-- The whole control register: the request in the port, the flagged control value, and the stack. -/
abbrev FullControl (σ : Shape) (C : Type) (L D m : ℕ) : Type := σ.Request × Control C L (Stack D m)

/-- A step on the machine's registers. -/
abbrev Instruction (σ : Shape) (C W : Type) [Fintype W] [DecidableEq W] (L D m : ℕ) : Type :=
  Step (FullControl σ C L D m) (σ.Port ⊕ Words W L)

/-- A circuit on the machine's registers, with read-only data in `X`. -/
abbrev Circuit (σ : Shape) (C W : Type) [Fintype W] [DecidableEq W] (L D m : ℕ) (X : Type) : Type :=
  CircuitFamily σ (Control C L (Stack D m)) (Words W L) X

/-- Adding `v` to slot `k`, as a permutation of the whole control register. -/
def write (k : ℕ) (v : Word m) : Equiv.Perm (FullControl σ C L D m) where
  toFun c := (c.1, c.2.1, addSlot k v c.2.2)
  invFun c := (c.1, c.2.1, addSlot k v c.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-! ## The pool -/

/-- The position of a register, counted from the bottom of the pool. -/
def rank (p : Pool L) : ℕ := if p.1 then L + p.2.val else L - 1 - p.2.val

/-- The flags at the next height. -/
def raise (flags : Pool L → Bool) : Pool L → Bool := fun p => ∃ q, rank q < rank p ∧ flags q = true

/-- The flags at the previous height. -/
def lower (flags : Pool L → Bool) : Pool L → Bool := fun p => ∀ q, rank p < rank q → flags q = true

/-- The lowest register that holds a fresh word. -/
def lowestFresh (flags : Pool L → Bool) : Option (Pool L) :=
  (Complexity.allOf (Pool L)).find? fun p => flags p && !raise flags p

/-! ## Single steps -/

variable [Fintype W] [DecidableEq W]

/-- Adds to slot `k` a value that is computed without tests. -/
def note (k : ℕ) (value : Stack D m → Flagged C L → Word m) : Instruction σ C W L D m :=
  .permute (fun c => (c.1, c.2.1, addSlot k (value (below k c.2.2) c.2.1) c.2.2)) fun _ => by simp

/-- A test on the program's words, as a test on all the words. -/
def liftForm (a : Form W) : Form (σ.Port ⊕ Words W L) := Sum.elim (fun _ => 0) (Sum.elim a fun _ => 0)

/-- Adds to slot `k` a value that is computed from the outcomes of tests. -/
def record [Fintype I] (k : ℕ) (kind : TestKind) (test : Stack D m → C → I → Form W)
    (value : Stack D m → C → (I → Bool) → Word m) : Instruction σ C W L D m :=
  .batch kind (fun _ => Finset.univ) (fun c i => liftForm (test (below k c.2.2) c.2.1.1 i))
    (fun c outcomes => write k (value (below k c.2.2) c.2.1.1 outcomes)) fun _ _ => by simp [write]

/-- Exchanges the two control values that slot `k` names. -/
def transpose [DecidableEq C] (k : ℕ) (code : Codec (Flagged C L × Flagged C L) m) : Instruction σ C W L D m :=
  .permute (fun c => (c.1, (code.get (slot k c.2.2)).elim c.2.1 fun p => Equiv.swap p.1 p.2 c.2.1, c.2.2))
    fun c => by cases h : code.get (slot k c.2.2) <;> simp [h]

/-- Adds sums of the program's words to the second copy. -/
def toCopy (M : Stack D m → C → W → Form W) : Instruction σ C W L D m :=
  .addition (fun i => .inr (.inl i)) (fun i => .inr (.inr (.inr i))) (by simp) fun c => M c.2.2 c.2.1.1

/-- Adds sums of the second copy to the program's words. -/
def fromCopy (M : Stack D m → C → W → Form W) : Instruction σ C W L D m :=
  .addition (fun i => .inr (.inr (.inr i))) (fun i => .inr (.inl i)) (by simp) fun c => M c.2.2 c.2.1.1

/-- Adds sums of the program's words to the arguments in the port. -/
def toPort (M : Stack D m → C → σ.Arg → Form W) : Instruction σ C W L D m :=
  .addition (fun i => .inr (.inl i)) (fun i => .inl (.inl i)) (by simp) fun c => M c.2.2 c.2.1.1

/-- Adds sums of the answer in the port to the program's words. -/
def fromPort (M : Stack D m → C → W → Form (Fin σ.width)) : Instruction σ C W L D m :=
  .addition (fun l => .inl (.inr l)) (fun i => .inr (.inl i)) (by simp) fun c => M c.2.2 c.2.1.1

/-- Writes a request in the blank port, or erases it. -/
def request (value : Stack D m → C → σ.Request) : Instruction σ C W L D m :=
  .permute (fun c => (Equiv.swap (false, default) (value c.2.2 c.2.1.1) c.1, c.2)) fun _ => by simp

/-- Exchanges the register `i` with the lowest fresh register of the pool. -/
def takeFresh (i : W) (enabled : Stack D m → Bool) : Instruction σ C W L D m :=
  .exchange (.inr (.inl i)) fun c =>
    if enabled c.2.2 then (lowestFresh c.2.1.2).elim (.inr (.inl i)) fun p => .inr (.inr (.inl p)) else .inr (.inl i)

/-! ## Instructions -/

/-- Notes the old and the new control value, exchanges them, and erases the note. -/
def changeControl [DecidableEq C] (k : ℕ) (code : Codec (Flagged C L × Flagged C L) m)
    (f undo : X → Stack D m → Flagged C L → Flagged C L) : Circuit σ C W L D m X :=
  [some fun x => note k fun st c => code.put (c, f x st c),
    some fun _ => transpose k code,
    some fun x => note k fun st c => code.put (undo x st c, c)]

/-- Computes the new words in the second copy, erases the old words, and moves the new ones to their place. -/
def changeWords (M undo : X → Stack D m → C → W → Form W) : Circuit σ C W L D m X :=
  [some fun x => toCopy (M x), some fun x => fromCopy (undo x),
    some fun _ => fromCopy fun _ _ => .reg, some fun _ => toCopy fun _ _ => .reg]

/-- Asks the oracle, uses the answer, and asks again to erase it. -/
def consult (value : X → Stack D m → C → σ.Request) (argument : X → Stack D m → C → σ.Arg → Form W)
    (use : X → Stack D m → C → W → Form (Fin σ.width)) : Circuit σ C W L D m X :=
  let ask : Circuit σ C W L D m X := [some fun x => request (value x), some fun x => toPort (argument x), none]
  ask ++ (some fun x => fromPort (use x)) :: ask.reverse

/-- Takes a fresh word from the pool, and raises its height. -/
def drawWord [DecidableEq C] (k : ℕ) (code : Codec (Flagged C L × Flagged C L) m) (i : W)
    (enabled : X → Stack D m → Bool) : Circuit σ C W L D m X :=
  (some fun x => takeFresh i (enabled x)) ::
    changeControl k code (fun x st c => if enabled x st then (c.1, raise c.2) else c)
      fun x st c => if enabled x st then (c.1, lower c.2) else c

/-! ## The compiler -/

/-- `Compiles p k env T`: the circuit `T` is a translation of `p` at depth `k`. The function `env` reads the data of `p`
from the stack, and gives `none` inside a branch that is not taken. The only freedom is in how values are written in
slots. -/
inductive Compiles [DecidableEq C] :
    {E : Type} → Program σ C W E → ℕ → (X → Stack D m → Option E) → Circuit σ C W L D m X → Prop
  | skip {E k env} : Compiles (.skip (E := E)) k env []
  | seq {E} {p q : Program σ C W E} {k env T T'} :
      Compiles p k env T → Compiles q k env T' → Compiles (.seq p q) k env (T ++ T')
  | inv {E} {p : Program σ C W E} {k env} {T : Circuit σ C W L D m X} :
      Compiles p k env T → Compiles p.inv k env T.reverse
  | call {E E'} {p : Program σ C W E'} {f : E → E'} {k} {env : X → Stack D m → Option E} {T} :
      Compiles p k (fun x st => (env x st).map f) T → Compiles (p.call f) k env T
  /-- The condition is noted in a slot while the body runs. -/
  | when {E} {p : Program σ C W E} {cond : E → C → Bool} {k} {env : X → Stack D m → Option E} {T} (room : k < D)
      (code : Codec Bool m) :
      Compiles p (k + 1) (fun x st => if code.get (slot k st) = some true then env x (below k st) else none) T →
      Compiles (.when cond p) k env
        ((some fun x => note k fun st c => code.put ((env x st).elim false (cond · c.1))) ::
          (T ++ [some fun x => note k fun st c => code.put ((env x st).elim false (cond · c.1))]))
  | control {E} {f undo : E → C → C} {k} {env : X → Stack D m → Option E} (room : k < D) (code) :
      Compiles (.control f undo) k env (changeControl k code
        (fun x st c => ((env x st).elim c.1 (f · c.1), c.2))
        fun x st c => ((env x st).elim c.1 (undo · c.1), c.2))
  | assign {E} {M undo : E → C → W → Form W} {k} {env : X → Stack D m → Option E} :
      Compiles (.assign M undo) k env (changeWords
        (fun x st c i => (env x st).elim (.reg i) (M · c i))
        fun x st c i => (env x st).elim (.reg i) (undo · c i))
  | draw {E i k} {env : X → Stack D m → Option E} (room : k < D) (code) :
      Compiles (.draw i) k env (drawWord k code i fun x st => (env x st).isSome)
  /-- The oracle is consulted in any case. If there is no point to ask, its answer is not used. -/
  | query {E} {point : E → C → Option (Point σ (Form W))} {target k} {env : X → Stack D m → Option E} :
      Compiles (.query point target) k env (consult
        (fun x st c => ((env x st).bind (point · c)).elim (false, default) fun z => (z.back, z.tag))
        (fun x st c => ((env x st).bind (point · c)).elim (fun _ _ => 0) (·.word))
        fun x st c i l => if ((env x st).bind (point · c)).isSome ∧ target l = i then 1 else 0)
  /-- The observed value is recorded in a slot while the body runs. -/
  | observe {E I J} [Fintype I] [Fintype J] {kind} {test : E → C → I → Form W} {before after : E → C → (I → Bool) → J}
      {body : Program σ C W (E × J)} {k} {env : X → Stack D m → Option E} {T} (room : k < D) (code : Codec J m) :
      Compiles body (k + 1)
        (fun x st => (env x (below k st)).bind fun e => (code.get (slot k st)).map fun j => (e, j)) T →
      Compiles (.observe kind test before after body) k env
        ((some fun x => record k kind (fun st c i => (env x st).elim (fun _ => 0) (test · c i))
            fun st c o => (env x st).elim 0 fun e => code.put (before e c o)) ::
          (T ++ [some fun x => record k kind (fun st c i => (env x st).elim (fun _ => 0) (test · c i))
            fun st c o => (env x st).elim 0 fun e => code.put (after e c o)]))

end QuantumIdealCipher.Machine
