import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
/-! # Generic part: terms, the lazily sampled oracle, Leak and Sim.
Words are numbers below N (N = 2^256 in the design); τ is the type of tags. -/
namespace Hide
variable {τ : Type} [DecidableEq τ]

/-- A point of the random function: a seed or z (atom), or a call of H. -/
inductive K (τ α : Type) | atom (i : Nat) | call (t : τ) (a : List α) deriving DecidableEq
def K.map {α β} (f : α → β) : K τ α → K τ β | .atom i => .atom i | .call t a => .call t (a.map f)
def K.args {α} : K τ α → List α | .atom _ => [] | .call _ a => a
abbrev Table (τ : Type) := K τ Nat → Option Nat

/-- Games: ask the lazily sampled function, toss a uniform word, note the counters, or flag Bad. -/
inductive O (τ : Type) | ret (b : Bool) | ask (c : K τ Nat) (k : Nat → O τ) | coin (k : Nat → O τ)
  | note (q z : Nat) (k : O τ) | flag (bad : Bool) (q : Nat) (k : O τ)

def avg (N : Nat) (f : Nat → ℚ) : ℚ := (∑ v ∈ Finset.range N, f v) / N

/-- Probability of output b; new points get a uniform word. Notes and flags do nothing. -/
def pr (N : Nat) (b : Bool) : O τ → Table τ → ℚ
  | .ret a, _ => if a = b then 1 else 0
  | .ask c k, T => match T c with
    | some v => pr N b (k v) T
    | none => avg N fun v => pr N b (k v) (Function.update T c (some v))
  | .coin k, T => avg N fun v => pr N b (k v) T
  | .note _ _ k, T | .flag _ _ k, T => pr N b k T

/-- On every run the noted counters stay within Q and Z. -/
def Bounded (N Q Z : Nat) : O τ → Table τ → Prop
  | .ret _, _ => True
  | .ask c k, T => match T c with
    | some v => Bounded N Q Z (k v) T
    | none => ∀ v < N, Bounded N Q Z (k v) (Function.update T c (some v))
  | .coin k, T => ∀ v < N, Bounded N Q Z (k v) T
  | .note q z k, T => q ≤ Q ∧ z ≤ Z ∧ Bounded N Q Z k T
  | .flag _ _ k, T => Bounded N Q Z k T
/-- The same for the counter of flags, which counts answers of H by point. -/
def Counted (N Q : Nat) : O τ → Table τ → Prop
  | .ret _, _ => True
  | .ask c k, T => match T c with
    | some v => Counted N Q (k v) T
    | none => ∀ v < N, Counted N Q (k v) (Function.update T c (some v))
  | .coin k, T => ∀ v < N, Counted N Q (k v) T
  | .note _ _ k, T => Counted N Q k T
  | .flag _ q k, T => q ≤ Q ∧ Counted N Q k T

/-- Terms: a word or number, a seed or z, or a hash. -/
inductive Tm (τ : Type) | w (n : Nat) | atom (i : Nat) | h (t : τ) (a : List (Tm τ))
instance : NatCast (Tm τ) := ⟨.w⟩

/-- A play: the adversary's queries, and what honest code does with terms. -/
inductive Play (τ : Type) | ret (b : Bool)
  | ask (t : τ) (a : List Nat) (k : Nat → Play τ)   -- the adversary (or its box call) asks H
  | shw (x : Tm τ) (k : Nat → Play τ)               -- a node is shown
  | dec (x : Tm τ) (k : Nat → Play τ)               -- a node is decoded (r, order, mask), unseen
  | test (x y : Tm τ) (k : Bool → Play τ)           -- honest code compares two nodes or words

/-! ## The real game: terms are evaluated -/
mutual
def evR : Tm τ → (Nat → O τ) → O τ
  | .w n, k => k n
  | .atom i, k => .ask (.atom i) k
  | .h t a, k => evRs a fun vs => .ask (.call t vs) k
def evRs : List (Tm τ) → (List Nat → O τ) → O τ
  | [], k => k []
  | x :: a, k => evR x fun v => evRs a fun vs => k (v :: vs)
end
def real : Play τ → O τ
  | .ret b => .ret b
  | .ask t a k => .ask (.call t a) fun v => real (k v)
  | .shw x k => evR x fun v => real (k v)
  | .dec x k => evR x fun v => real (k v)
  | .test x y k => evR x fun u => evR y fun v => real (k (u = v))

/-! ## Sim: its state is the table of programmed points -/
/-- Leak's outputs on nodes. A repeat or recipe comes evaluated: as the word, or the point. -/
inductive Msg (τ : Type) | new | old (v : Nat) | opens (c : K τ Nat) (v : Nat)
def LeakSimulator.H (prog : Table τ) (c : K τ Nat) (k : Nat → O τ) : O τ :=
  match prog c with | some v => k v | none => .ask c k
def LeakSimulator.hear (prog : Table τ) : Msg τ → (Nat → Table τ → O τ) → O τ
  | .new, k => .coin fun v => k v prog
  | .old v, k => k v prog
  | .opens c v, k => k v (Function.update prog c (some v))

/-! ## Leak -/
/-- A known value, or a secret node. -/
inductive Ref | w (n : Nat) | s (i : Nat) deriving DecidableEq
def Ref.word : Ref → Option Nat | .w n => some n | .s _ => none
def Ref.put (i v : Nat) (r : Ref) : Ref := if r = .s i then .w v else r
/-- The point of a hash node whose arguments are all known. -/
def K.plain : K τ Ref → Option (K τ Nat)
  | .atom _ => none
  | .call t a => if ∀ r ∈ a, r.word.isSome then some (.call t (a.filterMap Ref.word)) else none

structure St (τ : Type) where
  tab : List (K τ Ref × Ref)   -- Leak: nodes that are not open, known values put in
  sec : List Nat               -- Leak: the secret nodes
  next : Nat                   -- Leak: number of nodes that were secret when made (counts to Z)
  prog : Table τ               -- Sim
  seen : Finset Nat            -- for notes and flags only: 0, words written, tested, put in nodes, returned, drawn;
  drawn : List Nat             -- the drawn words;
  pts : Finset (K τ Nat)       -- the sampled points;
  rep : Nat                    -- sampled points whose value was seen before
def St.see (σ : St τ) (l : List Nat) : St τ := { σ with seen := σ.seen ∪ l.toFinset }
def St.note (σ : St τ) : O τ → O τ := .note (σ.seen.card + σ.sec.length) σ.next
def St.flag (σ : St τ) (bad : Bool) : O τ → O τ := .flag bad (σ.seen.card + σ.rep)
def St.got (σ : St τ) (p : K τ Nat) (v : Nat) : St τ :=
  { σ with seen := insert v σ.seen, pts := if σ.prog p = none then insert p σ.pts else σ.pts,
           rep := if σ.prog p = none ∧ p ∉ σ.pts ∧ v ∈ σ.seen then σ.rep + 1 else σ.rep }
/-- Sim's H. Bad: a sampled value is a drawn word. -/
def St.look (σ : St τ) (p : K τ Nat) (k : Nat → St τ → O τ) : O τ :=
  LeakSimulator.H σ.prog p fun v => (σ.got p v).flag (σ.prog p = none ∧ v ∈ σ.drawn) (k v (σ.got p v))
/-- Node i becomes known with value v. -/
def St.put (σ : St τ) (i v : Nat) : St τ :=
  { σ with tab := σ.tab.map fun e => (e.1.map (Ref.put i v), e.2.put i v),
           sec := σ.sec.erase i, seen := insert v σ.seen }

/-- An open node is looked up in Sim's tables; equal terms are one node. -/
def node (c : K τ Ref) (σ : St τ) (k : Ref → St τ → O τ) : O τ :=
  let σ := σ.see (c.args.filterMap Ref.word)
  match c.plain with
  | some p => σ.look p fun v => k (.w v)
  | none => match σ.tab.lookup c with
    | some r => k r σ
    | none => k (.s σ.next)
        { σ with tab := (c, .s σ.next) :: σ.tab, sec := σ.next :: σ.sec, next := σ.next + 1 }
mutual
def evI : Tm τ → St τ → (Ref → St τ → O τ) → O τ
  | .w n, σ, k => k (.w n) σ
  | .atom i, σ, k => node (.atom i) σ k
  | .h t a, σ, k => evIs a σ fun rs σ => node (.call t rs) σ k
def evIs : List (Tm τ) → St τ → (List Ref → St τ → O τ) → O τ
  | [], σ, k => k [] σ
  | x :: a, σ, k => evI x σ fun r σ => evIs a σ fun rs σ => k (r :: rs) σ
end

/-- The first node that has opened, with the table without it. -/
def pick : List (K τ Ref × Ref) → Option (K τ Nat × Ref × List (K τ Ref × Ref))
  | [] => none
  | e :: l => match e.1.plain with
    | some p => some (p, e.2, l)
    | none => (pick l).map fun x => (x.1, x.2.1, e :: x.2.2)
/-- Nodes open one by one: Sim hears of a handle; an unshown node is looked up unseen. -/
def settle : Nat → St τ → (St τ → O τ) → O τ
  | 0, σ, k => k σ
  | n + 1, σ, k => match pick σ.tab with
    | none => k σ
    | some (p, .w v, l) => LeakSimulator.hear σ.prog (.opens p v) fun _ g => settle n { σ with tab := l, prog := g } k
    | some (p, .s i, l) => σ.note <| LeakSimulator.H σ.prog p fun v => σ.flag (v ∈ σ.seen) <|
        settle n ({ σ with tab := l, pts := insert p σ.pts }.put i v) k
/-- Node i gets the drawn word v. Bad: v was seen. -/
def St.draw (σ : St τ) (i v : Nat) (k : St τ → O τ) : O τ :=
  σ.flag (v ∈ σ.seen) <| settle σ.tab.length ({ σ with drawn := v :: σ.drawn }.put i v) k

def ideal : Play τ → St τ → O τ
  | .ret b, σ => σ.note (.ret b)
  | .ask t a k, σ => (σ.see a).look (.call t a) fun v => ideal (k v)
  | .shw x k, σ => evI x σ fun r σ => match r with
    | .w v => LeakSimulator.hear σ.prog (.old v) fun v g => ideal (k v) { σ with prog := g }
    | .s i => σ.note <| LeakSimulator.hear σ.prog .new fun v g => { σ with prog := g }.draw i v (ideal (k v))
  | .dec x k, σ => evI x σ fun r σ => match r with
    | .w v => ideal (k v) σ
    | .s i => σ.note <| .coin fun v => σ.draw i v (ideal (k v))
  | .test x y k, σ => evI x σ fun r σ => evI y σ fun r' σ =>
      ideal (k (r = r')) (σ.see ([r, r'].filterMap Ref.word))

def St.init : St τ := ⟨[], [], 0, fun _ => none, {0}, [], ∅, 0⟩
end Hide
