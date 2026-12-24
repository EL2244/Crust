import Isa.Abi
import Isa.Sym.App
/-!
# Total correctness for code whose control depends on public data

`Reach env p c β s Q`: from `s` the code runs without fault to a state that satisfies `Q`, touching
only the regions of `c` (of which nothing else is used).  Nothing is said about time.
-/
namespace Isa
open Core X86 Sym

/-- Memory changes inside the given regions only. -/
def Mods (β : Nat → W) (ws : List Region) (m m' : Mem) : Prop :=
  ∀ a, m' a = m a ∨ ∃ r ∈ ws, ∃ o, r.lo ≤ o ∧ o < r.hi ∧ a = addr β r.base o

def Contract.writable (c : Contract) : List Region := c.regions.filter (·.w)

def Reach (env : Env) (p : Program) (c : Contract) (β : Nat → W) (s : State) (Q : State → Prop) : Prop :=
  ∀ u, ∃ n s' tr, run env n u s = some (s', tr) ∧ (∀ e ∈ tr, Event.Safe β (c.all p) e) ∧
    (Mods β c.writable s.mem s'.mem ∧ ∀ l, Loc.count ≤ l → s'.reg l = s.reg l) ∧ Q s'

/-- The word at offset `o` of base `b`. -/
def wd (β : Nat → W) (m : Mem) (b o : Nat) : W := m.word (addr β b o) 8 0

/-- `n` words from offset `o` on. -/
def wds (β : Nat → W) (m : Mem) (b o n : Nat) : List W := (List.range n).map fun k => wd β m b (o + 8 * k)

/-- A contract without function: the code meets it with some results, related to the inputs by `R`. -/
def ValidR (env : Env) (p : Program) (c : Contract) (P : List W → Prop) (R : List W → List W → Prop) : Prop :=
  ∀ β x s u, Layout env p c β → c.Pre env p β x s → P x →
    ∃ n s' tr y, run env n u s = some (s', tr) ∧ c.Post env p β x y s s' ∧ R x y ∧
      ∀ e ∈ tr, Event.Safe β (c.all p) e

/-- `SysV` for functions of public inputs: without the statements on time and on clearing. -/
def SysVPublic (env : Env) (p : Program) (g : Sig)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∀ s u, g.Pre env p s →
    ∃ n s' tr, run env n u s = some (s', tr) ∧ g.Post s s' ∧
      spec (g.bufs false s.reg s.mem) (s'.reg rax) (g.bufs true s.reg s'.mem) ∧
      ∀ e ∈ tr, g.Safe env p s.reg e

/-! ## A contract placed in the regions of another -/

/-- What a place of the inner contract holds; its bases lie where `μ` says. -/
def placeVal (nD : Nat) (μ : BaseMap) (β : Nat → W) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell b k => match μ.get nD b with
    | some (b', d) => wd β s.mem b' (d + 8 * k)
    | none => 0

/-- The places of the inputs, in order. -/
def Contract.inPlaces (c : Contract) : List Place :=
  (List.range (c.pre.filterMap (·.2.inp?)).length).map fun i => (c.placeOf i).getD (.reg 0)

/-- The places of the first `n` results. -/
def Contract.outPlaces (c : Contract) (n : Nat) : List Place :=
  (List.range n).map fun j => ((c.post.find? (·.2 == .out j)).map (·.1)).getD (.reg 0)

/-- The entries of the precondition that are not inputs. -/
def Contract.fixed (c : Contract) : List (Place × Val) := c.pre.filter fun e => e.2.inp?.isNone

/-- The entries of the postcondition that are not results. -/
def Contract.kept (c : Contract) : List (Place × Val) :=
  c.post.filter fun e => match e.2 with | .out _ | .any => false | _ => true

def Contract.clobbered (c : Contract) : List Loc := c.post.filterMap fun | (.reg l, _) => some l | _ => none

/-- Inputs are numbered without gaps or repeats, the first `n` results have places, cells belong to
bases that are not data, and cells of the postcondition that promise something are whole. -/
def Contract.tidy (c : Contract) (nD n : Nat) : Bool :=
  c.pre.all (fun e => match e.2 with
    | .inp i => c.inPlaces[i]? == some e.1
    | _ => true) &&
  (List.range n).all (fun j => c.post.any (·.2 == .out j)) &&
  c.pre.all (fun | (.cell b _, _) => c.regions.any (·.base == b) | _ => true) &&
  c.post.all (fun | (.cell b k, v) => v == .any || accOk c.regions b (8 * k) 8 false | _ => true) &&
  (c.regions.all (nD ≤ ·.base) && c.clobbered.all (· < Loc.count))

/-- The writable regions of the inner contract, in the outer terms. -/
def Contract.image (c : Contract) (nD : Nat) (μ : BaseMap) : List Region := c.writable.filterMap (μ.region nD)

/-- `layoutOk` with some of the outer regions and alignments named. -/
def fits (nD : Nat) (rs : List Region) (al : List (Nat × Nat × Nat)) (regions : List Region)
    (aligns : List (Nat × Nat × Nat)) (μ : BaseMap) : Bool :=
  regions.all (regionIn nD μ rs) && pairsAll (regionsApart nD μ) regions && aligns.all (alignIn nD μ al)

/-- A value of the inner contract in the outer terms. -/
def Val.At (env : Env) (nD : Nat) (μ : BaseMap) (β : Nat → W) (x y : List W) : Val → W → Prop
  | .ptr b o, w => match μ.get nD b with
    | some (b', d) => w = addr β b' (d + o.toNat)
    | none => w = o
  | v, w => v.Is env β x y w

/-- The state after the inner contract, with results `y`. -/
structure After (env : Env) (nD n : Nat) (c : Contract) (μ : BaseMap) (β : Nat → W) (x y : List W) (s s' : State) : Prop where
  rip : c.exit.At env nD μ β x y s'.rip
  outs : (c.outPlaces n).map (placeVal nD μ β s') = (List.range n).map (y.getD · 0)
  kept : ∀ e ∈ c.kept, e.2.At env nD μ β x y (placeVal nD μ β s' e.1)
  regs : ∀ l, l ∉ c.clobbered → s'.reg l = s.reg l
  mem : Mods β (c.image nD μ) s.mem s'.mem

/-- The fixed part of a proof: the outer layout. -/
structure Outer (env : Env) (p : Program) (c : Contract) (β : Nat → W) (nD : Nat) (rs : List Region)
    (al : List (Nat × Nat × Nat)) : Prop where
  layout : Layout env p c β
  count : p.data.length = nD
  sub : ∀ r ∈ rs, r ∈ c.all p
  subAl : ∀ a ∈ al, a ∈ c.aligns ++ dataAligns 0 p.data
  own : ∀ r ∈ c.regions, nD ≤ r.base

end Isa
