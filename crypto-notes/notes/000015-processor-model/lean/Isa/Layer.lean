import Isa.Abi
/-!
# System V functions on words, as contracts

A function whose buffers hold whole words and do not overlap can be applied by its callers through one
contract that depends on its signature only.
-/
namespace Isa
open Core X86

/-- The little-endian words of a buffer. -/
def wordsOf (bs : List Byte) : List W :=
  (List.range (bs.length / 8)).map (Mem.word (fun a => bs.getD a.toNat 0) 0 bs.length)

/-- The words of the output buffers, followed by `rax` if `status`, are `f` of the words of the input buffers. -/
def Computes (status : Bool) (f : List W → List W) (ins : List (List Byte)) (st : W) (outs : List (List Byte)) : Prop :=
  outs.flatMap wordsOf ++ (if status then [st] else []) = f (ins.flatMap wordsOf)

/-- The cells of the input or output buffers. -/
def Sig.places (g : Sig) (nD : Nat) (out : Bool) : List Place :=
  (g.args.zipIdx.filter (·.1.out == out)).flatMap fun a => (List.range (a.1.size / 8)).map (.cell (nD + 1 + a.2))

def Sig.contract (g : Sig) (nD : Nat) (status : Bool) : Contract where
  entry := g.entry
  regions := g.regions2 nD
  aligns := [(nD, 16, (24 - g.stack % 16) % 16)]
  pre := g.pre1 nD ++ ((g.places nD false ++ [Place.cell nD (g.stack / 8)]).zipIdx.map fun e => (e.1, .inp e.2))
  post := ((g.places nD true ++ if status then [Place.reg rax] else []).zipIdx.map fun e => (e.1, .out e.2)) ++
    (.reg rsp, .ptr nD (BitVec.ofNat 64 (g.stack + 8))) ::
    (((List.range Loc.count).filter fun l => !g.saved.contains l && l != rsp && !(status && l == rax)).map
      fun l => (.reg l, .any)) ++
    (List.range (g.stack / 8)).map fun k => (.cell nD k, .any)
  exit := .inp (g.places nD false).length
  pub := []

def Sig.onWords (g : Sig) : Bool :=
  !g.clears && !g.alias && g.args.length ≤ 6 && g.stack % 8 == 0 && 0 < g.stack && g.args.all fun a => a.size % 8 == 0 && 0 < a.size

/-- The words of the second part are those of the buffers, in order. -/
def Wiring.plain (w : Wiring) (status : Bool) (k n : Nat) : Bool :=
  w.wires == (List.range k).map .inp && w.ins.flatMap (·.1) == (List.range k).map .inp &&
  w.outs.flatMap (·.1) ++ (if status then [w.status] else []) == (List.range n).map .out &&
  (w.ins ++ w.outs).all fun b => b.2 == 8 * b.1.length && b.2 < 2 ^ 32

/-- The function at the symbol `name` meets the specification under the System V convention. -/
def Exported (env : Env) (p : Program) (name : String) (g : Sig)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  p.labels.lookup name = some g.entry ∧ SysV env p g spec

/-- The function at the symbol `name`, wherever the program is loaded, computes on the words of its buffers a function
with the property `Q`. -/
def Layer (p : Program) (name : String) (g : Sig) (status : Bool) (Q : (List W → List W) → Prop) : Prop :=
  ∃ f, Q f ∧ (∀ x, f ((List.range (g.places p.data.length false).length).map (x.getD · 0)) = f x) ∧
    ∀ env, Loaded env p → Exported env p name g (Computes status f)

end Isa
