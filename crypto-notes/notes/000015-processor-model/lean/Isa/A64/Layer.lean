import Isa.A64.AbiCheck
import Isa.Layer
/-!
# AArch64 functions on words, as contracts

As for x86 (`Layer.lean`): a function whose buffers hold whole words and do not overlap can be applied by its callers
through one contract that depends on its signature only.  Its return address is the input in x30.  The contract names
8 bytes above sp as a region that is only read (nothing reads it), so that sp lies below the end of the address space;
`top` says how far above, for callers that keep a buffer at sp.
-/
namespace Isa.A64
open Isa Core X86

/-- The cells of the input or output buffers. -/
def places (g : Sig) (nD : Nat) (out : Bool) : List Place := g.places nD out

def contract (g : Sig) (nD : Nat) (status : Bool) (top : Nat := 0) : Contract where
  entry := g.entry
  regions := regions2 g nD ++ [⟨nD, g.stack + top, g.stack + top + 8, false⟩]   -- 8 bytes above sp, which the function does not touch
  aligns := [(nD, 16, (16 - g.stack % 16) % 16)]
  pre := pre1 g nD ++ ((g.places nD false ++ [Place.reg link]).zipIdx.map fun e => (e.1, .inp e.2))
  post := ((g.places nD true ++ if status then [Place.reg ret] else []).zipIdx.map fun e => (e.1, .out e.2)) ++
    (.reg spLoc, .ptr nD (BitVec.ofNat 64 g.stack)) ::
    (((List.range Loc.count).filter fun l => !(calleeSaved ++ g.kept).contains l && l != spLoc && !(status && l == ret)).map
      fun l => (.reg l, .any)) ++
    (List.range (g.stack / 8)).map fun k => (.cell nD k, .any)
  exit := .inp (g.places nD false).length
  pub := []

def onWords (g : Sig) : Bool :=
  !g.clears && !g.alias && g.args.length ≤ 8 && g.stack % 8 == 0 && 0 < g.stack && g.args.all fun a => a.size % 8 == 0 && 0 < a.size

/-- The function at the symbol `name`, wherever the program is loaded, computes on the words of its buffers a function
with the property `Q`. -/
def Layer (p : Program) (name : String) (g : Sig) (status : Bool) (Q : (List W → List W) → Prop) : Prop :=
  ∃ f, Q f ∧ (∀ x, f ((List.range (g.places p.data.length false).length).map (x.getD · 0)) = f x) ∧
    ∀ env, Loaded env p → Exported env p name g (Computes status f)

end Isa.A64
