import Isa.A64.Abi
/-!
# An AArch64 function as two contracts

As for x86 (`Abi.lean`), the function is cut at a point where all inputs have been read and no output has been
written: `c1` leads from the entry to that point, `c2` from there to the return.  With `nD` data blocks, base `nD`
is the floor of the stack (`g.stack` bytes below sp at the call) and base `nD + 1 + i` is argument `i`.  The
soundness of the check is in `A64/AbiSound.lean`.
-/
namespace Isa.A64
open Isa Core X86

def stackRegions (g : Sig) (nD : Nat) : List Region := [⟨nD, 0, g.stack, true⟩]

def regions1 (g : Sig) (nD : Nat) : List Region := stackRegions g nD ++ g.argRegions nD (!·.out)
def regions2 (g : Sig) (nD : Nat) : List Region := stackRegions g nD ++ g.argRegions nD (fun a => a.out || !g.alias)

/-- The pointers at the entry, and FPCR where the function expects a value. -/
def pre1 (g : Sig) (nD : Nat) : List (Place × Val) :=
  (.reg spLoc, .ptr nD (BitVec.ofNat 64 g.stack)) ::
    ((List.range g.args.length).map fun i => (.reg (argReg i), .ptr (nD + 1 + i) 0)) ++
    g.mx.toList.map fun v => (.reg fpcrLoc, .c v)

def atCall (g : Sig) (nD : Nat) (P : Place) : Known :=
  match (pre1 g nD).lookup P with
  | some (.ptr b o) => .ptr b o
  | some (.c v) => .c v
  | _ => .init P

def placeOk (g : Sig) (nD : Nat) (keep : Arg → Bool) : Place → Bool
  | .reg _ => true
  | .cell b k => if b = nD then 8 * k < g.stack else
      nD < b && match g.args[b - (nD + 1)]? with
        | some a => keep a && 8 * k < a.size
        | none => false

/-- The check of the two contracts, for calls with `sp ≡ r (mod m)`. -/
def abiCheck (g : Sig) (nD m r : Nat) (c1 c2 : Contract) : Bool :=
  let k1 := c1.after (atCall g nD)
  let k2 := c2.after k1
  g.args.length ≤ 8 && g.stack % 8 == 0 &&
  c1.entry == g.entry && c1.exit == .code c2.entry &&
  c1.regions == regions1 g nD && c2.regions == regions2 g nD &&
  c1.pub == [] && c2.pub == [] &&
  (c1.aligns ++ c2.aligns).all (fun a => a.1 == nD && m % a.2.1 == 0 && a.2.2 < a.2.1 && (a.2.2 + g.stack) % a.2.1 == r % a.2.1) &&
  inpsDistinct c1.pre && inpsDistinct c2.pre &&
  c1.pre.all (fun e => placeOk g nD (!·.out) e.1 && (e.2.inp?.isSome || (pre1 g nD).contains e)) &&
  c1.post.all (fun e => placeOk g nD (fun _ => false) e.1) &&
  c2.pre.all (fun e => placeOk g nD (fun a => a.out || !g.alias) e.1 &&
    (e.2.inp?.isSome || (e.1.own nD && (c2.known k1 e.2).clean nD && c2.known k1 e.2 == k1 e.1))) &&
  c2.post.all (fun e => placeOk g nD (·.out) e.1) &&
  c2.known k1 c2.exit == .init (.reg link) &&
  k2 (.reg spLoc) == .ptr nD (BitVec.ofNat 64 g.stack) &&
  (calleeSaved ++ g.kept).all (fun l => k2 (.reg l) == atCall g nD (.reg l)) &&
  (!g.clears || c1.post.all (fun e => !e.1.own nD || e.1 == .reg ret || (k2 e.1).clean nD) &&
    c2.post.all (fun e => !e.1.own nD || e.1 == .reg ret || (c2.known k1 e.2).clean nD)) &&
  (g.cells nD false c1.pre).all (·.1.all (·.inp?.isSome)) &&
  (g.cells nD true c2.post).all (·.1.all (·.pure)) &&
  (c1.post ++ c2.post).all fun e => match e.1 with | .reg l => l < Loc.count | _ => true

def wiring (g : Sig) (nD : Nat) (c1 c2 : Contract) (n : Nat) : Wiring :=
  ⟨(List.range n).map fun i => (Isa.wire g nD c1 c2 i).data, g.cells nD false c1.pre, g.cells nD true c2.post,
    ((c2.post.lookup (.reg ret)).getD .any).data⟩

end Isa.A64
