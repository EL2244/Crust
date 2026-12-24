import Isa.Abi
import Isa.Sym.ValidLemmas
/-! # Contracts of routines that take words in registers -/
namespace Isa
open Core X86

inductive Param where
  | word
  | buffer (size : Nat) (read written : Bool)
  deriving Repr, Inhabited

def Param.inputs : Param → Nat
  | .word => 1
  | .buffer n r _ => if r then n / 8 else 0

/-- Inputs are the words and the buffers that are read, in the order of the arguments, and then the return address;
results are the buffers that are written and then `rax`. -/
def routine (nD entry stack : Nat) (mx : Option W) (ps : List Param) (status : Bool) : Contract :=
  let cells (b n : Nat) := (List.range (n / 8)).map (Place.cell b)
  let ia := ps.zipIdx
  let ins := ia.flatMap fun
    | (.word, i) => [Place.reg (argReg i)]
    | (.buffer n r _, i) => if r then cells (nD + 1 + i) n else []
  let outs := (ia.flatMap fun | (.buffer n _ true, i) => cells (nD + 1 + i) n | _ => []) ++ if status then [.reg rax] else []
  { entry
    regions := ⟨nD, 0, stack, true⟩ :: ⟨nD, stack, stack + 8, false⟩ ::
      ia.filterMap fun | (.buffer n _ w, i) => some ⟨nD + 1 + i, 0, n, w⟩ | _ => none
    aligns := [(nD, 16, (24 - stack % 16) % 16)]
    pre := (.reg rsp, .ptr nD (BitVec.ofNat 64 stack)) :: (mx.toList.map fun v => (.reg Loc.mxcsr, .c v)) ++
      (ia.filterMap fun | (.buffer .., i) => some (.reg (argReg i), .ptr (nD + 1 + i) 0) | _ => none) ++
      (ins ++ [Place.cell nD (stack / 8)]).zipIdx.map fun e => (e.1, .inp e.2)
    post := outs.zipIdx.map (fun e => (e.1, .out e.2)) ++ (.reg rsp, .ptr nD (BitVec.ofNat 64 (stack + 8))) ::
      ((List.range Loc.count).filter fun l => !calleeSaved.contains l && l != rsp && !(status && l == rax)).map (fun l => (.reg l, .any)) ++
      (cells nD stack).map fun pl => (pl, .any)
    exit := .inp ins.length
    pub := [] }

/-- The words in the given cells count as results. -/
def Contract.havoc (c : Contract) (cells : List Place) : Contract :=
  { c with post := cells.zipIdx.map (fun e => (e.1, .out e.2)) ++ c.post, pub := [] }

end Isa
