import Isa.A64.Parse
import Isa.X86.DiffTest
/-!
# Differential test of the AArch64 model

'difftest64 FORMS < records' reads what a processor did ('test/a64/run.c') and compares it with 'Micro.step':
the general registers, the stack pointer, the flags, FPCR, FPSR, the 128 bits of each vector register, the buffer,
the next address and faults.  Without a vector length (`difftest64 FORMS VL` with VL 128 or 256), lanes 2 and 3 of the
vector registers, which the model clears on each write (the upper bits of an SVE register), are not compared, since the
harness then neither sets nor reads them; with one, whole SVE registers and the predicates are compared.  With a third argument any, the forms are read for any length.
-/
namespace Isa.A64.DiffTest
open Core X86 X86.DiffTest

/-- The locations that the record holds for AArch64. -/
def compared (vl l : Nat) : Bool :=
  (16 ≤ l && l ≤ 20) || l == spLoc || l == fpsrLoc || l == ditLoc ||
  (32 ≤ l && l < 288 && ((l - 32) % 8 < max 2 (vl / 64) || ((l - 32) % 8 == 7 && l < Loc.v 31 0) ||
    (vl != 0 && (l - 32) % 8 == 4 && l < Loc.v 16 0)))

def compare (vl : Nat) (μ : Micro) (r : ByteArray) : List String :=
  let buf := word r 5
  let sym := symbols r
  let byte := fun (at_ o : Nat) => BitVec.ofNat 8 (r.get! (8 * at_ + o)).toNat
  let s : State := { reg := fun l => word r (8 + l), rip := word r 2
                     mem := fun a => if (a - buf).toNat < 1024 then byte 296 (a - buf).toNat else 0 }
  let faulted := word r 1 == 1
  match μ.step sym (word r 3) (fun l => word r (424 + l)) s with
  | none => if faulted then [] else [stricter]
  | some (s', e) =>
    if e.size ≠ 0 ∧ (e.addr - buf).toNat + e.size > 1024 then (if faulted then [] else [if μ.leaks.isEmpty then "the model leaves the buffer" else stricter]) else   -- a load under a predicate is taken whole
    if faulted then ["the processor faults, the model doesn't"] else
    let regs := (List.range 288).filterMap fun l =>
      if !compared vl l ∨ s'.reg l == word r (424 + l) then none
      else some s!"loc {l}: was {hex (s.reg l)} model {hex (s'.reg l)} processor {hex (word r (424 + l))}"
    let mem := (List.range 1024).filterMap fun o =>
      let near := e.isStore ∧ (e.addr - buf).toNat ≤ o + 8 ∧ o < (e.addr - buf).toNat + e.size + 8
      if (if near then s'.mem (buf + BitVec.ofNat 64 o) == byte 712 o
          else r.get! (8 * 296 + o) == r.get! (8 * 712 + o)) then none else some s!"byte {o} (address at {(e.addr - buf).toNat})"
    regs ++ mem ++ (if s'.rip == word r 6 then [] else ["next address"])

def look (n : String) : P (Sym × Nat) :=
  if n == "." then pure (Sym.code 0, 0) else if n == "T" then pure (Sym.code 1, 0) else if n == "D" then pure (Sym.data 0, 0)
  else throw s!"symbol {n}"

def main (args : List String) : IO UInt32 := do
  let vl := (args[1]?.bind (·.toNat?)).getD 0
  let lines := (← IO.FS.lines args[0]!).map (·.trimAscii.toString) |>.filter fun l => l ≠ "" ∧ !l.startsWith "#"
  let μs := lines.map fun l => do
    let i ← (← A64.parseRaw l.toList (if args[2]? == some "any" then anyVl else vl)).resolve look
    match Core.sem i with
    | some μ => pure (i, μ)
    | none => throw "no meaning"
  for (l, μ) in lines.zip μs do
    if let .error e := μ then IO.println s!"NOT MODELLED {l}: {e}"
  let h ← IO.getStdin
  let mut ran : Array Nat := .replicate lines.size 0
  let mut bad := ran
  let mut faults := ran
  let mut strict := ran
  let mut absent := 0
  repeat
    let r ← readN h 6720
    if r.size < 6720 then break
    let f := (word r 0).toNat
    if word r 1 == 2 then absent := absent + 1; IO.println s!"ABSENT {lines[f]!}"; continue
    ran := ran.modify f (· + 1)
    if word r 1 == 1 then faults := faults.modify f (· + 1)
    let d := match μs[f]! with
      | .ok x => both (compare vl · r) x r
      | .error _ => []
    if d == [stricter] then
      if strict[f]! < 1 then IO.println s!"STRICTER {lines[f]!}"
      strict := strict.modify f (· + 1)
    else if !d.isEmpty then
      if bad[f]! < 1 then IO.println s!"DIFF {lines[f]!}: {d.take 3}"
      bad := bad.modify f (· + 1)
  let nbad := (bad.filter (· > 0)).size
  let allFault := (List.range lines.size).filter fun f => ran[f]! > 0 ∧ faults[f]! == ran[f]!
  for f in allFault do IO.println s!"ONLY FAULTS {lines[f]!}"
  IO.println s!"forms {lines.size}, run {(ran.filter (· > 0)).size}, absent {absent}, not modelled {(μs.filter (!·.isOk)).size}, states {ran.foldl (· + ·) 0}, of them faults {faults.foldl (· + ·) 0}, model stricter {strict.foldl (· + ·) 0}, forms with differences {nbad}"
  return if nbad == 0 then 0 else 1

end Isa.A64.DiffTest
