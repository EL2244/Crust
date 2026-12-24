import Isa.X86.Parse
import Isa.Run
/-!
# Differential test of the instruction model

`difftest FORMS < records` reads what a processor did (`test/x86/run.c`) and compares it with `Micro.step`:
all registers, flags (but those the model leaves unspecified), the buffer, the next address and faults.  A form with a symbol is run a second time, with an offset in its place.
-/
namespace Isa.X86.DiffTest
open Core

def word (b : ByteArray) (i : Nat) : W := Id.run do
  let mut a : UInt64 := 0
  for j in [0:8] do a := a ||| (b.get! (8 * i + j)).toUInt64 <<< (8 * j).toUInt64
  return a.toBitVec

def hex (w : W) : String := w.toHex

partial def readN (h : IO.FS.Stream) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size == n then return acc
  let c ← h.read (USize.ofNat (n - acc.size))
  if c.isEmpty then return acc else readN h n (acc ++ c)

def stricter : String := "the model faults, the processor doesn't"

def symbols (r : ByteArray) : Sym → W := fun | .code 0 => word r 2 | .code _ => word r 4 | .data _ => word r 5 + 512

/-- The instruction with its symbols as offsets from the following instruction, if it has any. -/
def byOffset (i : Instr) (r : ByteArray) : Option Instr :=
  let ops := i.ops.map fun
    | .label s => .rel (symbols r s - word r 3)
    | .mem m => match m.sym with
      | some s =>
        let pages := (symbols r s &&& ~~~0xfff) - (word r 3 - 4 &&& ~~~0xfff) - 4      -- adrp counts whole pages from its own address
        .mem { m with sym := none, rel := true, disp := if (i.mn matches .a (.adrp _)) then pages else m.disp + symbols r s - word r 3 }
      | none => .mem m
    | o => o
  if ops == i.ops then none else some { i with ops }

/-- The differences of the instruction, or else those of the same by offsets. -/
def both (compare : Micro → List String) (x : Instr × Micro) (r : ByteArray) : List String :=
  match compare x.2, byOffset x.1 r with
  | [], some j => ((sem j).elim ["no meaning"] compare).map ("by offset: " ++ ·)
  | d, _ => d

/-- Differences between the model and one record. -/
def compare (μ : Micro) (r : ByteArray) : List String :=
  let buf := word r 5
  let sym := symbols r
  let byte := fun (at_ o : Nat) => BitVec.ofNat 8 (r.get! (8 * at_ + o)).toNat
  let s : State := { reg := fun l => word r (8 + l), rip := word r 2
                     mem := fun a => if (a - buf).toNat < 1024 then byte 296 (a - buf).toNat else 0 }
  let faulted := word r 1 == 1
  -- floating point: values are compared for all operands; where the model sees zeros and normal numbers
  -- only, the processor must not have flagged an invalid, subnormal, overflowing or underflowing case
  let plain := μ.sets.filterMap (Vec.plain ·.2)
  let μ := if plain.isEmpty then μ else { μ with require := [] }
  if !plain.isEmpty ∧ (word r 7 >>> 8) &&& 0x1f != 0 ∧ (Micro.step { μ with require := plain } sym (word r 3) (fun _ => 0) s).isSome then
    [s!"a floating-point flag was raised: {hex (word r 7)} {plain.length} {μ.sets.take 2 |>.map fun p => hex (word r (424 + p.1))}"] else
  -- an instruction that repeats itself is run to its end; its accesses count as one
  let once := μ.step sym (word r 3) (fun l => word r (424 + l))
  let again := fun (x : Option (State × Event)) => x.bind fun (s', e) =>
    if s'.rip == word r 2 then (once s').map fun (s'', e') => (s'', { e with size := e.size + e'.size }) else x
  match (List.range 64).foldl (fun x _ => again x) (once s) with
  | none => if faulted then [] else [stricter]
  | some (s', e) =>
    if e.size ≠ 0 ∧ (e.addr - buf).toNat + e.size > 1024 then (if faulted then [] else [stricter]) else
    if faulted then ["the processor faults, the model doesn't"] else
    let regs := (List.range 288).filterMap fun l =>
      if 21 ≤ l ∧ l < 24 ∨ (word r 7 &&& 1 == 0 ∧ 24 ≤ l ∧ (l < 32 ∨ 160 ≤ l ∨ 4 ≤ l % 8)) ∨ s'.reg l == word r (424 + l) then none
      else some s!"loc {l}: was {hex (s.reg l)} model {hex (s'.reg l)} processor {hex (word r (424 + l))}"
    let mem := (List.range 1024).filterMap fun o =>
      let near := e.isStore ∧ (e.addr - buf).toNat ≤ o + 8 ∧ o < (e.addr - buf).toNat + e.size + 8
      if (if near then s'.mem (buf + BitVec.ofNat 64 o) == byte 712 o
          else r.get! (8 * 296 + o) == r.get! (8 * 712 + o)) then none else some s!"byte {o} (address at {(e.addr - buf).toNat})"
    regs ++ mem ++ (if s'.rip == word r 6 then [] else ["next address"])

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines args[0]!).map (·.trimAscii.toString) |>.filter fun l => l ≠ "" ∧ !l.startsWith "#"
  let look := fun n => if n == "." then pure (Sym.code 0, 0) else if n == "T" then pure (Sym.code 1, 0) else if n == "D" then pure (Sym.data 0, 0) else throw s!"symbol {n}"
  let μs := lines.map fun l => do
    let i ← (← parseRaw true l.toList).resolve look
    match sem i with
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
      | .ok x => both (compare · r) x r
      | .error _ => []
    if d == [stricter] ∧ ["{%k", "ldmxcsr"].any fun x => (lines[f]!.splitOn x).length > 1 then   -- masked accesses are taken whole; AMD has bit 17 of MXCSR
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

end Isa.X86.DiffTest
