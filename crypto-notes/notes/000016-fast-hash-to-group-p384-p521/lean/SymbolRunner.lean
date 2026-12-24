import Spec.SymbolAsm
import Isa.Text

/-! Ties between `code/c/symbol.c` and its model, on lines of standard input.

    symbol-runner          answers the input of code/c/test/symbol.c with the same output
    symbol-runner x86      finds the steps in a disassembly, one instruction a line, and fails unless each is the
    symbol-runner a64      sequence of Spec/SymbolAsm.lean on different registers
    symbol-runner lanes -/
open Symbol Symbol.Asm Isa

def hex (s : String) : Nat :=
  s.foldl (fun n c => 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

def show' (l : List Word) : String := String.join (l.map fun x => " " ++ String.ofList (Nat.toDigits 16 x.toNat))

def split (x base n : Nat) : List Word := (List.range n).map fun i => .ofNat 64 (x / 2 ^ (base * i) % 2 ^ base)

/-- The counts of `F` with the modulus `m`. -/
def modulo (F : Field) (m : Nat) : Field :=
  let w : Word := .ofNat 64 m
  { F with inv := -(Nat.repeat (fun i => i * (2 - w * i)) 5 w) &&& LOW60, p := split m 60 F.limbs }

/-- The lines after each pass. -/
def trace (invert : Bool) (F : Field) (z : Run) : List String :=
  ((List.range' 1 F.passes).scanl (pass invert F) z).tail.zipIdx.map fun (z, i) =>
    s!"pass {i + 1}{show' [z.w.a, z.w.g, z.w.c, z.w.s, z.w.t, z.turns]} f{show' z.f} g{show' z.g}" ++
      if invert then s!" d{show' z.d} e{show' z.e}" else ""

def answer (line : String) : List String :=
  match line.splitOn " " with
  | ["step", a, g, c, s, t] =>
    let w (x : String) : Word := .ofNat 64 (hex x)
    let r := step ⟨w a, w g, w c, w s, w t⟩
    ["step" ++ show' [r.a, r.g, r.c, r.s, r.t]]
  | bits :: op :: x :: y :: m =>
    let F := if bits = "521" then P521 else P384
    let F := match m with
      | [m] => modulo F (hex m)
      | _ => F
    let x := split (hex x) 64 F.words
    let y := split (hex y) 64 F.words
    if op = "1" then trace false F (start x F) ++ ["out" ++ show' [isSquare x F]]
    else if op = "2" then
      let r := isSquare2 x y F
      ((trace false F (start x F)).zip (trace false F (start y F))).flatMap (fun (a, b) => [a, b]) ++
        ["out" ++ show' [r.1, r.2]]
    else
      let r := invertIsSquare x F
      trace true F { start x F with d := split 0 60 F.limbs |>.map PUT, e := split 64 60 F.limbs |>.map PUT } ++
        ["out" ++ show' (r.1 :: r.2)]
  | _ => ["?"]

/-- The registers that the operands have if a step begins with these instructions. -/
def guess (l : List (Option Core.Instr)) : Name → Nat :=
  let op (i j : Nat) : Nat := match (l.getD i none).bind (·.ops[j]?) with
    | some (.r n _) => n
    | _ => 99
  let three (i : Nat) : Nat × Nat × Nat := match (l.getD i none).map Core.Instr.mn with
    | some (.a (.logic _ _ _ _ d n (.reg m ..))) | some (.a (.csel _ _ d n m _)) => (d, n, m)
    | some (.a (.bitfield _ _ d n ..)) => (d, n, 99)
    | _ => (99, 99, 99)
  if (three 1).1 = 99 then fun
    | .z => op 0 0 | .c => op 0 1 | .i => op 1 0 | .t => op 2 0 | .a => op 2 1 | .p => op 4 0 | .g => op 7 0
    | .o => op 8 0 | .zero => op 9 1 | .s => op 15 0 | _ => 99
  else fun
    | .p => (three 1).1 | .a => (three 1).2.1 | .c => (three 1).2.2 | .h => (three 3).1 | .g => (three 3).2.1
    | .n => (three 6).1 | .t => (three 7).1 | .i => (three 9).2.1 | .s => (three 11).1 | _ => 99

/-- Is this the text of a step? The parser leaves `x18` to the platform, so it gets the name of a free register. -/
def isStep (arm : Bool) (lines : List String) : Bool :=
  if arm then
    let free := (["x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28"].find? fun r =>
      lines.all fun s => !s.contains r).getD "?"
    let code := lines.map fun s =>
      (A64.parseRaw (s.replace "x18" free).toList >>= (·.resolve fun _ => throw "symbol")).toOption
    code = (a64 (guess code)).map some ∧ Apart (guess code) a64Names 31
  else
    let code := lines.map fun s => (X86.parseInstrATT s).toOption
    code = (x86 (guess code)).map some ∧ Apart (guess code) x86Names 16

/-- The steps on vectors, and the instructions that mark one. -/
def laneSteps (lines : List String) : Nat × Nat :=
  let marks := lines.zipIdx.filterMap fun (s, i) => if s.startsWith "vpternlogq $0xca" then some i else none
  let step (i : Nat) : Bool :=
    let code := ((lines.drop (i - 7)).take 12).map fun s => (X86.parseInstrATT s).toOption
    let op (i j : Nat) : Nat := match (code.getD i none).bind (·.ops[j]?) with
      | some (.v n _) => n
      | _ => 99
    let ρ : Name → Nat := fun
      | .o => op 0 0 | .g => op 0 1 | .one => op 0 2 | .z => op 1 0 | .c => op 1 1 | .zero => op 2 1 | .n => op 4 0
      | .a => op 5 2 | .ones => op 9 2 | .t => op 10 0 | .s => op 11 0 | _ => 99
    code = (lanes ρ).map some ∧ Apart ρ laneNames 16
  (marks.countP step, marks.length)

/-- The number of steps, and of the instructions that mark one: `cmovb`, and `ccmp` with the flags 8. -/
def steps (arm : Bool) (lines : List String) : Nat × Nat :=
  let marks := lines.zipIdx.filterMap fun (s, i) =>
    if (if arm then s.startsWith "ccmp" ∧ s.contains "#0x8" else s.startsWith "cmovb ") then some i else none
  let step (i : Nat) := if arm then isStep arm ((lines.drop (i - 5)).take 12) else isStep arm ((lines.drop (i - 12)).take 16)
  (marks.countP step, marks.length)

def main (args : List String) : IO UInt32 := do
  let lines := ((← (← IO.getStdin).readToEnd).splitOn "\n").filter (· ≠ "")
  if let [arch] := args then
    let (found, marks) := if arch = "lanes" then laneSteps lines else steps (arch = "a64") lines
    IO.println s!"{found} steps, {marks} marks"
    return if found = marks ∧ found > 0 then 0 else 1
  let out ← IO.getStdout
  for line in lines do
    for l in answer line do out.putStrLn l
  return 0
