import Isa.Fetch
/-! Runs the model on bytes for test/bytes. describe ARCH: the instructions of the input that read and write only what the steppers hold.
sweep ARCH K N: part K of N of the strings that the decoder accepts, described. step ARCH [flip|off]: one step on each case of the input; with flip the model
reads another instruction, one bit away, and with off it reports another address. -/
open Isa Isa.Core

def unhex (s : String) : Nat := s.foldl (fun n c => 16 * n + if c ≥ 'a' then c.toNat - 87 else c.toNat - 48) 0
def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def spell (w n : Nat) : String := String.join ((List.range n).map fun k => (hex (256 + w >>> (8 * k) % 256)).drop 1 |>.toString)
def word (s : String) : Nat := let n := s.length / 2; (List.range n).foldl (fun a k => 256 * a + unhex s >>> (8 * k) % 256) 0

/-- Data lie at 0x10000 (8 kB), code at 0x12000. -/
def code : W := 0x12000
def memory (arm : Bool) (w n : Nat) (a : W) : Byte :=
  let a := a.toNat
  .ofNat 8 (if a < 0x12000 then (if a % 8 < 5 ∨ a / 64 % 2 = 0 then a * 167 + a / 256 * 13 + 5 else 0)
    else if a < 0x12000 + n then w >>> (8 * (a - 0x12000)) else if arm then 0xd4200000 >>> (8 * (a % 4)) else 0xcc)
def fetch (arm : Bool) := if arm then A64.fetch else X86.fetch
def count (arm : Bool) := if arm then 32 else 16
def gen (arm : Bool) (k : Nat) : Loc := if !arm then k else if k = 31 then A64.spLoc else A64.xLoc k
def flags (arm : Bool) : List (Loc × Nat) := if arm then [(.of, 0), (.cf, 1), (.zf, 2), (.sf, 3)] else [(.cf, 0), (.zf, 6), (.sf, 7), (.of, 11)]
def held (arm : Bool) (l : Loc) : Bool :=
  if l < 32 then !arm && l < 16 || 16 ≤ l && l < 20 else (l - 32) % 8 < 2 && (l - 32) / 8 < count arm || arm && (l == A64.spLoc || (l - 32) % 8 == 7 && l < .v 31 0)
def upper (arm : Bool) (l : Loc) : Bool := 32 ≤ l && (l - 32) / 8 < count arm && 2 ≤ (l - 32) % 8 && (!arm || (l - 32) % 8 < 4)
def reads : E → List Loc
  | .src (.loc l) => [l]
  | .op _ a b c => reads a ++ reads b ++ reads c
  | .sel x alts => reads x ++ alts.filterMap fun | .loc l => some l | _ => none
  | _ => []

/-- The instruction, its effect and the next address, if the steppers hold all that it uses. -/
def usable (arm : Bool) (w n : Nat) : Option (Instr × Micro × W) := do
  let (i, next) ← (fetch arm (memory arm w n)).code code
  let μ ← sem (i.seenBy [])
  let to := match μ.next with | .fall => [] | .jump t => [t] | .branch c t => [c, t]
  let used := μ.sets.map (·.2) ++ μ.require ++ to ++ μ.acc.toList.flatMap fun x => x.addr :: x.store
  guard ((used.flatMap reads).all (held arm) ∧ μ.sets.all (fun p => held arm p.1 || upper arm p.1) ∧ μ.undef.all fun l => 16 ≤ l ∧ l < 20)
  pure (i, μ, next)
/-- The kind of instruction; the address as m:constant, then register:factor:width; the register of a target; self for a jump to itself. -/
def text (arm : Bool) (w : Nat) (i : Instr) (μ : Micro) (next : W) : String :=
  let shape : Operand → String
    | .r _ b => s!"r{b}" | .v _ b => s!"v{b}" | .imm _ => "i" | .k _ => "k" | .mem m => s!"m{m.size}{if m.index.isSome then "x" else ""}" | _ => "o"
  let bare (s : String) := String.ofList (((s.replace "Isa.A64." "").replace "0x" "").toList.filter fun c => c.isAlpha)
  let kind := match i.mn with
    | .a x => s!"{bare ((" ".intercalate (((reprStr x).split Char.isWhitespace).toList.map (·.toString) |>.filter fun t => !t.contains '#')))}{w >>> 30 % 4}{w >>> 22 % 4}"
    | x => (((reprStr x).splitOn ".").getLast!.replace ")" "") ++ "," ++ ",".intercalate (i.ops.map shape)
  let at_ (e : E) (l : Loc) (v : W) := e.eval (fun _ => 0) next (fun x => if x = l then v else 0) fun _ => 0
  let number (l : Loc) := (List.range (count arm)).find? (gen arm · = l)
  let address := μ.acc.toList.map fun x =>
    let d := at_ x.addr 0 0
    s!" m:{d.toNat}" ++ String.join ((reads x.addr).eraseDups.filterMap fun l => (number l).map fun r =>
      let c := at_ x.addr l 1 - d
      s!" {r}:{c.toNat}:{if at_ x.addr l (1 <<< 32) - d = c <<< 32 then "x" else if at_ x.addr l (1 <<< 31) - d = c <<< 31 then "u" else "s"}")
  let target := match μ.next with
    | .fall => ""
    | .jump t | .branch _ t => match (reads t).filterMap number with
      | [r] => s!" far:{r}"
      | _ => if at_ t 0 0 = code then " self" else ""
  kind ++ target ++ String.join address
def describe (arm : Bool) (w : Nat) : IO Unit := do
  let some (i, μ, next) := usable arm w 15 | return
  IO.println s!"{spell w (next - code).toNat} {text arm w i μ next}"

def mix (x : UInt64) : UInt64 := let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)
def tail (x : UInt64) : Nat :=
  match (x >>> 60).toNat with
  | 0 => 0 | 1 => 2 ^ 96 - 1 | 2 => 0x80 | 3 => 0x7f | 4 => 0x80000000 | 5 => 0x7fffffff | 6 => x.toNat % 64 | 7 => 0xffffe000 + x.toNat % 0x2000
  | _ => x.toNat + (mix x).toNat <<< 64
/-- x86-64: all prefixes, REX bytes and opcodes, and the fields of VEX and EVEX that select the instruction, each with ModRM bytes and registers drawn.
AArch64: all values of bits 10 to 31, each with four pairs of registers. -/
def sweep (arm : Bool) (k n : Nat) : IO Unit := do
  let mut x : UInt64 := 88172645463325252 + k.toUInt64
  let heads : Array (Nat × (Nat → List Nat)) := List.toArray <| if arm then [] else
    ([[], [0x66], [0xf2], [0xf3]].flatMap fun p => (List.range 17).flatMap fun rex => [[], [0x0f], [0x0f, 0x38], [0x0f, 0x3a]].flatMap fun m =>
      (List.range 256).map fun op => (64, fun _ => p ++ (if rex = 16 then [] else [0x40 + rex]) ++ m ++ [op])) ++
    ((List.range (8 * 256)).map fun j => (128, fun r => [0xc5, r % 32 * 8 ||| r / 32 % 2 * 0x78 ||| j / 256, j % 256])) ++
    ((List.range (3 * 16 * 256)).map fun j => let f := j / 256 % 16
      (128, fun r => [0xc4, r % 8 * 32 + j / 4096 + 1, f / 8 * 128 + (r / 8 % 16 * 8 ||| r / 128 % 2 * 0x78) + f % 8, j % 256])) ++
    ((List.range (3 * 8 * 3 * 256)).map fun j => let (f, l) := (j / 256 % 8, j / 2048 % 3)
      (64, fun r => [0x62, r % 8 * 32 + 16 + j / 6144 + 1, f / 4 * 128 + (r / 8 % 16 * 8 ||| r / 128 % 2 * 0x78) + 4 + f % 4, l * 32 + r / 256 % 2 * 16 + 8, j % 256]))
  let mut tried : Nat := 0
  for j in [0:heads.size] do
    let p := heads[j]!
    for _ in [0:if j % n = k then p.1 else 0] do
      x := mix x
      let h : List Nat := p.2 (x.toNat >>> 8)
      tried := tried + 1
      describe arm ((h.foldr (fun b a => b + 256 * a) 0 + (x.toNat % 256 + 256 * tail x) <<< (8 * h.length)) % 2 ^ 120)
  for g in [0:if arm then (2 ^ 22 - k + n - 1) / n else 0] do
    let h : Nat := g * n + k
    x := mix x
    let r := x.toNat
    for l in [r % 1024, r % 32 + 992, r % 32 * 32 + 31, h / 64 % 32 * 32 + r / 1024 % 32] do
      tried := tried + 1
      describe arm (1024 * h + l)
  IO.eprintln tried

/-- In: bytes, two unused fields, flags, general registers, vector registers. Out: next address, registers, changed bytes, then flags, the mask of those
that the model defines, address and size of the access; stop where the model faults or leaves the data. -/
def one (arm : Bool) (control : String) (line : String) : String := Id.run do
  let f := (line.splitOn " ").toArray
  let (n, len, w) := (count arm, f[0]!.length / 2, word f[0]!)
  let w := if control ≠ "flip" then some w else
    ((List.range (8 * len)).map fun j => w ^^^ 1 <<< ((j + w * 2654435761 >>> 9) % (8 * len))).find? fun v =>
      (usable arm v len).any fun y => y.2.2 = code + .ofNat 64 len ∧ (usable arm w len).any fun z => y.2.1 ≠ z.2.1
  let some w := w | return "stop"
  let some (_, μ, _) := usable arm w len | return "refused"
  let mut ρ : Array W := .replicate Loc.count 0
  for (l, b) in flags arm do ρ := ρ.set! l (.ofNat 64 (unhex f[3]! >>> b % 2))
  for k in [0:n] do
    let v := unhex f[4 + n + k]!
    ρ := ((ρ.set! (gen arm k) (.ofNat 64 (unhex f[4 + k]!))).set! (Loc.v k 0) (.ofNat 64 v)).set! (Loc.v k 1) (.ofNat 64 (v >>> 64))
  let s : State := ⟨(ρ.getD · 0), memory arm w len, code⟩
  let some (t, e) := stepM (fetch arm) [] (fun _ => 0) s | return "stop"
  let a := e.addr.toNat
  if e.size ≠ 0 ∧ (a < 0x10000 ∨ 0x12000 < a + e.size) then return "stop"
  let mut out := s!"ok {hex t.rip.toNat}"
  for k in [0:n] do out := out ++ " " ++ hex (t.reg (gen arm k)).toNat
  for k in [0:n] do out := out ++ " " ++ hex ((t.reg (.v k 0)).toNat + (t.reg (.v k 1)).toNat <<< 64)
  out := out ++ " m:"
  for j in [a:a + e.size] do
    let b := t.mem (.ofNat 64 j)
    if b ≠ s.mem (.ofNat 64 j) then out := out ++ s!"{hex j}={hex b.toNat},"
  let bits (g : Loc → Nat) := hex ((flags arm).map fun (l, b) => g l <<< b).sum
  s!"{out} | {bits fun l => (t.reg l).toNat} {bits fun l => if l ∈ μ.undef then 0 else 1} {a + if control = "off" then 1 else 0} {e.size}"

def lines (f : String → IO Unit) : IO Unit := do
  let inp ← IO.getStdin
  repeat
    let l ← inp.getLine
    if l.isEmpty then break
    f l.trimAscii.toString
def main : List String → IO Unit
  | ["describe", a] => lines fun l => do
    if (usable (a = "a64") (word l) (l.length / 2)).any (·.2.2 = code + .ofNat 64 (l.length / 2)) then describe (a = "a64") (word l) else IO.eprintln s!"refused {l}"
  | ["sweep", a, k, n] => sweep (a = "a64") k.toNat! n.toNat!
  | "step" :: a :: c => lines fun l => IO.println (one (a = "a64") (c.headD "") l)
  | _ => pure ()
