import Validator.WordsAndItems
import LedgerRules.RegistryEndService
import Allocator.AllocatorAdvice
/-! Advice, read off words; it enters no theorem but through tests. -/
namespace ReadStatement
open CompiledCircuits CompiledCircuits.DerivationTables RecursiveGate
/-- the advice, wide controls, node layouts, the service's -/
structure Adv where
  d : AdP
  e : DerivationTables.AdC
  ct : Nat → LedgerRules.BackendDecider.CarryBlocks.Ct
  a : Nat → RecursiveVerifier.NodeText.S → GenericNodeText.AdC
  sv : AdQ
namespace AdviceLayout
deriving instance Hashable for Opc
deriving instance BEq, Hashable for Op
abbrev FM := StateM (Std.HashMap Op Nat × Array Op)
def put (p : Op) : FM (List Nat) := modifyGet fun (m, a) => match m[p]? with | some r => ([r], m, a) | none => ([a.size], m.insert p a.size, a.push p)
/-- registers of a term; equal ops share one -/
def regs : Tm → FM (List Nat)
  | .nil => pure []
  | .cons h t => do let a ← regs h; let b ← regs t; pure (a.headD 0 :: b)
  | .app o a => do put (.app o (← regs a))
  | .out j t => do put (.out j ((← regs t).headD 0))
def flat (s : Stm) (pc : List Nat) : Prog := let f := fun l : List Tm => l.mapM fun t => (·.headD 0) <$> regs t
  let (y, _, a) := (do pure (← f s.zs, ← f s.pub, ← f s.port) : FM _).run ({}, #[]); ⟨a, y.1, y.2.1, y.2.2.zip pc⟩
open GenericNodeText.AllocatorAdvice in
/-- the advice for the text of node i -/
def node (i : Nat) (b : ByteArray) (F : List Nat) (x : RecursiveVerifier.NodeText.S) : GenericNodeText.AdC := let V := (place x b 0).1; let pk := fun u => if V[u]! = 0 then vr 168 else GenericNodeText.AllocatorAdvice.form V[u]!; let ids := (kids (S := shpR) i).toArray
  let var := fun u => if u < 99000 ∧ 500 ≤ u % 1000 then pk u else if u < 99000 ∧ u % 1000 = 0 ∧ 0 < u then (ids.getD (u / 1000 - 1) []).zipIdx.foldr (fun z a => add (scl (.ofNat 64 z.1) (pk (u + 500 + z.2))) a) []
    else if 300 ≤ u ∧ u < 304 ∧ (i = 65 ∨ wide i) then vr (F.getD (u - 300) 0) else GenericNodeText.AllocatorAdvice.form (V.getD u 0)
  let f := fun u => ((var u).getLastD (0, 0)).1 / 256 + CompiledCircuits.wd b 1
  ⟨var, fun | .app (.cst c) _ => f c.toNat | t => first f (max 1 (CompiledCircuits.wd b 5)) t, fun s pc => let p := flat s pc
    let bl := p.ops.map fun | .app (.call ..) a | .app (.node _) a | .app .alu a => (match p.ops[a.getLastD 0]! with | .app (.cst c) _ => V.getD c.toNat 0 / 512 | _ => 0) | _ => 0
    (p, (bl.getD · 0))⟩
variable (b : ByteArray)
abbrev RM := StateM Nat
def n : RM Nat := modifyGet fun i => (wn b i, i + 1)
def arr {α} (f : RM α) : RM (Array α) := do (Array.range (min (← n b) b.size)).mapM fun _ => f
def lst {α} (f : RM α) : RM (List α) := (·.toList) <$> arr b f
def kv : RM Kv := lst b do pure (← n b, .ofNat 64 (← n b))
def tbl {α} (f : RM α) (z : α) : RM (Nat → α) := do let m : Std.HashMap Nat α := .ofArray (← arr b do pure (← n b, ← f)); pure (m.getD · z)
def op : RM Op := do
  let t ← n b; let x ← n b; let a ← lst b (n b)
  pure (if t = 20 then .out x (a.headD 0) else .app (match t with
    | 0 => .var x | 1 => .bit x | 2 => .cst (.ofNat 64 x) | 3 => .xor | 4 => .sc (.ofNat 64 x) | 5 => .dot | 6 => .gate | 7 => .not | 8 => .isz | 9 => .tst x
    | 10 => .call (x % 256) (x / 256 % 256) (x / 65536 = 1) | 11 => .node x | 12 => .alu | 13 => .fdot | 14 => .bits | 15 => .dig x | 16 => .bit1 x | 17 => .tri x | 18 => .band | _ => .ext x) a)
def ad : RM Ad := do
  let p : Prog := ⟨← arr b (op b), ← lst b (n b), ← lst b (n b), ← lst b do pure (← n b, ← n b)⟩
  let v ← tbl b (kv b) []; let k ← arr b (n b); let f ← tbl b (kv b) []; pure (p, ⟨v, (k.getD · 0), fun r j => f (64 * r + j)⟩)
def adq : RM AdQ := do pure ⟨← ad b, ← ad b, ← ad b, ← tbl b (n b) 0, ← tbl b (n b) 0⟩
def kv3 {α} (f : Nat → Kv → Kv → Kv → α) : RM (List α) := lst b do pure (f (← n b) (← kv b) (← kv b) (← kv b))
/-- b: a table of offsets, then the parts; part 128 i + j belongs to circuit i and is read when asked -/
def parts {α} (f : RM α) : Array (Thunk α) := (Array.range 8448).map fun j => .mk fun _ => f.run' (wn b j)
def pt {α} [Inhabited α] (t : Array (Thunk α)) (i j : Nat) : α := (t.getD (128 * i + j) (.pure default)).get
instance : Inhabited Lay := ⟨⟨fun _ => [], fun _ => 0, fun _ _ => []⟩⟩
instance : Inhabited Prog := ⟨⟨#[], [], [], []⟩⟩
instance : Inhabited AdQ := ⟨⟨default, default, default, id, id⟩⟩
def cols (r : RowChecker.Row) : List Nat := (r.c ++ r.ps.flatMap fun p => p.1 ++ p.2).map (·.1)
end AdviceLayout
open AdviceLayout in
def adv (F : Fl) (b : ByteArray) : Option Adv := let A := parts b (ad b); let Q := parts b (adq b); let S := parts b (tbl b (pure true) false)
  let D := parts b (kv3 b fun _ => Dv.tri); let G := parts b (kv3 b fun t => if t = 0 then Dw.neg else .sum); let C := (Array.range 3).map fun j => Thunk.mk fun _ => LedgerRules.BackendDecider.CarryBlocks.ctAdv (F.b (16 + j))
  some ⟨⟨(pt A · 0), (pt A · 1), fun i j => (pt A i (2 + 2 * j), pt A i (3 + 2 * j)), pt Q 5 6, 1000000, fun _ => default, (pt S · 7),
      fun i r => let y := F.b i; wn y 4 = 0 || (cols r).all (· / 256 < wn y 5 + 40 * 2 ^ min (wn y 4) 13) || (cols r).any (pt S i 8),
      fun _ r => (cols r).all fun x => x % 256 < 188 || 193 < x % 256, fun i j => pt A i (16 + j)⟩,
    ⟨(pt A · 9), (pt A · 10), (pt A · 11), (pt D · 12), (pt G · 13), pt Q 1 6, 1000000⟩,
    fun i j => (C.getD (i - 16) (.pure {})).get.get? j, fun i => node i (F.b i) (pc (pt A i 0)), pt Q 3 6⟩
end ReadStatement
