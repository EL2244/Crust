import Authority.ApprovalTables.AesTable
/-! The approval's table, generated: three AES blocks under z, seven under k. Nothing is proved of it; ApTab.test runs on it. -/
namespace ByteValidator
deriving instance DecidableEq for ApTab
namespace ApprovalTable
def xor (a b : Fm) : Fm := addF (a.length + b.length) a b
def dbl (a : Fm) : Fm := a.map fun t => (t.1, xt t.2)
/-- The input forms by gate, and the shared boxes so far. -/
abbrev M := StateM (Array Fm × Std.HashMap Fm Nat)
/-- Gate g, or the next by first use; the last counted box takes slot 571, whose own box is dropped. -/
def box (x : Fm) (g : Option Nat) : M Fm := fun (a, h) => if g = some 571 then ([], a, h) else
  let u := g.getD (h.getD x (1920 + h.size)); let v := if u = 2112 then 571 else u
  ([(v, 1), (2176, 0x63)], a.set! v x, if g = none then h.insert x u else h)
def keys (k : Nat) : M (Array Fm) := (List.range 240).foldlM (fun w i => if i < 32 then pure (w.push [(2112 + 32 * k + i, 1)]) else do
  let t := w[if i % 32 < 4 then i - i % 4 - 4 + (i + 1) % 4 else i - 4]!
  let t ← if i % 16 < 4 then box t none else pure t
  pure (w.push (xor (if i % 32 = 0 then xor t [(2176, .ofNat _ (2 ^ (i / 32 - 1)))] else t) w[i - 32]!))) #[]
def enc (w : Array Fm) (q j : Nat) : M (Array Fm) := (List.range' 1 14).foldlM (fun s r => do
  let b ← (List.range 16).mapM fun i => box s[i]! (if r < 3 then none else some (192 * q + 16 * (r - 3) + i))
  pure (tab 16 fun i => let t := fun e => b[5 * (i - i % 4 + (i + e) % 4) % 16]!
    xor w[16 * r + i]! (if r = 14 then t 0 else xor (dbl (xor (t 0) (t 1))) (xor (t 1) (xor (t 2) (t 3))))))
  (tab 16 fun i => if i % 4 = 0 ∧ j.testBit (i / 4) then xor w[i]! [(2176, 1)] else w[i]!)
def forms : Array Fm := let (s, a, _) := (do
    let z ← keys 0; let k ← keys 1; (List.range 10).mapM fun q => if q < 3 then enc z q q else enc k q (q - 3) : M _) (.replicate 2112 [], ∅)
  a ++ tab 448 fun n => let i := n / 16; if n % 64 = 63 then [] else s[if i % 4 = 0 then 3 + i / 4 else i % 4 - 1]![n % 16]!
end ApprovalTable
def ApTab.can (hm : Str) : ApTab := ⟨2112, 2176, ApprovalTable.forms.map Fm.toN, tab 28 (· / 4), tab 28 fun i => if i % 4 = 0 then NOL else i % 4 - 1 + i / 4, hm⟩
end ByteValidator
