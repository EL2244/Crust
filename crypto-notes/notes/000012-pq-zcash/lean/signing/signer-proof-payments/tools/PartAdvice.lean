import tools.Parts
/-! The advice for the parts of the circuits, read from the files a.ID. -/
namespace Tools
open CompiledCircuits CompiledCircuits.PaymentCircuits
structure Adv where
  (first copies : Nat)
  part : Std.HashMap String Ad
  map : HiddenVerifierText.Map
def noAd : Ad := (⟨#[], [], [], []⟩, ⟨fun _ => [], fun _ => 0, fun _ _ => []⟩)
def adv : Rd Adv := do
  let f ← word; let n ← word
  let l ← many do let s := String.ofList ((← many word).toList.map Char.ofNat); let p ← prog; pure (s, p, ← lay)
  let b := Std.HashMap.ofList (← many do pure (← word, ← word)).toList; let w := Std.HashMap.ofList (← many do pure (← word, ← word)).toList
  pure ⟨f, n, .ofList l.toList, ⟨(b.getD · 0), (w.getD · 0)⟩⟩
def Adv.get (a : Adv) (s : String) : Ad := a.part.getD s noAd
/-- a repeated part in copy j -/
def Adv.copy (a : Adv) (s : String) (j : Nat) : Ad := let (p, L) := a.get s; let c := fun x => if x / 256 < a.first then x else x + 256 * j; let f := fun (v : Kv) => v.map fun e => (c e.1, e.2)
  ({ p with port := p.port.map fun x => (x.1, c x.2) }, ⟨fun i => f (L.var i), fun r => L.blk r + j, fun r k => f (L.f r k)⟩)
def Adv.inner (a : Adv) : AdQ := ⟨a.get "file", a.get "whole", a.get "pure", a.map⟩
/-- lone products take the lane of F; the names of the variables are those of joint.rs -/
def Adv.chk (a : Adv) : AdR := ⟨a.get "list", a.get "sig0", pc (a.get "sig0"), fun _ => true, fun g j i => (g * 512 + j) * 256 + i⟩
variable [S : Shp] (a : Nat → Adv)
/-- f, v, xb: the frames, the layouts of the children's verifiers and the wide blocks with a second output half -/
def adP (f : Nat → Ad) (v : Nat → Lay) (xb : Nat → Nat → Bool) : AdP where
  f := f
  a i := (a i).get "app"
  w i := (a i).chk
  q := (a 5).inner
  j := free
  v := v
  xb := xb
  k1 _ _ := true
  k2 _ _ := true
  part i n := let k := (kids i).length; if n = 0 then (a i).get "join" else if n ≤ k then (a i).copy "kid" (n - 1) else if n = k + 1 then (a i).get "end" else (a i).copy "slots" (n - k - 2)
def adC : PaymentCircuits.AdC := ⟨fun i => (a i).get "glue", fun i => (a i).get "open", fun i => (a i).get "file", fun _ => [], fun _ => [], (a 1).inner, free⟩
def readAdv (dir : String) (i : Nat) : IO Adv := do
  let p := s!"{dir}/a.{i}"; if !(← System.FilePath.pathExists p) then return ⟨0, 1, {}, ⟨id, id⟩⟩
  pure ((adv.run (← IO.FS.readBinFile p)).run 0).1
end Tools
