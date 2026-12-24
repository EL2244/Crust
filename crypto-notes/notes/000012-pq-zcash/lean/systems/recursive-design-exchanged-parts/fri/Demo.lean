import Dials
import LedgerRules.Wallet
/-! The premises of end_mixed, end_poseidon, evaluated on oMA 2, oMA 3, oPA 4 with a toy C: mint, spend under an account with the avk of the chosen settings, pay + sig + rl + wrap, the node accepts, calls clean.
    At the chosen dials the note is young (no read); at short epochs (lgE = 1, L = 0, lag = 0, other dials as chosen) one read is live. mat, frc, frm only store words (identity).
    This file is a test, run as compiled code with unsafe casts. No theorem depends on it. -/
namespace LedgerRules.TenWordLedger.Demo
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
deriving instance DecidableEq for PC
@[noinline] def ofA (a : Array F) (i : Fin 10) : F := a.getD i 0
unsafe def mat (x : Wd) : NonScalar := unsafeCast (ofA (Array.ofFn x))
def num (x : Wd) : Nat := hor (2 ^ 32) ((finRange 10).map fun i => (x i).1)
unsafe def cR (a b : Wd) (t : T4) : NonScalar := let x := num a; let y := num b
  let h := (3 ^ 800 + x + 2 ^ 320 * (y + 2 ^ 320 * hor (2 ^ 32) [t.1, t.2.1, t.2.2.1, t.2.2.2])) ^ 5 % (2 ^ 1279 - 1)
  unsafeCast (ofA ((Array.range 9).map fun i => fp (h / 2 ^ (48 * i) % 2 ^ 48)))
unsafe def hR (o : Ops Wd) (t : Nat) (xs : List Wd) : NonScalar := mat (o.H t xs)
unsafe def nR (o : Ops Wd) (n : Int) : NonScalar := mat (o.num n)
@[noinline] unsafe def frc (o : Ops Wd) : Ops Wd := { o with H := unsafeCast (hR o), num := unsafeCast (nR o) }
unsafe def cM {β} (M : Mode Wd β) (a b : Wd) (t : T4) : NonScalar := mat (M.C a b t)
unsafe def gM {β} (M : Mode Wd β) (x : β) : NonScalar := mat (M.Gb x)
@[noinline] unsafe def frm {β} (M : Mode Wd β) : Mode Wd β := { M with C := unsafeCast (cM M), Gb := unsafeCast (gM M) }
def kt {W} (z key tk : W) : Nat → Bool → KT W | 0, b => .leaf b key tk z | n + 1, b => .node (kt z key tk n b) (kt z key tk n false) z
@[noinline] def demo {W β} [DecidableEq W] [DecidableEq β] (M : Mode W β) (o : Ops W) (avk : W → W → W) (Q : Par) (d n : Nat) : Option String := do
  let A := val o; let c (k : Nat) : W := o.num k; let z := c 0; let H := h2 Q false true d 8 4; let key := c 22
  let t := kt z key (c 4) 4 true; let aw : Aw W := ⟨1, t.val o, c 6, t⟩; let au := avk aw.kr aw.hv
  let k := pakV o au (c 8) 0; let nt : Note W := ⟨k.pk o Q, mintPsi o 9, c 10, 5⟩
  let a := (range (n - 1)).foldl (fun a _ => a.push o Q H []) ((Arch.init o Q H).push o Q H [] [nt.cm o])
  let an ← a.ancs[n]?; let e : U := .ofNat (Q.x n); let p ← a.find o Q n (nt.cm o)
  let ps : Pos W U Bool := ⟨true, true, false, 5, k.hd o, k.nk, c 12, nt.psi, nt.rcm, p, ⟨[], [], [], []⟩⟩; let id := { ps with sp := false, v := 0 }
  let ky := ps.key A Q e; let rows ← H.build o (a.views.take n) (ky :: replicate 3 (id.key A Q e))
  let w0 (l : ChainCircuits.Link W U Bool) : VWit W U Bool := ⟨e, an.rt, an.hr, an.sp, c 14, o.H DomainTagNumber.r [c 16, nt.cm o], c 16, nt.cm o, true, false, 9, ps :: replicate 3 id, l, c 18, 0, 0, rows.take 12⟩
  let mk := k.mkk o Q nt; let b0 (x : W) : Body W := ⟨⟨1, [x], 5, 1, 0, 0, z, []⟩, e, [(nfOf Q A mk e, nfOf Q A mk (e + 1))], 0, cmOf A (c 18) x 0⟩
  let anc := an.word o Q; let l := (w0 ⟨z, z, z, 0, 0, false⟩).link A Q ((b0 z).vpub o Q anc 0); let b := b0 (l.cell A Q); let w := w0 l
  let x := b.vpub o Q anc 0; let y := b.spub o Q 0; let s : SWit W U Bool := ⟨au, c 14, l.rest A Q, replicate 4 k.bl, 0, 1, []⟩
  let rd := rows.drop 12; let x0 := hc o (ptC 8 (pe8 o) w); let r : Kr W := (key, (range 4).map fun i => (false, (kt z key z i false).kv o))
  let pay : StReg W := .pay x0 anc (.vs x w none y s aw) (some (w.hr, rows.take 8, rd)); let a2 := a.push o Q H [[(b, n, anc)]]
  let E := ((pay.calls o Q 4 8 (pe8 o) ++ krC o r ++ rd.flatMap (rowC2 o d)).eraseDups.flatMap M.cs).eraseDups; let g := E.map M.G
  pure s!"e {e}; V {(R o Q (hout Q d 8) box (.v x) (.v [] w)).isSome}; S {(R o Q (hout Q d 8) box (.s y) (.s s)).isSome}; [57] {au == hc o (polC o 4 1 1 aw.kr aw.hv)}; live reads {(rd.filter (·.b A 0)).length}; shapes {(rows.take 8).map Row.shape == replicate 8 (1,1,1,0) && rd.all (·.shape == (6, 3, d+12, 2*d+2))}; reads {Q.ok (inner2 A Q true d w.hr (rows.take 8) rd)}; without reads {Q.ok (inner2 A Q true d w.hr (rows.take 8) [])}; row {A.climb 1061 (o.H 1060 [key]) r.2 == t.kv o}; node accepts {a2.st.n == n + 1}; again {(a2.push o Q H [[(b, n, anc)]]).st.n == n + 2}; calls {E.length} clean {g.Nodup && !g.contains z}"
unsafe def aR (chw : W4) (g : U) (kr hv : Wd) : NonScalar := mat (emb (hashT 1 chw 192 [⟨1, g, 4, 0⟩, un kr, un hv]))
unsafe def run (C : Wd → Wd → T4 → Wd) : IO Unit := do
  let chw : W4 := ⟨1, 2, 3, 4⟩; let Gn (x : Safe.Call Wd) := ByteBridge.hash (.ofNat x.1 :: x.2.flatMap fun y => [.ofNat (num y), .ofNat (num y / 2 ^ 256)])
  for (f, n) in [(id, 2), (fun Q : Par => { Q with lgE := 1, L := 0, lag := 0 }, 3)] do
    for g in [2, 3] do IO.println s!"M alg {g}: {demo (frm (modeA g 1 chw C)) (frc (oMA g 1 chw C)) (unsafeCast (aR chw g)) (f (PL 65536)) 13 n}"
    let o := frc (oP chw C Gn (key 0))
    IO.println s!"P alg 4: {demo (frm (modeP chw (Csw 4 C) Gn)) (frc (oPA 4 chw C Gn)) (fun kr hv => hc o (polC o 4 4 1 kr hv)) (f (PL 49151)) 12 n}"
    IO.println s!"control, P alg 4 on the model's alg 1: {demo (frm (modeP chw C Gn)) o (fun kr hv => hc o (polC o 4 4 1 kr hv)) (f (PL 49151)) 12 n}"
unsafe def go : IO Unit := run (unsafeCast cR)
#eval go
end LedgerRules.TenWordLedger.Demo
