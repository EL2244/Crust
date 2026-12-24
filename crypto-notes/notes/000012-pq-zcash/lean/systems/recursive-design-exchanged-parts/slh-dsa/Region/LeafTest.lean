import RecursiveGate.RootCheckExec
import Region.RegionChildCall
/-! For a flat object with a region, executable: advice, the true value of v3, the test. -/
namespace RecursiveGate.RootCheck
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.ProductDecider LedgerRules.BackendDecider
variable (h : Orc) (k d b : ByteArray)
/-- G = z, block coins -/
def v3F (a : F) (G t w s : Fs) : F := RegionReader.val2 d #[a, a * a, 1] (lagv G[0]!) (eqF (t.extract 0 (8 + RegionReader.s d))) s (eqF w) (eqF (G.extract 1 (1 + RegionReader.s d)))
def hintsR (n q : Nat) (x : List K) : List K := if q ≠ 11 then hints h k b q x else
  let a := f3 x (x.length / 3); let G := #[a[0]!] ++ a.extract (n + 20) (n + 20 + RegionReader.s d); let w := a.extract (n + 12) (n + 20); let s := a.extract (2 * n + 20) (2 * n + 84)
  let y := v3F d a[1]! G (a.extract 4) w s; [y.a.toBitVec, y.b.toBitVec, y.c.toBitVec]
def textR (kk : Nat → Nat → Dg) (q : WideChildren.Rq) (s : RecursiveVerifier.NodeText.Sp) (L : WideChildren.Lq) (l : List WideChildren.Lq) : Pr := (verRL q s L l (nat kk) (stp (sgR s L l)) (FrameRows.v4 2) xs).run {}
def leaf (y : Pr) (n : Nat) : Vr := { narrow k y n with X := (hintsR · k d · n) }
/-- the proof's words are the bytes e; m = id, rank, key, digest -/
def vfR (y : Vr) (m : List K) (e : List UInt8) : Bool := let r := ρ h b y m (wrd e); let f := y.y.1.1
  e.length % 8 = 0 && verify h b y m (wrd e) && f.vr.map (fE r) = [v3F d (fE r f.al) (fs r f.gp) (fs r f.xz) (fs r f.rl) (fs r f.s)]
end RecursiveGate.RootCheck
