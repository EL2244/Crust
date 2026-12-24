import TowerProofs.KeccakMachineWords
import LayoutCheckers.BaseLayoutChecker
import LayoutCheckers.GateTableChecker
import LayoutCheckers.ProductPositionAssumptions
import LayoutCheckers.GateBitWellFormedness
/-! cid (shape, file and dump chained through one-block Keccak calls), and two admission tests. -/
namespace LayoutChecks
open TowerField CompiledCircuits
/-- 16 words and the tag; all calls of the proof system share one series of kinds, in which 7, 8 and 10 are header, file and dump (9: the prover's digest of its witness) -/
def blks (w : Nat → Nat) (n kind lane : Nat) : List (List K) := (List.range ((n + 15) / 16)).map fun j =>
  (List.range 16).map (fun i => .ofNat 64 (w (16 * j + i))) ++ [.ofNat 64 (j + kind * 2 ^ 32 + lane * 2 ^ 52 + 0x9f * 2 ^ 56)]
def cidStep (st b : List K) : List K := (TowerProofs.KeccakPerm.kL (st ++ b)).take 4
def msg (h : List Nat) (lane : Nat) (c b : ByteArray) : List (List K) :=
  blks (h.getD · 0) 32 7 lane ++ (blks (wd c) (c.size / 8) 8 lane ++ blks (wd b) (b.size / 8) 10 lane)
def cidOf (h : List Nat) (lane : Nat) (c b : ByteArray) : List K := (msg h lane c b).foldl cidStep [0, 0, 0, 0]
/-- s = J, q, tx, d, p, a, gq, id, m, gp, pm, a4, cs -/
def hdA (s : List Nat) (c : ByteArray) : List Nat :=
  [0x574c46, s[0]!, s[1]!, s[3]!, s[2]!, s[4]!, s[5]!, s[6]!, 4, c.size / 8, 24, s[7]!, 4, s[8]!, s[10]!, s[9]!, s[11]!, s[12]!]
/-- the same, ar, gl; then four further header words -/
def hdB (s : List Nat) (c : ByteArray) : List Nat :=
  [0x574c46, s[0]!, s[1]!, s[3]!, s[2]!, s[4]!, s[5]!, s[6]!, s[9]! - 3, c.size / 8, 24, s[7]!, 4, s[8]!, s[10]!, s[9]!, s[11]!, s[12]!,
   s[13]!, s[14]!, 0, 0, 0, 0, 0, 0, 0, 0, s.getD 15 0, s.getD 16 0, s.getD 17 0, s.getD 18 0]
def cnOf (s : List Nat) : Nat := 2 * 2 ^ s[8]! * s[0]!
def admitA (cid : List K) (s : List Nat) (c b : ByteArray) (sel : Bool) (D : Nat → List (Nat × K)) (H : Nat → HB) : Bool :=
  cidOf (hdA s c) 0 c b = cid && leOk (cnOf s) D H c b sel s[7]! && gateOk b (parse b) sel && gwf b (parse b) sel
def admitB (cid : List K) (s : List Nat) (c b : ByteArray) (D : Nat → List (Nat × K)) (H : Nat → HB) (f : Nat → Nat)
    (vs : Nat → List (Nat × K × K)) (Q : Array RowChecker.Row → Nat → List Nat) : Bool :=
  cidOf (hdB s c) (s.getD 18 0) c b = cid && leB b (cnOf s) D H c s[7]! f vs Q && gateOk b (parseB b).d (parseB b).sel &&
    (gwf b (parseB b).d (parseB b).sel && wfB (parseB b) (cnOf s) (if 4 * s[4]! ≤ 2 * cnOf s + 2 then 2 else 4))
end LayoutChecks
