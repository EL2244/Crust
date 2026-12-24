import RecursiveGate.HonestWideProof
/-! The honest log, unpinned shapes: the trees and the test of one proof, narrow or wide. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf LedgerRules.ChainCircuits HonestCodewords
open LedgerRules.BackendDecider (Ws Fs)
open RecursiveVerifier.NodeText.WideChildren (Lq)
def dU (q : Nat) : List Lq → Nat | [] => q | u :: r => 2 ^ u.R * dU q r
/-- the same tree, rows in turn (chunks already run side by side) -/
def trS (P : Ws) (ky : Nat → W4) (n d W k m l : Nat) (t : Nat → Nat → UInt64) : Tr := ⟨n, d, m, ky, fun c => let r := (Array.range W).map fun a => encC P (HonestCodewords.tab k (t a)) c m 0 1
  HonestCodewords.tab (2 ^ m) fun y => HonestCodewords.tab (W + 1) fun j => if j < W then (r.getD j #[]).getD y 0 else (l * 2 ^ 40 + (c * 2 ^ m + y)).toUInt64⟩
@[csimp] theorem trG_S : @trG = @trS := by funext P ky n d W k m l t; simp only [trG, trS, RecursiveGate.par, Array.map_map]; rfl
/-- the trees from l on for the message M; at the end M is the last message h -/
def trU (P : Ws) (ky : Nat → W4) (rr : Nat → Ws) (h : Ws) (q : Nat) : List Lq → Nat → Fs → List Tr × Bool
  | [], _, M => ([], q.all fun i _ => M.getD i 0 = e3 h i)
  | u :: r, l, M => let y := trU P ky rr h q r (l + 1) (fold u.R (2 ^ u.R) (dU q r) (rr l) fun a i => M.getD (a + 2 ^ u.R * i) 0)
    (trG P ky u.t u.d (3 * 2 ^ u.R) (dU q r) u.m l (tF u.R M) :: y.1, u.t * 2 ^ u.d + 2 ^ u.m ≤ P.size && y.2)
/-- s describes tree 0 (H = its dimension); the other levels; size of the last message; place of a fold coin; steps; table (n words a block), zone and mask, salts; tree keys -/
structure Pu where
  s : RecursiveVerifier.NodeText.Sp
  r : List Lq
  (q o n : Nat)
  en : Nat → Bool
  st : List Km
  (w z sl : ByteArray)
  km : Nat → W4
namespace Pu
variable (p : Pu)
def g (i : Nat) : List K × Km := (viewX p.en p.st).1.getD i ([], dg [] 0, [])
def R (l : Nat) : Nat := (p.r.map (·.R)).getD l 0
def a : Nat := if p.s.k0 = 7 then 2 * p.s.nb + 23 else 21 + p.s.nb + 2 * p.s.zk.toNat
/-- the segment of root l + 1, or of the last message -/
def c : Nat → Nat | 0 => p.a + p.s.k0 + p.s.zk.toNat | l + 1 => c l + 2 + p.R l
def co (a n : Nat) : Us := us ((List.range (3 * n)).map fun j => (cwX (p.g (a + j / 3)).2 4).getD (p.o + j % 3) 0)
def rr : Nat → Us | 0 => p.co p.a p.s.k0 | l + 1 => p.co (p.c l + 2) (p.R l)
def rt : Nat → Dg | 0 => dg (p.g 1).1 0 | l + 1 => dg (p.g (p.c l)).1 0
def t (a i : Nat) : UInt64 := let l := 2 ^ (8 - p.s.k0); let zb := if p.s.zk then 2 ^ p.s.k0 else 0; let y := i % l + l * a + 256 * (i / l)
  if a < p.s.R then if i / l < zb then wt p.n p.z y else wt p.n p.w (y - 256 * zb) else wu p.z (p.n * zb + 3 * i + (a - p.s.R))
def hx : Hx := ⟨us (((p.g 1).1.drop 4).take p.s.nk), p.rr 0, if p.s.zk then p.co (p.a + p.s.k0) 1 else #[1, 0, 0], #[], #[]⟩
def h : Us := us ((p.g (p.c p.r.length)).1.take (3 * p.q + 1))
def Y : List Tr × Bool := let x := p.hx; let P := pts p.s; let T := rows0 p.s p.t; let M := fold1 p.s x p.t; let y := trU P p.km p.rr p.h p.q p.r 1 M
  (⟨p.s.t0, p.s.d0, m0 p.s, p.km, lf0 p.s x P (rdS p.sl) T⟩ :: y.1, gOk p.s x P (rows1 p.s M) 0 && y.2)
end Pu
/-- THE TEST of a proof whose trees have the numbers τ, τ + 1, .. -/
def honU (E : Array Cx) (find : UInt64 → Nat) (key : Dg) (τ : Nat) (p : Pu) : Bool := let y := p.Y
  (walkX E find key p.st).2 && p.c p.r.length < (viewX p.en p.st).1.length && y.2 && (List.range (p.r.length + 1)).all fun l => treeOk E find (τ + l) (y.1.getD l noT) (p.rt l)
end RecursiveGate
