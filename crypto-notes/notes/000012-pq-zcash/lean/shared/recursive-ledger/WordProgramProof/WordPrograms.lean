/-! The word programs and their shapes. Definitions only. -/
namespace TowerProofs.SlotPrograms
abbrev W := BitVec 64
/-- a piece (f, r, m0, m1, m2) of a kind -/
structure Pc where (f r m0 m1 m2 : Nat) deriving DecidableEq, Inhabited
/-- words below NW are the witness, the next NP are public inputs, then constants; a row lists (word, kind) -/
structure Prog where
  (NW NP : Nat)
  cst : List Nat
  kinds : List (List Pc)
  rows : List (List (Nat × Nat))
/-- what a piece adds to operand a (0 = A, 1 = B, 2 = C) -/
def Pc.w (p : Pc) (a : Nat) (x : W) : W := let y := x.rotateLeft p.r &&& .ofNat 64 p.m0
  (if p.f.testBit a then y &&& .ofNat 64 p.m1 else 0) ^^^ if a = 2 ∧ p.f.testBit 3 then y.rotateRight 1 &&& .ofNat 64 p.m2 else 0
def xor (l : List W) : W := l.foldr (· ^^^ ·) 0
namespace Prog
variable (P : Prog)
def op (a : Nat) (x : Nat → W) (r : List (Nat × Nat)) : W := xor (r.flatMap fun t => (P.kinds.getD t.2 []).map (·.w a (x t.1)))
/-- witness w, public inputs u -/
def env (w u : Nat → W) (i : Nat) : W := if i < P.NW then w i else if i < P.NW + P.NP then u (i - P.NW) else .ofNat 64 (P.cst.getD (i - P.NW - P.NP) 0)
/-- The row relation: A & B = C in every row -/
def Holds (w u : Nat → W) : Prop := ∀ r ∈ P.rows, P.op 0 (P.env w u) r &&& P.op 1 (P.env w u) r = P.op 2 (P.env w u) r
end Prog
/-- t strata of 2^d points, w data rows of m symbols, rho = r + 1 seeds, gq ground bits of the last coin, agreement As, hd 32-byte places before the tops; a round errs at most 2^-(128 + x) -/
structure Sh where (d t w m r gq As hd x : Nat)
namespace Sh
variable (s : Sh)
def LR := if s.w ≤ 1 then 0 else (s.w - 1).log2 + 1
def K0 := s.t + 1 + s.m
def NS := (s.w + 1) * s.m
/-- bits of the position that choose among the tops of a stratum; 4-ary levels -/
def cf := s.d % 2
def nc := 4 * (s.hd + s.t * 2 ^ s.cf)
def ncap := (s.nc + 15) / 16
end Sh
end TowerProofs.SlotPrograms
