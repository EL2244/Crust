import LedgerRules.GlueRelation
/-! The head of rl over any gate algebra. Words 0 x, 1 kr, 2 hv, 3 the pay file's, 4 u; numbers 0 need, 1 mask, 2 t, 3 c; bits 0 on, 1 state out, 2 fin opened, 3 close. Words, numbers and bits share places: the mask starts at 5, after the five words. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
variable {W N B : Type} (A : Alg W N B) (v : Vars W N B) (d g C : Nat) (k : W4)
def sh (k : Nat) : Vars W N B := ⟨fun i => v.w (k + i), fun i => v.n (k + i), fun i => v.b (k + i)⟩
/-- g at the place that the sides name (lowest first), false elsewhere -/
def hot (g : B) : List B → List B
  | [] => [g] | s :: r => (hot g r).flatMap fun x => [A.and x (A.not s), A.and x s]
def auU : W := auOf A 1 d (v.n 2) [v.w 1, v.w 2]
/-- link i at a: words tk, al, key, path; bits active, sides from a + 3 -/
def lkU (i : Nat) : Nat := 5 + 2 ^ d + (3 + d) * i
def uU (a : Nat) : W := A.H 202 [v.w (a + 1), v.w a]
def linkU (j a : Nat) (n : N) (m : List B) : Cks W N B × N × List B := let p := pth v (a + 3) d; let y := (hot A (v.b a) (p.map (·.1))).zip m
  ((.slot j, .eqW (v.b a) (A.climb DomainTagNumber.kn (A.H DomainTagNumber.kl [v.w (a + 2), v.w a]) p) (v.w 1)) :: (.slot (j + 1), .isT (v.b a) (A.le (A.cN 1) n)) :: y.map fun x => (.slot (j + 2), .isT x.1 (A.not x.2)),
    A.sub n (A.bits [v.b a]), y.map fun x => A.or x.2 x.1)
def payU : List Nat → N → List B → Cks W N B × N × List B
  | [], n, m => ([], n, m)
  | a :: l, n, m => let x := linkU A v d 22 a n m; let y := payU l x.2.1 x.2.2; (x.1 ++ y.1, y.2)
def chU : W → List Nat → W
  | x, [] => x
  | x, a :: l => chU (A.sel (v.b a) (A.H tls [x, A.H 1051 [v.w 0, uU A v a]]) x) l
def psU : List Nat := (range g).map (lkU d)
def mkU : List B := (range (2 ^ d)).map fun i => v.b (5 + i)
def runU := payU A v d (psU d g) (A.selN (v.b 0) (v.n 0) (A.selN (A.lt (v.n 2) (A.cN 1)) (A.cN 1) (v.n 2))) (mkU v d)
def okU (n m : N) : W := A.H 1074 [A.n2 n m, auU A v d, v.w 0]
/-- k = the row format's id (cidH in the end theorems), a constant -/
def kU : W := A.pk (A.cN k.a) (A.cN k.b) (A.cN k.c) (A.cN k.d)
def vU : W := A.H 1071 [v.w 4, v.w 0, A.n (v.n 3), kU A k]
def finU : W := A.H 1072 [auU A v d, vU A v k]
def hdU : B := A.or (v.b 2) (v.b 3)
/-- x = the word opened from the first slot; g paid links, then the rider's -/
def headU (x : W) : Cks W N B := let y := runU A v d g; let r := linkU A v d 30 (lkU d g) y.2.1 y.2.2
  (.slot 20, .eqW (v.b 0) x (okU A v d (v.n 0) (v.n 1))) :: (.slot 21, .eqN A.tt (A.selN (v.b 0) (v.n 1) (A.cN 0)) (A.bits (mkU v d))) :: (.slot 25, .eqW A.tt (v.w 3) (chU A v A.z (psU d g))) ::
  (.slot 26, .eqW (v.b (lkU d g)) (v.w 4) (uU A v (lkU d g))) :: (.slot 27, .eqN (v.b 3) r.2.1 (A.cN 0)) :: (.slot 28, .eqW (v.b 2) x (finU A v d k)) :: (y.1 ++ r.1)
def stU : W := let y := (runU A v d g).2; A.sel (hdU A v) (finU A v d k) (okU A v d y.1 (A.bits y.2))
/-- leaf i at a: words element, zeta, rest, blinds; bits e, join -/
def lfU (i : Nat) : Nat := lkU d (g + 1) + (3 + C) * i
def blU (a : Nat) : List W := (range C).map fun j => v.w (a + 3 + j)
def cellU (a : Nat) : W := cellOf A (A.H DomainTagNumber.rk (A.H DomainTagNumber.al [v.w (a + 1), A.n2 (A.cN 0) (v.n 3)] :: (blU v C a).map (owOf A (auU A v d)))) (v.w (a + 2))
end LedgerRules.RecursiveRows.RecursiveSoundness
