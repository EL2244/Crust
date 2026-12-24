import LedgerRules.ChildStepExtractor
import LedgerRules.ChildRowCheck
import RecursiveGate.HonestLogExec
import RecursiveGate.HonestCodewords
import RecursiveGate.FastCompression
/-! The honest log of the history child, the test: listed calls E (find is advice), chains of steps, every physical place of the three trees, the folds. -/
namespace CompiledCircuits.HistoryLog
open TowerField TowerProofs TowerProofs.ChildLayoutSteps CompiledCircuits.MaskedVerifierText RecursiveGate RecursiveGate.HonestCodewords LedgerRules.ChainCircuits List
open CompiledCircuits.HiddenChild hiding In
open Rows (In D)
open CompiledCircuits.HiddenVerifierText (Bd cv)
open LedgerRules.BackendDecider (F Fs Ws kf)
def zc (u : Cx) : In := ⟨cv (encW u.k), cT u.t.toBitVec, cv (encW u.p), cv (encW u.q)⟩
variable (E : Array Cx) (find : UInt64 → ℕ) (N : HF)
/-- listed, length 64, flags 27, no squeeze -/
def inH (u : Cx) : Bool := inE E find u ∧ u.lf = 0x1b00000040 ∧ kd u.t.toBitVec ≠ 2
/-- a squeeze belongs to its step -/
def base (u : Cx) : Cx := let t := u.t.toBitVec; if t = tq (TowerProofs.ChildLayoutSteps.tx t) 2 (jx t) (ix t) then { u with t := ⟨tq (TowerProofs.ChildLayoutSteps.tx t) 1 0 (ix t)⟩ } else u
/-- the step of each listed call on the slice is listed -/
def slB : Bool := E.all fun u => u.lf = 0x1b00000040 ∧ u.t.toNat / 281474976710656 = rung(0x333, 0x335) → inH E find (base u)
def paX : List (K × Bool) → D → Option (List K)
  | [], _ => none
  | t :: r, d => E[find ⟨d.a⟩]?.bind fun u => let z := zc u; if cv (encW u.lo) = d ∧ find ⟨d.a⟩ < 2 ^ 40 ∧ u.lf = 0x1b00000040 ∧ u.t.toBitVec = t.1 ∧ t.1.toNat / 281474976710656 = rung(0x333, 0x335) ∧ kd t.1 ≠ 2 then
      r.head?.elim (some (z.cv.l ++ w8 z)) fun c => if c.1 ≠ t.1 then (paX r (part z (N.sl t.1 c.1))).map fun w => if t.2 then w ++ w8 z else w else none else none
def opnX (l : ℕ) (r : List In) (i : ℕ) : Option (List K) := r[N.top l i]?.bind fun z => let q := N.rt l i; q.head?.bind fun c => if c.1 ≠ z.ct.c then (paX E find N q (part z (N.sl z.ct.c c.1))).map (·.take (N.nw l)) else none
/-- steps, newest first -/
def chB : List Cx → Bool
  | [] => true
  | u :: L => chB L && inH E find u && (u.t.toBitVec = tg 1 0 0 L.length ∧ L.length < 4294967296 ∧ cv (encW u.k) = L.head?.elim N.fd fun v => cv (encW v.lo))
def rts : List In → List (List In) | [] => [] | z :: H => rts H ++ N.rs H z
/-- columns of the text with the words of the steps, oldest first -/
def bndX : List MaskedVerifierText.Sp → List Cx → Bd
  | s :: l, u :: r => (range' (256 * s.b + 168) 8).zip (pad 8 (w8 (zc u))) ++ (if s.hi then (range' (256 * s.b + 180) 4).zip (encW (cmp2 u.t u.lf u.k u.p u.q).2).l else []) ++ bndX l r
  | _, _ => []
def f3 (w : List K) (i : ℕ) : F := ⟨⟨w.getD (3 * i) 0⟩, ⟨w.getD (3 * i + 1) 0⟩, ⟨w.getD (3 * i + 2) 0⟩⟩
def cvX (s : ℕ → K) (r : List ChildOpening.Ro) : List F := r.map fun x => f3 ((range' (256 * x.2.b + 180) 4).map s) 0
def rcX (s : ℕ → K) (C : List (List F)) : List ℕ → List ChildOpening.Ro → List (List F) × List K
  | f :: h, _ :: _ :: r => rcX s (C ++ [cvX s (r.take f)]) h (r.drop f)
  | _, r => (C, ((r.map (·.1)).headD []).map s)
def fold : List F → (ℕ → F) → ℕ → F
  | [], f, i => f i
  | r :: l, f, i => fold l (fun j => f j + r * f (j + 2 ^ l.length)) i
def bts : Ws := tab 32 fun z => ⟨HiddenFolds.btK z⟩
/-- the symbol of 32 bits -/
def tw (w : UInt64) : UInt64 := xsum 32 fun z => if ChildWeights.tb w z then bts.getD z 0 else 0
variable (e : ℕ) (S : Ws)
def sp : RecursiveVerifier.NodeText.Sp := ⟨false, 0, 0, 0, 0, 0, 0, 16 - e, rung(58, 78), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- tree l: depth d, t strata, W words a column, rows of n coefficients -/
def lvB (l d t W n : ℕ) (r : List In) (row : ℕ → ℕ → UInt64) : Bool := let P := pts (sp e); let T := tab W fun a => tab n (row a); let m := 17 - e
  (RecursiveGate.par (t * 2 ^ (d - e) / 2 ^ m + 1) fun c => let y := tab W fun a => encC P (T.getD a #[]) c m 0 1
    (range (2 ^ m)).all fun x => c * 2 ^ m + x < t * 2 ^ (d - e) → opnX E find N l r (2 ^ e * (c * 2 ^ m + x)) = some ((range W).map fun a => ((y.getD a #[]).getD x 0).toBitVec)).all id
/-- bits of symbol i as stored (place + 2^(17 - e) row), and in the whole table -/
def sy (i : ℕ) : UInt64 := if i % 2 ^ (17 - e) < 416 * 2 ^ (8 - e) ∧ i / 2 ^ (17 - e) < 128 then S.getD i 0 else 0
def sv (i : ℕ) : UInt64 := if i % 2 ^ e = 0 then sy e S (i / 2 ^ e) else 0
def limb (a b : UInt64) : UInt64 := if a = 0 ∧ b = 0 then 0 else ChildWeights.ofB (fun z => ChildWeights.tb (if z < 32 then a else b) (z % 32)) 64
def kp : List ℕ := ChildWeights.kap 12 2
def TX (n a : ℕ) : UInt64 := limb (sv e S (OracleLayers.gath kp (2 * a + 2 ^ 10 * n))) (sv e S (OracleLayers.gath kp (2 * a + 1 + 2 ^ 10 * n)))
def crd (y : F) (j : ℕ) : UInt64 := if j = 0 then y.a else if j = 1 then y.b else y.c
def g0 : Ws := tab (2 ^ (17 - e) * 128) fun i => tw (sy e S i)
def gN (m : ℕ) (r : List F) (G : ℕ → F) : Fs := tab (2 ^ (m - e)) fun i => fold r (fun ρ => G (i + 2 ^ (m - e) * ρ)) 0
def r0 (A : Ws) (a i : ℕ) : UInt64 := A.getD (i + 2 ^ (17 - e) * (2 * a)) 0 ^^^ kq ⟨HiddenFolds.cbK 32⟩ (A.getD (i + 2 ^ (17 - e) * (2 * a + 1)) 0)
def rN (m : ℕ) (G : Fs) (a i : ℕ) : UInt64 := crd (G.getD (i + 2 ^ (m - e) * (a / 3)) 0) (a % 3)
/-- the trees under the roots R are the codewords of S and of its folds by the coins C; f is the last fold -/
def decB (R : List (List In)) (C : List (List F)) (f : List K) : Bool := let A := g0 e S; let G1 := gN e 17 (C.getD 0 []) fun i => kf (A.getD i 0); let G2 := gN e 13 (C.getD 1 []) (G1.getD · 0); let G3 := gN e 9 (C.getD 2 []) (G2.getD · 0)
  (e ≤ 8 ∧ R.length = 3 ∧ C.map (·.length) = [7, 4, 4]) && lvB E find N e 0 16 rung(56, 76) 64 (416 * 2 ^ (8 - e)) (R.getD 0 []) (r0 e A) && lvB E find N e 1 rung(16, 15) rung(36, 55) 39 (2 ^ (13 - e)) (R.getD 1 []) (rN e 13 G1) &&
  lvB E find N e 2 rung(16, 13) rung(25, 46) 48 (2 ^ (9 - e)) (R.getD 2 []) (rN e 9 G2) && (range 512).all fun i => f3 f i = if i % 2 ^ e = 0 then G3.getD (i / 2 ^ e) 0 else 0
/-- rows read once, from A, for the test of the relation in hold -/
def memo (A : Array Ws) (L : ChildWeights.Tab) : ChildWeights.Tab := { L with T := fun n a => if n < L.R ∧ a < 512 then (A.getD n #[]).getD a 0 else L.T n a }
def hold (L : ChildWeights.Tab) : Bool := let M := memo (RecursiveGate.par L.R fun n => tab 512 (L.T n)) L; (RecursiveGate.par 16 fun c => (range (L.R / 16 + 1)).all fun i => 16 * i + c < L.R → M.rowOk (16 * i + c)).all id && M.stSum L.R = M.beW 8
/-- a proof: steps, idle bits, symbols -/
structure Pf where
  c : List Cx
  e : ℕ
  S : Ws
variable (pk : W4) (t : Text)
def look (b : Bd) (c : ℕ) : K := (b.lookup c).getD 0
def oneB (p : Pf) : Bool := let b := bndX t.sp p.c.reverse; let s := look b; let r := rounds t.sp []; let x := (pc t).map s; let y := rcX s [cvX s (HiddenChild.sl (r.drop 370) 1 7)] [4, 4] ((r.drop 370).drop 8)
  chB E find (hf t) p.c && (pc t ++ (r.drop 370).flatMap fun x => x.1 ++ range' (256 * x.2.b + 180) 4).all (fun c => (b.lookup c).isSome) && x.getD 54 0 = .ofNat 64 (256 - 2 ^ p.e) &&
  decB E find (hf t) p.e p.S (rts (hf t) (p.c.map zc)) y.1 y.2 && hold ⟨2 ^ 14, TX p.e p.S, ChildWeights.port x, pk, QuadByteHash.p12⟩
/-- THE TEST: each last step of the log ends a listed proof -/
def allT (P : List Pf) : Bool := let z := tg 1 0 0 (t.sp.length - 1); t.sp ≠ [] && (E.all fun u => u.t.toBitVec = z → P.any (·.c.head? = some u)) && P.all (oneB E find pk t)
def allB (P : List Pf) : Bool := slB E find && allT E find pk (text (SP pk)) P
end CompiledCircuits.HistoryLog
