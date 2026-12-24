import LayoutCheckers.JoinedLayoutChecker
/-! The flat seal: the joined layout checker with the rank word, word M_7, switched-on blocks, the framing, and the format digest cid. -/
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits
/-- bit 56 of the form is 1: constants and bits only -/
def on56 (o : Nat) (ib : Nat → Bool) : List (Nat × K) → Option Bool
  | [] => some false
  | e :: l => (on56 o ib l).bind fun r => if e.1 = o then some (e.2.getLsbD 56 ^^ r) else if ib e.1 && !e.2.getLsbD 56 then some r else none
def cols (r : Row) : List Nat := (r.ps.flatMap (fun p => p.1 ++ p.2) ++ r.c).map (·.1)
/-- every byte is read, no other matrix has a row, no bound of glueC is met (the framing part of loads); no zone, no copies -/
def framed (b : ByteArray) : Bool := let O := offs b
  8 * O[64]! = b.size && wd b 1 = 0 && wd b 4 = 0 && wd b 6 = 1 && (List.range 32).all (fun s => let m := wd b O[s]! + wd b O[32 + s]!; if s < 4 ∨ s = 8 ∨ 16 ≤ s then m ≤ 1048576 else m = 0) &&
    (List.range 64).all fun s => let o := O[s]!; let n := wd b o; (List.range n).all (fun r => r = 0 ∨ wd b (o + 1 + r) ≤ wd b (o + 2 + r)) && wd b (o + 1) = if n = 0 then 0 else wd b (o + 1 + n)
def extS (b : ByteArray) (Cn : Nat) (D : Nat → List (Nat × K)) (c : ByteArray) (rk : Nat) (f : Nat → Nat) : Bool :=
  let ib := isBit (parseB b).BT.toArray f; let on := fun I => on56 (1024 * Cn) ib (D (256 * I + 167)) = some true
  D 174 = [(1024 * Cn, .ofNat 64 rk)] && D 175 = [] && (List.range (wd c 2)).all (fun I => on I || D (256 * I + 167) = []) &&
    (rowsG (glueC c)).all fun r => (cols r).all fun x => x / 256 < wd c 2 && 166 ≤ x % 256 && x % 256 < 166 + wd c 3 && (on (x / 256) || x % 256 < 184 || 188 ≤ x % 256)
def msgS (h : List Nat) (lane : Nat) (c b : ByteArray) : List (List K) :=
  blks (h.getD · 0) 48 167 lane ++ (blks (wd c) (c.size / 8) 168 lane ++ (blks (wd b) (b.size / 8) 170 lane ++ blks ([b.size / 8].getD · 0) 1 160 lane))
def cidS (h : List Nat) (lane : Nat) (c b : ByteArray) : List K := (msgS h lane c b).foldl cidStep [0, 0, 0, 0]
def hdS (s : List Nat) (c : ByteArray) : List Nat := 0x534c46 :: (hdC s c).tail ++ [s[30]!]
/-- the proof system named cid (shape s, dump b) proves file c with id and rank; admitS_ok uses neither the tests on s and on word 0 of c nor the last two (gwf, wfB) -/
def admitS (cid : List K) (s : List Nat) (b c : ByteArray) (id rk : Nat) (h : Hint) : Bool :=
  cidS (hdS s c) s[29]! c b = cid && decide (s[25]! = 4 ∧ wd c 0 = id ∧ s[7]! = id ∧ s[30]! = rk) && framed c && extS b (cnOf s) h.D c rk h.f &&
    leC b (cnOf s) h.D h.H c id 0 h.pi h.f h.vs h.Q && gateOk b (parseB b).d (parseB b).sel && (gwf b (parseB b).d (parseB b).sel && wfB (parseB b) (cnOf s) 4 4)
end LayoutChecks
