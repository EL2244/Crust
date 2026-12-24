import NextBlock.Code.CloserProvers
/-! The closer's frame: chain, least nonces, trees, openings, bytes. -/
namespace ByteValidator.SealLevels
abbrev PS := Pg 0 Str
abbrev Ds := Array ByteArray
def pk (s : Str) : ByteArray := ⟨(s.map UInt8.ofFin).toArray⟩
def Ds.at (a : Ds) (x : Nat) : Str := (a.getD x .empty).data.toList.map UInt8.toFin
def digK (p : Pt) (k : Str → PS) : PS := .ask p fun a => k (lab a)
def drainK (k : Str → PS) : Nat → Str → Nat → Str → PS
  | 0, st, _, _ => k st
  | n + 1, st, ix, b => digK (gp 1 0 0 0 ix st (b.take 64)) fun s => drainK k n s (ix + 1) (b.drop 64)
def colK (l q : Nat) (k : Str → PS) : Nat → Nat → Str → Str → PS
  | 0, _, h, _ => k h
  | n + 1, f, h, c => digK (gp (4 + 16 * l) n f 0 q h (c.take 88)) fun s => colK l q k n 0 s (c.drop 88)
/-- n digests more, numbered from o.size on; c is handed on. -/
def manyK {σ : Type} (f : Nat → σ → (Str → σ → PS) → PS) (k : Ds → PS) : Nat → σ → Ds → PS
  | 0, _, o => k o
  | n + 1, c, o => f o.size c fun s c => manyK f k n c (o.push (pk s))
variable (sid : Str)
/-- The levels above a, and the root. -/
def upK (l : Nat) : Nat → Nat → Ds → (List Ds → Str → PS) → PS
  | 0, _, a, k => k [] (fit 32 (a.at 0))
  | n + 1, ht, a, k => manyK (fun x u e => digK (gp (5 + 16 * l) (ht + 1) 0 0 x sid (fit 32 (a.at (2 * x)) ++ fit 32 (if 2 * x + 1 < a.size then a.at (2 * x + 1) else zero 32))) (e · u))
      (fun b => upK l n (ht + 1) b fun L => k (b :: L)) ((a.size + 1) / 2) () #[]
def treeK (t : Tb) (k : Ds → List Ds → Str → PS) : PS := let cb := (t.nb + 87) / 88
  manyK (fun q (c : Nat × Array Str) e => let c := if c.1 = q / 2 ^ t.m then c else (q / 2 ^ t.m, t.run (q / 2 ^ t.m))
    colK t.l q (e · c) cb 1 sid (fit (88 * cb) c.2[q % 2 ^ t.m]!)) (fun a => upK sid t.l (lg t.N) 0 a (k a)) t.N (0, t.run 0) #[]
def sib (a : Ds) (x : Nat) : Str := if x ^^^ 1 < a.size then a.at (x ^^^ 1) else []
def open1 (a : Ds) : List Nat → Str × List Nat
  | [] => ([], [])
  | [x] => (sib a x, [x / 2])
  | x :: y :: d => if x % 2 = 0 ∧ y = x + 1 then let r := open1 a d; (r.1, x / 2 :: r.2) else let r := open1 a (y :: d); (sib a x ++ r.1, x / 2 :: r.2)
def openL : Ds → List Ds → List Nat → Str
  | _, [], _ => []
  | a, b :: L, d => let r := open1 a d; r.1 ++ openL b L r.2
def grindK (b n f0 f1 ix : Nat) (st buf : Str) (k : Nat → Ans → PS) : Nat → Nat → PS
  | 0, _ => .out []
  | m + 1, j => .ask (rpt b ix st buf j) fun a => if ground a b && offSub (coins a n) f0 f1 then k j a else grindK b n f0 f1 ix st buf k m (j + 1)
def bitL : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => (x % 2 == 1) :: bitL k (x / 2)
def nbits (b j : Nat) : List Bool := .replicate (j / 2 ^ (b - 1)) true ++ false :: bitL (b - 7) (j % 2 ^ (b - 1) / 64)
def packB : Nat → List Bool → Str
  | 0, _ => []
  | n + 1, l => Fin.ofNat 256 (num (l.take 8)) :: packB n (l.drop 8)
/-- Verifier and prover side by side; k gets the stream and the nonce bits from here on. -/
def walk {α β : Type} : XP α → PP β → Str → Str → Nat → List (Tb × Ds × List Ds) → (Str → List Bool → PS) → PS
  | .pure _, _, _, _, _, _, k => k [] []
  | .send n c e, .send s p, st, buf, ix, Ts, k => let t := buf ++ (s ++ zero c); let m := t.length / 64
    drainK (fun st => walk (e (wl n (s ++ zero c)).toArray) (p ()) st (t.drop (64 * m)) (ix + m) Ts fun u => k (s ++ u)) m st ix t
  | .round b n f0 f1 e, .round p, st, buf, ix, Ts, k => grindK b n f0 f1 ix st buf (fun j a => let c := coins a n
      walk (e c) (p c) (lab a) [] (ix + 1) Ts fun u nb => k u (nbits b j ++ nb)) (2 ^ b * 150) 0
  | .root l lN e, .root t p, st, buf, ix, Ts, k => let m := (buf.length + 63) / 64
    treeK sid t fun a L rt => drainK (fun st => digK (gp 9 0 0 0 (ix + m) st (rt ++ le 8 (5 + 16 * l + 256 * lN))) fun st =>
      walk (e ()) (p ()) st [] (ix + m + 1) (Ts ++ [(t, a, L)]) fun u => k (rt ++ u)) m st ix (fit (64 * m) buf)
  | .cols j _ nb _ qs e, p, st, buf, ix, Ts, k => Ts[j]?.elim (.out []) fun z => let d := qs.foldr ins []
    walk (e (qs.map fun q => fit (88 * ((nb + 87) / 88)) (z.1.col q))) p st buf ix Ts fun u => k (d.flatMap z.1.col ++ openL z.2.1 z.2.2 d ++ u)
  | _, _, _, _, _, _, _ => .out []
/-- The bytes of the seal; none if all nonces of a round fail. -/
def closeP {α β : Type} (e : XP α) (p : PP β) : PS := walk sid e p sid [] 0 [] fun s nb => let n := (nb.length + 7) / 8
  .out (le 2 n ++ (packB n (nb ++ .replicate (8 * n - nb.length) false) ++ s))
end ByteValidator.SealLevels
