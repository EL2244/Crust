import TowerProofs.PlainSealProgram
/-! The commitment as a program on values, with a seeded last level. -/
namespace TowerProofs.ReferenceVerifier
open VP
inductive VO | ret (z : List (List Q)) (y : Nat → Q) | rej | rcv (n : Nat) (k : (Nat → Q) → VO) | cn (g n : Nat) (k : (Nat → Q) → VO) | com (k : Unit → VO) | rds (l nw : Nat) (x : List Nat) (k : List (Nat → Q) → VO)
namespace VO
def lift {α} (X : Nat) : VP α → (α → VO) → VO
  | .ret a, f => f a | .rej, _ => rej | .rcv n k, f => rcv n fun m => lift X (k m) f | .ch g k, f => cn (g + X) 1 fun w => lift X (k (w 0)) f | .chv n k, f => cn (0 + X) n fun w => lift X (k fun i => w i) f
def u64 (x : Q) (h : Nat) : Nat := Nat.ofBits fun b : Fin 64 => x.bit (64 * h + b)
def xs (t N : Nat) (w : Nat → Q) (o : Nat) : List Nat := (List.range t).map fun i => u64 (w (o + i / 2)) (i % 2) % (N + 1)
/-- opn: table, words a column, queries, length - 1, depth, distance back to the index words -/
inductive It | snd (n : Nat) | coin (g n : Nat) | com | opn (l nw t N dp b : Nat)
def cut (Z : Nat → Q) (o n i : Nat) : Q := if i < n then Z (o + i) else 0
def run (Z : Nat → Q) : VO → List It → Nat → Bool
  | ret _ _, [], _ => true
  | rcv n k, .snd m :: l, o => m = n && run Z (k (cut Z o n)) l (o + n)
  | cn g n k, .coin h m :: l, o => h = g && m = n && run Z (k (cut Z o n)) l (o + n)
  | com k, .com :: l, o => run Z (k ()) l o
  | rds a nw x k, .opn a' nw' t N dp b :: l, o => decide (a' = a ∧ nw' = nw ∧ x = xs t N Z (o - b) ∧ b ≤ o ∧ t ≤ 2 * b ∧ N < 2 ^ dp ∧ dp ≤ 64) && run Z (k ((List.range t).map fun i => cut Z (o + nw * i) nw)) l (o + nw * t)
  | _, _, _ => false
def ins : List It → Nat → List Ins
  | [], _ => []
  | .snd n :: l, v => .snd v n :: ins l (v + n)
  | .coin g n :: l, v => .coin g v n :: ins l (v + n)
  | .com :: l, v => .com :: ins l v
  | .opn a nw t N dp b :: l, v => .opn a nw ((List.range t).map fun i => (0, (List.range dp).map fun j => tabT (4 + (j + 64 * (i % 2 + 2 * N))) [[.var (v - b + i / 2)]])) v :: ins l (v + nw * t)
def len : List It → Nat
  | [] => 0 | .snd n :: l | .coin _ n :: l => n + len l | .com :: l => len l | .opn _ nw t _ _ _ :: l => nw * t + len l
def tb4 (t : Nat) (F : List (List Q)) : Q := if (u64 ((F.headD []).headD 0) (t / 64 % 2) % (t / 128 + 1)).testBit (t % 64) then 1 else 0
def its (X : Nat) (l : Sc) : List It := l.map fun x => x.1.elim (.snd x.2) fun g => .coin (g + X) x.2
/-- a weight, as its value on the clear vector after the fold coins -/
abbrev Fn := List Q → Array Q → Q
def fT : List (Q × Q) → Array Q → Array Q
  | [], D => D
  | p :: l, D => fT l (if p.1 = 1 then tb ((D.size + 1) / 2) fun i => gd D (2 * i) + p.2 * gd D (2 * i + 1) else tb ((D.size + 1) / 2) fun i => p.1 * gd D (2 * i) + p.2 * gd D (2 * i + 1))
def p2 : List (Q × Q) → List Q → Q
  | p :: l, r :: s => (p.1 + r * (p.1 + p.2)) * p2 l s
  | _, _ => 1
def tn (l : List (Q × Q)) : Fn := fun z D => p2 l z * gd (fT (l.drop z.length) D) 0
def eqL (r : List Q) : List (Q × Q) := r.map fun x => (1 + x, x)
def hor (a : Q) (n : Nat) (c : Nat → Q) : Q := (List.range n).foldr (fun i x => c i + a * x) 0
/-- N + 1 points; r + 1 seeds on the last level -/
structure Lu where
  (R nv np k t N gq gf r : Nat)
abbrev Pv := (Nat → List Q) × (Nat → Q) × (Nat → Q)
variable (f : Fmt) (L : Lu)
def gen (nv x : Nat) : List (Q × Q) := (List.range nv).map fun b => (1, f.om (x / 2 ^ b))
def SY : Array Q := let T := tb 32 f.TF; tb 1024 fun i => sm 8 fun b => if i.testBit b then gd T (i / 256 * 8 + b) else 0
def sym (S : Array Q) (w : Nat → Q) (o s : Nat) : Q := sm 4 fun e => let i := o + s * e; gd S (256 * e + BitVec.toNat (w (i / 16)) / 2 ^ (8 * (i % 16)) % 256)
def dc (S : Array Q) (R : Nat) (w : Nat → Q) : Array Q := tb (2 ^ R) fun j => if R = 7 then sym S w (j / 8 * 32 + j % 8) 8 else if R = 4 then hor (Q.of 2) 4 fun t => sym S w (4 * j + t) 64 else if R = 8 then if j < 128 then sym S w (j / 8 * 32 + j % 8) 8 else w 32 else w j
def Lu.nw : Nat := if L.R = 7 then 32 else if L.R = 8 then 33 else 2 ^ L.R
def eta (w : Nat → Q) (p : Nat) : List Q := let n := L.R + L.nv; let e := (List.range n).map fun i => w (i + n * p); if p < L.np then if L.R = 7 then (e.set 15 (f.om p)).set 16 (f.om (p / 2)) else e else []
def pv (w m : Nat → Q) : Pv := (eta f L w, m, fun i => m (L.np + i))
def comV (k : Pv → VO) : VO := com fun _ => cn (L.gf + f.X) (L.np * (L.R + L.nv)) fun w => rcv (2 * L.np) fun m => k (pv f L w m)
def foldV (P : Pv) : Nat → List Q → Q → (Nat → Q) → VP (List Q × Q × (Nat → Q))
  | 0, rs, v, a => .ret (rs, v, a)
  | n + 1, rs, v, a => .rcv (if rs = [] then 2 else 2 + L.np) fun m => .ch L.gf fun x => foldV P n (rs ++ [x]) (m 0 + x * (v + m 1 + x * m 1)) fun p => a p + (x + (P.1 p).getD rs.length 0) * if rs = [] then P.2.2 p else m (2 + p)
variable (S : Array Q)
def qryV (l : Nat) (P : Pv) (z : List Q) (F : Fn) (v : Q) (a : Nat → Q) (k : Fn → Q → VO) : VO := let o := L.t + (L.t + 1) / 2
  cn L.gq (o + L.np) fun w => let x := xs L.t L.N w L.t; rds l L.nw x fun c => let e := eqA z
    k (fun r D => F (z ++ r) D + ((sm L.np fun j => w (o + j) * tn (eqL ((P.1 j).drop L.R)) r D) + ls x.zipIdx fun y => w y.2 * tn (gen f L.nv y.1) r D))
      (v + ((sm L.np fun j => w (o + j) * a j) + ls c.zipIdx fun y => let d := dc S L.R y.1; w y.2 * sm e.size fun i => gd e i * gd d i))
def q2 : Nat → List Q → Q → VP (List Q × Q)
  | 0, rs, v => .ret (rs, v)
  | n + 1, rs, v => .rcv 2 fun m => .ch 2 fun x => q2 n (rs ++ [x]) (m 0 + x * (v + m 1 + x * m 1))
def lastV (l : Nat) (u : List (List Q)) (s g : Nat → Q) (F : Fn) (v : Q) : VO := lift f.X (q2 L.R [] v) fun a => rcv L.k fun m => cn L.gq ((L.t + 1) / 2) fun w => let x := xs L.t L.N w 0; rds l L.nw x fun c =>
  let D := tb L.k m; let G := tb (L.k + L.r) g; let e := eqA a.1
  if ((x.zip c).all fun y => let d := dc S L.R y.2; tn (gen f 14 y.1) [] G = tn (gen f 6 y.1) [] (tb (L.r + 1) fun j => s j * hor (s (L.r + 1 + j)) (2 ^ L.R) (gd d)) ∧ (sm e.size fun i => gd e i * gd d i) = tn (gen f L.nv y.1) [] D) ∧ a.2 = F a.1 D then ret u fun i => if i < 2 * (L.r + 1) then s i else g (i - 2 * (L.r + 1)) else rej
def opnV (Z : Lu) : List Lu → Lu → Nat → Nat → List (List Q) → Pv → Fn → Q → VO
  | [], L, l, n, u, P, F, v => lift f.X (foldV L P L.R [] v P.2.1) fun a => com fun _ => cn (Z.gf + f.X) (2 * (Z.r + 1)) fun s => rcv (Z.k + Z.r) fun g => qryV f L S l P a.1 F a.2.1 a.2.2 (lastV f Z S n (u ++ [a.1]) s g)
  | U :: r, L, l, n, u, P, F, v => lift f.X (foldV L P L.R [] v P.2.1) fun a => comV f U fun P' => qryV f L S l P a.1 F a.2.1 a.2.2 (opnV Z r U n (n + 1) (u ++ [a.1]) P')
def Lu.op (l b : Nat) : It := .opn l L.nw L.t L.N (lg (L.N + 1)) ((L.t + 1) / 2 + b)
def Lu.cm : List It := [.com, .coin (L.gf + f.X) (L.np * (L.R + L.nv)), .snd (2 * L.np)]
def sch (Z : Lu) : List Lu → Lu → Nat → Nat → List It
  | r, L, l, n => ((List.range L.R).flatMap fun i => [.snd (if i = 0 then 2 else 2 + L.np), .coin (L.gf + f.X) 1]) ++ let q := [.coin L.gq (L.t + (L.t + 1) / 2 + L.np), L.op l L.np]; match r with
    | [] => [.com, .coin (Z.gf + f.X) (2 * (Z.r + 1)), .snd (Z.k + Z.r)] ++ q ++ ((List.range Z.R).flatMap fun _ => [.snd 2, .coin (2 + f.X) 1]) ++ [.snd Z.k, .coin Z.gq ((Z.t + 1) / 2), Z.op n 0]
    | U :: r => U.cm f ++ q ++ sch Z r U n (n + 1)
end VO
open VO
namespace Vs
variable (s : Vs)
def wtF (o : Res) : Fn := fun z D => let b := 13 + s.hb; let e := eqA (z.drop b); if ¬ (o.r0.length = s.LN ∧ o.r1.length = s.LN) then 0 else
  ls [(o.c0, o.r0), (o.c1, o.r1)] fun x => let t := (s.pt o.xr x.2).drop 5; let h := s.hi o.xr x.2
    sm 32 fun j => let l := eqL (t.map (sq j)); let T := fT (l.drop z.length) D; gd o.sg j * (sq j x.1 * (p2 l z * sm h.size fun i => sq j (gd h i) * (gd e (i % e.size) * gd T (i / e.size))))
variable (L : Lu) (r : List Lu) (Z : Lu)
def rest (P : Pv) (c : List Q) (E : En) (v : Q) : VO := lift s.k.f.X (s.back c E v) fun o => opnV s.k.f (SY s.k.f) Z r L 0 2 [] P (s.wtF o) o.v
def schU : List It := its s.k.f.X s.sched ++ sch s.k.f Z r L 0 2
/-- arguments of 0: words after the stages; client coins, weights, claim (as tv); coins and words of the pins of level 0 -/
def tvU (t : Nat) (F : List (List Q)) : Q := if 4 ≤ t then tb4 (t - 4) F else let a := (F.getD · []); let W := (a 0).toArray; let w := (a 5).toArray; let m := (a 6).toArray
  if run (gd W) (s.rest L r Z (pv s.k.f L (gd w) (gd m)) (a 1).reverse (s.ents (a 2) (a 3)) ((a 4).headD 0)) (s.schU L r Z) 0 then 0 else 1
end Vs
end TowerProofs.ReferenceVerifier
