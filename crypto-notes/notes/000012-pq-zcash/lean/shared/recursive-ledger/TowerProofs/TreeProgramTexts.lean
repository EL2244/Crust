import TowerProofs.SlotPrograms
/-! The tree programs (those of Top), written once for both readings; child verifiers are register programs. -/
namespace TowerProofs.SlotProgramsModel
variable {V : Type} [Cst V]
/-- a child verifier; fds = the digests of the formats it serves (several: picked by hidden one-hot bits) -/
structure Kid where
  (rank ns : Nat)
  fds : List (Q × Q)
  body : List HI
def h0 (l : List V) : V := l.getD 0 (cst 0)
def child (c : Kid) (fd : V × V) (par S : List V) (k : List V → PG V) : PG V := dig c.rank S fun d => interp (fun _ => k d) c.body (par.drop 1).toArray ⟨c.rank, true, fd, #[], S, d, [fd.1, fd.2], [], []⟩
def out2 (i : Nat) (a : List V) (k : PG V) : PG V := .op (.pub i) fun x => .op (.pub (i + 1)) fun y => eq2 a [h0 x, h0 y] k
def com (i : Nat) (k : V → PG V) : PG V := .op .inp fun u => .op (.pub i) fun x => .op (.enf [(cst 1, h0 u)] (h0 x)) fun _ => k (h0 u)
def sum2 (a b : V) (c : Q) (k : V → PG V) : PG V := .op (.form [(1, 0, a), (1, 0, b)] c) fun o => k (h0 o)
def m2 (a b : V × V) (k : V × V → PG V) : PG V := .op (.form [(Q.of (2 ^ 121), 0, b.2)] 0) fun t => sum2 b.1 b.2 0 fun s =>
  .op (.dot [(a.1, b.1), (a.2, h0 t)] (cst 0)) fun x => .op (.dot [(a.1, b.2), (a.2, s)] (cst 0)) fun y => k (h0 x, h0 y)
def bitv (bv : Nat → Nat) (b : List V) (i : Nat) (k : V → PG V) : PG V := .op (.form [(1, bv (i % 128), b.getD (i / 128) (cst 0))] 0) fun t => k (h0 t)
def obit (bv : Nat → Nat) (nb : Bool) (b : List V) (i : Nat) (k : V → PG V) : PG V := if nb then bitv bv b i k else k (cst 1)
/-- product of (g + item)^bit over n items of stride w; bv j = the view that reads bit j; nb = false: no bits -/
def fpr (bv : Nat → Nat) (nb : Bool) (w : Nat) (g : V × V) (b : List V) : Nat → Nat → List V → V × V → (V × V → PG V) → PG V
  | 0, _, _, a, k => k a
  | n + 1, i, s, a, k => obit bv nb b i fun t => sum2 g.1 (h0 s) 1 fun u => sum2 g.2 (h0 s.tail) 0 fun v =>
      .op (.dot [(t, u)] (cst 0)) fun x => .op (.dot [(t, v)] (cst 0)) fun y => sum2 (h0 x) (cst 0) 1 fun x => m2 a (x, h0 y) fun a => fpr bv nb w g b n (i + 1) (s.drop w) a k
def cut (bv : Nat → Nat) (g : V × V) (n : Nat) (s d : List V) (o : Nat) : PG V := inps ((n + 127) / 128) [] fun b => dig 256 (d ++ b) fun c => out2 o c <|
  fpr bv true 2 g b n 0 s (cst 1, cst 0) fun a => out2 (o + 2) [a.1, a.2] (.ret [])
def pick {α} (w l : Nat) : Nat → List α → List α
  | 0, _ => []
  | n + 1, s => s.take l ++ pick w l n (s.drop w)
def hot (bv : Nat → Nat) (w : V) : List (Q × Q) → Nat → V → V × V → (V → V × V → PG V) → PG V
  | [], _, s, a, k => k s a
  | q :: l, i, s, a, k => bitv bv [w] i fun t => .op (.enf [(t, s)] (cst 0)) fun _ => sum2 s t 0 fun s => .op (.form [(1, 0, a.1), (q.1, 0, t)] 0) fun x =>
      .op (.form [(1, 0, a.2), (q.2, 0, t)] 0) fun y => hot bv w l (i + 1) s (h0 x, h0 y) k
def bits (bv : Nat → Nat) (w : V) : Nat → Nat → List V → (List V → PG V) → PG V
  | 0, _, a, k => k a
  | n + 1, i, a, k => bitv bv [w] i fun t => bits bv w n (i + 1) (a ++ [t]) k
/-- k gets the format digest, and the class word with the words that the body keeps -/
def fmt (bv : Nat → Nat) (c : Kid) (k : V × V → List V → PG V) : PG V := match c.fds with
  | [q] => k (cst q.1, cst q.2) []
  | l => .op .inp fun w => hot bv (h0 w) l 0 (cst 0) (cst 0, cst 0) fun s a => .op (.enf [(cst 1, s)] (cst 1)) fun _ => .op (.dot [] a.1) fun x => .op (.dot [] a.2) fun y => bits bv (h0 w) l.length 0 [h0 w, h0 x, h0 y] (k (h0 x, h0 y))
def optD (z : Bool) (r : Nat) (w : List V) (k : Unit → PG V) : PG V := if z then dig r w fun d => out2 3 d (k ()) else k ()
def kid2 (bv : Nat → Nat) (c : Option Kid) (S : List V) (k : Unit → PG V) : PG V := match c with | some c => fmt bv c fun fd par => child c fd par S fun _ => k () | none => k ()
def salted (z : Bool) (x : List V) (k : List V → PG V) : PG V := if z then inps 2 [] fun t => dig 512 (x ++ t) k else k x
def lists (r ns n : Nat) : Nat → List V → List V → (List V → List V → PG V) → PG V
  | 0, d, s, k => k d s
  | m + 1, d, s, k => inps ns [] fun t => dig r t fun x => lists r ns n m (d ++ x) (s ++ t.take (2 * n)) k
def sealK (K t x : List V) (i : Nat) (k : V → PG V) : PG V := sum2 (h0 (x.drop i)) (h0 (K.drop (6 + i))) 0 fun c => .op (.dot ((K.drop i).zip t).tail (cst 0)) fun a => sum2 c (h0 a) 0 fun c =>
  .op (.dot (((K.drop i).zip t).take 1) c) fun o => k (h0 o)
def childS (c : Kid) (fd : V × V) (par S : List V) (k : List V → List V → PG V) : PG V :=
  dig c.rank S fun d => interp (fun s => k d s.toList) c.body (par.drop 1).toArray ⟨c.rank, true, fd, #[], S, d, [fd.1, fd.2], [], []⟩
def own1 (self : Bool) (b0 b1 g : V) (q : Q) (k : V → PG V) : PG V := .op (if self then .dot [(b1, g)] (cst 0) else .form [(q, 0, b1)] 0) fun x => .op (.form [(q, 0, b0), (1, 0, h0 x)] 0) fun x => k (h0 x)
/-- t = 1 iff s < e on the n bits from position i -/
def less (bv : Nat → Nat) (e s : V) : Nat → Nat → V → (V → PG V) → PG V
  | 0, _, t, k => k t
  | n + 1, i, t, k => bitv bv [e] i fun a => bitv bv [s] i fun b => sum2 a b 0 fun u => sum2 a t 0 fun v => .op (.dot [(u, v)] t) fun t => less bv e s n (i + 1) (h0 t) k
def jn (t b x y : V) (k : V → PG V) : PG V := sum2 b x 0 fun u => .op (.enf [(t, u)] (cst 0)) fun _ => sum2 b y 0 fun u => .op (.dot [(t, u)] b) fun o => k (h0 o)
def joins (bv : Nat → Nat) (w : V) : Nat → Nat → List V → V × V → (V × V → PG V) → PG V
  | 0, _, _, b, k => k b
  | n + 1, i, s, b, k => bitv bv [w] i fun t => jn t b.1 (h0 s) (h0 (s.drop 2)) fun u => jn t b.2 (h0 s.tail) (h0 (s.drop 2).tail) fun v => joins bv w n (i + 1) (s.drop 4) (u, v) k
def depth (bv : Nat → Nat) (self : Bool) (d : V) (k : List V → PG V) : PG V := if self then .op .inp fun s => .op (.dot [] d) fun e => less bv (h0 e) (h0 s) 32 0 (cst 0) fun t => .op (.enf [(cst 1, t)] (cst 1)) fun _ => k [h0 s] else k []
inductive Top
  | C (c : Kid)
  /-- n + 1 intervals; self: the second format is the one named by the common words, with a smaller depth word -/
  | H (c : Kid) (n : Nat) (self : Bool)
  | m (c : Kid)
  | x (c : Kid) (n : Nat)
  | s (rank ns n : Nat)
  | S (rank ns n : Nat)
  /-- the top with Cm in Com form: key (6 words) and shift (2) end the statement -/
  | v (c : Kid) (n : Nat)
  /-- n clients of w + 4 + tw words (w digest words, cd, product, tw further words); z: export the digest of digests; c2: the merge node over them; salt: export Cm -/
  | y (c : Kid) (n w tw : Nat) (z : Bool) (c2 : Option Kid) (salt : Bool)
def Top.pg (bv : Nat → Nat) : Top → PG V
  | .m c => fmt bv c fun fd par => inps c.ns [] fun S => child c fd par S fun d => out2 1 d (.ret [])
  | .x c n => fmt bv c fun fd par => com 1 fun g => com 2 fun h => inps c.ns [] fun S => child c fd par S fun d => cut bv (g, h) n S d 3
  | .s r ns n => com 1 fun g => com 2 fun h => inps ns [] fun S => dig r S fun d => out2 3 d (cut bv (g, h) n S d 5)
  | .S r ns n => com 1 fun g => com 2 fun h => lists r ns n 15 [] [] fun d S => inps 2 d fun d => dig 2 d fun d => out2 3 d (cut bv (g, h) (15 * n) S d 5)
  | .v c n => fmt bv c fun fd par => com 1 fun g => com 2 fun h => inps (c.ns - 2) [] fun S => child c fd par (g :: h :: S) fun _ => inps (if n = 1 then 0 else (n + 127) / 128) [] fun b =>
      fpr bv (n ≠ 1) 4 (cst 0, cst 0) b n 0 (S.drop 2) (cst 1, cst 0) fun p => dig (256 + c.rank) (b ++ List.replicate (b.length % 2) (cst 0) ++ pick 4 2 n S ++ par.take 1) fun x =>
      inps 5 [] fun t => inps 8 [] fun K => sealK K t x 0 fun u => sealK K t x 1 fun v => dig 512 (u :: v :: t) fun y => out2 3 y <| out2 5 [p.1, p.2] <|
      out2 7 (K.take 2) <| out2 9 ((K.drop 2).take 2) <| out2 11 ((K.drop 4).take 2) <| out2 13 (K.drop 6) (.ret [])
  | .C c => fmt bv c fun fd par => inps c.ns [] fun S => childS c fd par S fun d t => inps 2 [] fun x => dig 1536 (d ++ [h0 t, h0 t.tail]) fun s => out2 1 x <| dig 1537 (x ++ s) fun y => out2 3 y (.ret [])
  | .H c n self => .op .inp fun w => com 1 fun g => com 2 fun h => bitv bv [h0 w] 0 fun b0 => bitv bv [h0 w] 1 fun b1 => sum2 b0 b1 1 fun z => .op (.enf [] z) fun _ =>
      own1 self b0 b1 g (c.fds.headD (0, 0)).1 fun x => own1 self b0 b1 h (c.fds.headD (0, 0)).2 fun y => .op (.dot [] x) fun x => .op (.dot [] y) fun y => com 3 fun d => depth bv self d fun e => inps (4 * (n + 1)) [] fun S =>
      .op .inp fun v => joins bv (h0 v) n 1 (S.drop 4) (h0 (S.drop 2), h0 (S.drop 2).tail) fun b => out2 4 (S.take 2) <| out2 6 [b.1, b.2] <|
      child c (h0 x, h0 y) [h0 w, h0 x, h0 y, b0, b1] ((if self then [g, h] else []) ++ e ++ S) fun _ => .ret []
  | .y c n w tw z c2 salt => fmt bv c fun fd par => com 1 fun g => com 2 fun h => inps (c.ns - 2) [] fun S => child c fd par (g :: h :: S) fun _ =>
      inps (if n = 1 then 0 else (n + 127) / 128) [] fun b => fpr bv (n ≠ 1) (w + 4 + tw) (cst 0, cst 0) b n 0 (S.drop (w + 2)) (cst 1, cst 0) fun p =>
      optD z (c.rank - 15) (pick (w + 4 + tw) w n S) fun _ => kid2 bv c2 (pick (w + 4 + tw) w n S) fun _ =>
      dig (256 + c.rank) (b ++ List.replicate (b.length % 2) (cst 0) ++ pick (w + 4 + tw) 2 n (S.drop w) ++ par.take 1) fun x => salted salt x fun x =>
      out2 (3 + 2 * z.toNat) x (out2 (3 + 2 * z.toNat + 2) [p.1, p.2] (.ret []))
def bitOk (VT : Array (Array Q)) (bv : Nat → Nat) : Bool := (List.range 128).all fun j => bv j ≠ 0 ∧ (List.range 128).all fun i => (VT.getD (bv j) #[]).getD i 0 = if i = j then 1 else 0
end TowerProofs.SlotProgramsModel
