import TowerProofs.ProofCore
import TowerProofs.BatchRelationRows
import TowerProofs.BinaryField
/-! Programs in slot form: the relation, verifier terms over GF(2^128), the validator. -/
namespace TowerProofs.SlotProgramsModel
open TowerProofs.Rows
/-! ### the relation -/
structure Prog where
  (inb ns : Nat)
  cls : Array Nat
  view : Array (Array Q)
  /-- terms (place number outer * 4096 + place, view, coefficient) -/
  form : Array (List (Nat × Nat × Q))
  (sa sb sc sx : Array Nat)
  ct : Array D
  /-- deferred claims: table, slot of the value, slots of the eight factors (none = the vector e_0) -/
  clm : List (Nat × Nat × List (Option (List Nat)))
def q2 (l h : TowerField.K) : Q := h ++ l
/-- call number 2 outer + parity; hint bits by place number; public word 0 is 1 -/
def wd (W : Client) (pub : Nat → Q) (n : Nat) : Q := let p := n % 4096
  if p < 20 then q2 (word (W.cal (2 * (n / 4096) + p % 2)) (p / 2 * 2)) (word (W.cal (2 * (n / 4096) + p % 2)) (p / 2 * 2 + 1))
  else if p < 52 then q2 (mk 64 (W.hnt n)) (mk 64 fun i => W.hnt n (64 + i)) else if p = 52 then 1 else pub (p - 52)
def ctq (inb c : Nat) : Nat := c / 2 / 2 ^ inb * 128 + c / 2 % 64 * 2 + c % 2
def ap (VT : Array (Array Q)) (v : Nat) (x : Q) : Q := let m := VT.getD v #[]; Q.apl (m.getD · 0) x 128
def tsum (VT : Array (Array Q)) (w : Nat → Q) : List (Nat × Nat × Q) → Q
  | [] => 0
  | t :: l => t.2.2 * ap VT t.2.1 (w t.1) + tsum VT w l
def Prog.fv (P : Prog) (w : Nat → Q) (s : Array Nat) (p : Nat) : Q := tsum P.view w (P.form.getD (s.getD p 0) [])
/-- rows as lists of slots: class s holds rows of 2^s slots -/
def Prog.rows (P : Prog) : List (List Nat) := (List.range 13).flatMap fun s => let a := P.cls.getD s 0
  (List.range (((if s = 0 then P.ns else P.cls.getD (s - 1) 0) - a) / 2 ^ s)).map fun r => List.range' (a + r * 2 ^ s) (2 ^ s)
def Prog.rowv (P : Prog) (w : Nat → Q) : List Nat → Q
  | [] => 0
  | p :: l => P.fv w P.sa p * P.fv w P.sb p + P.fv w P.sc p + P.rowv w l
def Prog.Sat (P : Prog) (w : Nat → Q) : Prop := ∀ r ∈ P.rows, P.rowv w r = 0
/-- tv = the true values of the tables -/
def Prog.Tru (P : Prog) (tv : Nat → List (List Q) → Q) (w : Nat → Q) : Prop :=
  ∀ c ∈ P.clm, P.fv w P.sx c.2.1 = tv c.1 (c.2.2.map fun f => (f.map (List.map (P.fv w P.sx))).getD [1])
def Prog.Rows (P : Prog) (tv : Nat → List (List Q) → Q) (pub : Nat → Q) (W : Client) : Prop :=
  (∀ c d, P.ct[ctq P.inb c]? = some d → NPlaneb (W.cal c) d) ∧ P.Sat (wd W pub) ∧ P.Tru tv (wd W pub)

/-! ### verifier terms -/
inductive Ins (V : Type)
  | form (ts : List (Q × Nat × V)) (c : Q)
  | dot (ps : List (V × V)) (c : V)
  | enf (ps : List (V × V)) (c : V)
  | div (a b : V)
  | tab (t : Nat) (f : List (List V))
  | pub (i : Nat)
  | inp
  /-- reads two words; b places (c0, c1) left or right of them -/
  | mux (b c0 c1 : V)
  | call (ctr lf : TowerField.K) (a : List V)
def Ins.map {V W} (f : V → W) : Ins V → Ins W
  | .form ts c => .form (ts.map fun t => (t.1, t.2.1, f t.2.2)) c
  | .dot ps c => .dot (ps.map (Prod.map f f)) (f c)
  | .enf ps c => .enf (ps.map (Prod.map f f)) (f c)
  | .div a b => .div (f a) (f b)
  | .tab t a => .tab t (a.map (List.map f))
  | .pub i => .pub i
  | .inp => .inp
  | .mux b c d => .mux (f b) (f c) (f d)
  | .call t lf a => .call t lf (a.map f)
inductive PG (V : Type)
  | ret (a : List V)
  | op (i : Ins V) (k : List V → PG V)
structure Par where
  VT : Array (Array Q)
  tv : Nat → List (List Q) → Q
  x : Nat → Q
def vw (VT : Array (Array Q)) (v : Nat) (x : Q) : Q := if v = 0 then x else ap VT v x
def formV (VT : Array (Array Q)) (c : Q) : List (Q × Nat × Q) → Q
  | [] => c
  | t :: l => t.1 * vw VT t.2.1 t.2.2 + formV VT c l
def dotV (c : Q) : List (Q × Q) → Q
  | [] => c
  | p :: l => p.1 * p.2 + dotV c l
def arith (π : Par) : Ins Q → Option (List Q)
  | .form ts c => some [formV π.VT c ts]
  | .dot ps c => some [dotV c ps]
  | .enf ps c => if dotV c ps = 0 then some [] else none
  | .div a b => if b = 0 then none else some [a * b⁻¹]
  | .tab t f => some [π.tv t f]
  | .pub i => some [π.x i]
  | _ => none
def d2 (a b : Q) : D := ⟨BitVec.extractLsb' 0 64 a, BitVec.extractLsb' 64 64 a, BitVec.extractLsb' 0 64 b, BitVec.extractLsb' 64 64 b⟩
def mkIn (t lf : TowerField.K) (a : List Q) : In := ⟨d2 (a.getD 0 0) (a.getD 1 0), ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩, d2 (a.getD 2 0) (a.getD 3 0), d2 (a.getD 4 0) (a.getD 5 0)⟩
def out4 (z : In) (y : Out) : List Q := [q2 y.lo.a y.lo.b + q2 y.hi.a y.hi.b, q2 y.lo.c y.lo.d + q2 y.hi.c y.hi.d, q2 y.hi.a y.hi.b + q2 z.cv.a z.cv.b, q2 y.hi.c y.hi.d + q2 z.cv.c z.cv.d]
def nat (π : Par) : PG Q → List Q → OP In Out (Option (List Q))
  | .ret a, p => .ret (if p = [] then some a else none)
  | .op (.call t lf a) k, p => .ask (mkIn t lf a) fun y => nat π (k (out4 (mkIn t lf a) y)) p
  | .op .inp k, p => match p with | u :: p => nat π (k [u]) p | _ => .ret none
  | .op (.mux b c d) k, p => match p with | u :: v :: p => nat π (k (if b = 0 then [c, d, u, v] else [u, v, c, d])) p | _ => .ret none
  | .op i k, p => match arith π i with | some o => nat π (k o) p | none => .ret none

/-! ### symbolic reading. Atom 0 = 1; atom 4096 n + v + 1 = view v of place n -/
abbrev Fm := List (Nat × Q)
def atom (VT : Array (Array Q)) (w : Nat → Q) (n : Nat) : Q := if n = 0 then 1 else vw VT ((n - 1) % 4096) (w ((n - 1) / 4096))
def ev (w : Nat → Q) : Fm → Q
  | [] => 0
  | e :: l => e.2 * w e.1 + ev w l
def merge (e : Nat × Q) : Fm → Fm
  | [] => if e.2 = 0 then [] else [e]
  | f :: l => if e.1 = f.1 then merge (e.1, e.2 + f.2) l else if e.2 = 0 then merge f l else e :: merge f l
def nf (l : Fm) : Fm := match l.mergeSort (fun a b => a.1 ≤ b.1) with
  | [] => []
  | e :: l => merge e l
structure Row where
  ps : List (Fm × Fm)
  c : Fm
deriving DecidableEq
def scale (a : Q) (l : Fm) : Fm := l.map fun e => (e.1, a * e.2)
def key (l : Fm) : Nat := l.foldl (fun s e => (s * 1000003 + e.1 + BitVec.toNat e.2 % 999983) % 2305843009213693951) 0
def nrm : List (Fm × Fm) → Fm → Row
  | [], c => ⟨[], nf c⟩
  | p :: ps, c => match nf p.1, nf p.2 with
    | [], _ => nrm ps c
    | _, [] => nrm ps c
    | [(0, k)], b => nrm ps (scale k b ++ c)
    | a, [(0, k)] => nrm ps (scale k a ++ c)
    | a, b => let r := nrm ps c; ⟨(if key a ≤ key b then (a, b) else (b, a)) :: r.ps, r.c⟩
def pl (n : Nat) : Fm := [(4096 * n + 1, 1)]
def cw (c g : Nat) : Fm := pl (c / 2 * 4096 + 2 * g + c % 2)
def plain (l : Fm) : Bool := l.all fun e => e.1 % 4096 = 1 ∧ e.2 = 1
def formL (c : Q) : List (Q × Nat × Fm) → Fm
  | [] => [(0, c)]
  | t :: l => (t.2.2.map fun e => (e.1 + t.2.1, t.1 * e.2)) ++ formL c l
def hd (l : Fm) : Nat := (l.headD (0, 0)).1
/-- one view whose images are 0 or 1 -/
def isBit (VT : Array (Array Q)) (b : Fm) : Bool := b = [(hd b, 1)] && hd b ≠ 0 && (hd b - 1) % 4096 ≠ 0 && (VT.getD ((hd b - 1) % 4096) #[]).all fun x => x = 0 ∨ x = 1
structure Tb where
  inb : Nat
  VT : Array (Array Q)
  ct : Array D
  R : Array Row
  C : Array (Nat × List (List Fm) × Fm)
def symI (τ : Tb) (e : Nat → Fm) (c : Nat) : Ins Fm → List Fm × List Row × Bool
  | .form ts k => ([nf (formL k ts)], [], ts.all fun t => t.2.1 = 0 ∨ t.2.1 < 4096 ∧ plain t.2.2)
  | .dot ps k => ([e 0], [⟨ps, e 0 ++ k⟩], true)
  | .enf ps k => ([], [⟨ps, k⟩], true)
  | .div a b => ([e 0], ⟨[(e 0, b)], a⟩ :: (if a = [(0, 1)] then [] else [⟨[(e 2, e 1)], [(0, 1)]⟩]), a = [(0, 1)] ∨ a = pl c ∧ (e 1).all fun t => t.1 ≠ 0 ∧ (t.1 - 1) / 4096 = c)
  | .tab t f => ([e 0], [], match τ.C[c]? with | some x => x.1 = t && x.2.1 = f && x.2.2 = e 0 | none => false)
  | .pub i => ([pl (c * 4096 + 52 + i)], [], 0 < i ∧ i < 4000)
  | .inp => ([e 0], [], true)
  | .mux b x y => ([e 0, e 1, e 2, e 3], ⟨[(b, e 0 ++ e 2)], x ++ e 0⟩ :: ⟨[(b, e 1 ++ e 3)], y ++ e 1⟩ :: (if isBit τ.VT b then [] else [⟨[(b, b)], b⟩]), true)
  | .call t lf a => ([cw c 6 ++ cw c 8, cw c 7 ++ cw c 9, cw c 8 ++ cw c 0, cw c 9 ++ cw c 1], [0, 1, 2, 3, 4, 5].map fun g => ⟨[], a.getD g [] ++ cw c g⟩,
      τ.ct[ctq τ.inb c]? = some ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩)
structure Adv (σ : Type) where
  next : σ → Ins Fm → σ × List Fm × Nat
  find : Row → Nat
  note : σ → List Nat → σ
section
variable {σ : Type} (τ : Tb) (A : Adv σ)
def stepS (s : σ) (i : Ins Fm) : Option (σ × List Fm) :=
  let a := A.next s i; let r := symI τ (a.2.1.getD · []) a.2.2 i; let q := r.2.1.map fun r => let r := nrm r.ps r.c; (r, A.find r)
  if r.2.2 && q.all fun r => τ.R[r.2]? = some r.1 then some (A.note a.1 (q.map (·.2)), r.1) else none
def sym : PG Fm → σ → Option (List Fm × σ)
  | .ret a, s => some (a, s)
  | .op i k, s => match stepS τ A s i with | some (s, o) => sym (k o) s | none => none
def rdW (w : Nat → Q) (e : Nat → Fm) : Ins Fm → List Q
  | .inp => [ev w (e 0)]
  | .mux b _ _ => if ev w b = 0 then [ev w (e 2), ev w (e 3)] else [ev w (e 0), ev w (e 1)]
  | _ => []
def tapes (w : Nat → Q) : PG Fm → σ → List Q
  | .ret _, _ => []
  | .op i k, s => match stepS τ A s i with
    | some (s', o) => rdW w ((A.next s i).2.1.getD · []) i ++ tapes w (k o) s'
    | none => []
end
def tr (l : List (Nat × Nat × Q)) : Fm := l.map fun t => (if t.1 % 4096 = 52 ∧ t.2.1 = 0 then 0 else 4096 * t.1 + t.2.1 + 1, t.2.2)
def Prog.fl (P : Prog) (s : Array Nat) (p : Nat) : Fm := tr (P.form.getD (s.getD p 0) [])
def Prog.tb (P : Prog) : Tb := ⟨P.inb, P.view, P.ct,
  (⟨[], []⟩ :: P.rows.map fun r => nrm (r.map fun p => (P.fl P.sa p, P.fl P.sb p)) (r.flatMap (P.fl P.sc))).toArray,
  (P.clm.map fun c => (c.1, c.2.2.map fun f => (f.map (List.map fun p => nf (P.fl P.sx p))).getD [[(0, 1)]], P.fl P.sx c.2.1)).toArray⟩
def Prog.wf (P : Prog) : Bool := (List.range 128).all (fun i => (P.view.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) && P.form.all fun f => f.all (·.2.1 < 4096)
def check {σ} (P : Prog) (A : Adv σ) (s : σ) (v : PG Fm) : Bool := P.wf && (sym P.tb A v s).isSome

/-! ### the node's hash layout, written once for both readings -/
class Cst (V : Type) where cst : Q → V
export Cst (cst)
instance : Cst Q := ⟨id⟩
instance : Cst Fm := ⟨fun c => [(0, c)]⟩
def LF : TowerField.K := 0x1b00000040#64
def ctr (rank kind sub : Nat) : TowerField.K := BitVec.ofNat 64 (kind + 256 * sub + 65536 * rank + 0x7170 * 2 ^ 32)
section modes
variable {V : Type} [Cst V]
def inps : Nat → List V → (List V → PG V) → PG V
  | 0, acc, k => k acc
  | n + 1, acc, k => .op .inp fun o => inps n (acc ++ o) k
/-- n blocks of four words, chained through cv; t i = counter of block i -/
def chain (t : Nat → TowerField.K) : Nat → Nat → List V → List V → (List V → PG V) → PG V
  | 0, _, _, cv, k => k cv
  | n + 1, i, l, cv, k => .op (.call (t i) LF (cv.getD 0 (cst 0) :: cv.getD 1 (cst 0) :: l.take 4)) fun o => chain t n (i + 1) (l.drop 4) (o.take 2) k
/-- a call under the key fd + (0, c) -/
def keyed (t : TowerField.K) (fd : V × V) (c : Q) (m : List V) (k : List V → PG V) : PG V := .op (.form [(1, 0, fd.2)] c) fun o => .op (.call t LF (fd.1 :: o.getD 0 (cst 0) :: m)) k
def squeeze (t : TowerField.K) (fd : V × V) (st : List V) : List Q → List V → (List V → PG V) → PG V
  | [], acc, k => k acc
  | q :: l, acc, k => keyed t fd q st fun o => squeeze t fd st l (acc ++ o) k
/-- steps (bit, key, key) -/
def climb (t : TowerField.K) : List (V × V × V) → List V → (List V → PG V) → PG V
  | [], cur, k => k cur
  | s :: l, cur, k => .op (.mux s.1 (cur.getD 0 (cst 0)) (cur.getD 1 (cst 0))) fun m => .op (.call t LF (s.2.1 :: s.2.2 :: m)) fun o => climb t l (o.take 2) k
/-- a query ends at node j of depth gi -/
structure Qy (V : Type) where
  (gi j : Nat)
  (k0 k1 : V)
  st : List (V × V × V)
def Qy.map {V W} (f : V → W) (q : Qy V) : Qy W := ⟨q.gi, q.j, f q.k0, f q.k1, q.st.map fun s => (f s.1, f s.2.1, f s.2.2)⟩
def cols (rank nb : Nat) : List (Qy V) → List V → List (List V) → (List V → List (List V) → PG V) → PG V
  | [], acc, es, k => k acc es
  | q :: l, acc, es, k => inps nb [] fun w => chain (ctr rank 4) ((nb + 3) / 4) 0 w [q.k0, q.k1] fun d => climb (ctr rank 5 0) q.st d fun d => cols rank nb l (acc ++ w) (es ++ [d]) k
def layer (t : TowerField.K) (fd : V × V) : List Q → List (List V) → List (List V) → (List (List V) → PG V) → PG V
  | [], _, acc, k => k acc
  | q :: l, v, acc, k => keyed t fd q [(v.getD 0 []).getD 0 (cst 0), (v.getD 0 []).getD 1 (cst 0), (v.getD 1 []).getD 0 (cst 0), (v.getD 1 []).getD 1 (cst 0)] fun o => layer t fd l (v.drop 2) (acc ++ [o.take 2]) k
/-- the top tree, lowest layer first; k gets the layers by depth -/
def top (t : TowerField.K) (fd : V × V) : List (List Q) → List (List (List V)) → (List (List (List V)) → PG V) → PG V
  | [], ls, k => k ls
  | q :: l, ls, k => layer t fd q (ls.headD []) [] fun v => top t fd l (v :: ls) k
def eq2 (a b : List V) (k : PG V) : PG V := .op (.enf [(cst 1, a.getD 0 (cst 0))] (b.getD 0 (cst 0))) fun _ => .op (.enf [(cst 1, a.getD 1 (cst 0))] (b.getD 1 (cst 0))) fun _ => k
def ties (ls : List (List (List V))) : List (Nat × Nat) → List (List V) → PG V → PG V
  | q :: l, d :: es, k => eq2 d ((ls.getD q.1 []).getD q.2 []) (ties ls l es k)
  | _, _, k => k
end modes
inductive HI
  | ar (i : Ins Nat)
  /-- dig(ws; rank): two new registers -/
  | dig (rank : Nat) (ws : List Nat)
  /-- start verifying a child: hash its statement, set the registers aside (with the digest), start the transcript at fd; par = registers kept -/
  | ini (rank : Nat) (fd : Nat × Nat) (par ws : List Nat)
  /-- back to the registers set aside, with the last state -/
  | fin
  | snd
  | com
  /-- constants absorbed (zero words, tags) -/
  | cns (l : List Q)
  /-- absorb the digest of the statement; its words become registers -/
  | stm
  | coin (keys : List Q)
  | opn (l nb : Nat) (qs : List (Qy Nat)) (tk : List (List Q))
structure Tr (V : Type) where
  rank : Nat
  first : Bool
  fd : V × V
  out : Array V
  (S D st pe : List V)
  roots : List (List V)
def dig {V : Type} [Cst V] (rank : Nat) (w : List V) (k : List V → PG V) : PG V :=
  .op (.enf [] (cst (if 0 < w.length ∧ w.length ≤ 65536 ∧ rank < 65536 then 0 else 1))) fun _ => chain (fun _ => ctr rank 6 0) ((w.length + 3) / 4) 0 w [cst (q2 0xBB67AE856A09E667#64 0xA54FF53A3C6EF372#64), cst (q2 0x9B05688C510E527F#64 0x5BE0CD191F83D9AB#64 + Q.of (w.length * 2 ^ 96))] k
def interp {V : Type} [Cst V] (κ : Array V → PG V) : List HI → Array V → Tr V → PG V
  | [], e, _ => κ e
  | .ar i :: p, e, s => .op (i.map (e.getD · (cst 0))) fun o => interp κ p (e ++ o) s
  | .dig r ws :: p, e, s => dig r (ws.map (e.getD · (cst 0))) fun d => interp κ p (e ++ d) s
  | .ini r fd par ws :: p, e, _ => let w := ws.map (e.getD · (cst 0)); let a := e.getD fd.1 (cst 0); let b := e.getD fd.2 (cst 0)
      dig r w fun d => interp κ p (par.map (e.getD · (cst 0))).toArray ⟨r, true, (a, b), e ++ d, w, d, [a, b], [], []⟩
  | .fin :: p, _, s => interp κ p (s.out ++ s.st) s
  | .snd :: p, e, s => .op .inp fun o => interp κ p (e ++ o) { s with pe := s.pe ++ o }
  | .com :: p, e, s => inps 2 [] fun o => interp κ p e { s with pe := s.pe ++ o, roots := s.roots ++ [o] }
  | .cns l :: p, e, s => interp κ p e { s with pe := s.pe ++ l.map cst }
  | .stm :: p, e, s => interp κ p (e ++ s.S) { s with pe := s.pe ++ s.D, roots := s.roots ++ [s.D] }
  | .coin keys :: p, e, s => let m := s.pe.length / 4 - 1
      chain (fun i => ctr s.rank 1 (s.first && i = 0).toNat) m 0 s.pe s.st fun st =>
        .op (.call (ctr s.rank 2 (s.first && m = 0).toNat) LF (st.getD 0 (cst 0) :: st.getD 1 (cst 0) :: s.pe.drop (4 * m))) fun o =>
          squeeze (ctr s.rank 3 0) s.fd (o.take 2) keys (o.drop 2) fun c => interp κ p (e ++ c) { s with first := false, st := o.take 2, pe := [] }
  | .opn l nb qs tk :: p, e, s => cols s.rank nb (qs.map (.map (e.getD · (cst 0)))) [] [] fun w es => top (ctr s.rank 5 0) s.fd tk [es.take (2 ^ tk.length)] fun ls =>
      ties ls ((0, 0) :: qs.map fun q => (q.gi, q.j)) (s.roots.getD l [] :: es) (interp κ p (e ++ w) s)
def start {V : Type} [Cst V] (p : List HI) : PG V := interp (fun e => .ret e.toList) p #[] ⟨0, false, (cst 0, cst 0), #[], [], [], [], [], []⟩
/-- The body of one child verification, up to fin, follows the registered layout: ro = places of roots by round, tbl = kinds of tables,
kk = squeeze keys. State: pending words, round, places so far, number of roots, statement seen. -/
def okH (ro : Nat → List Nat) (tbl : Nat → Nat ⊕ Nat) (kk : Nat → Nat → Q) (n0 rank : Nat) : List HI → Nat → Nat → List Nat → Nat → Bool → Bool
  | .fin :: _, _, _, _, _, sn => sn
  | .ar i :: p, n, rd, off, nr, sn => (match i with | .pub _ | .inp | .mux .. | .call .. => false | _ => true) && okH ro tbl kk n0 rank p n rd off nr sn
  | .snd :: p, n, rd, off, nr, sn => okH ro tbl kk n0 rank p (n + 1) rd off nr sn
  | .cns l :: p, n, rd, off, nr, sn => okH ro tbl kk n0 rank p (n + l.length) rd off nr sn
  | .com :: p, n, rd, off, nr, sn => n % 2 = 0 && okH ro tbl kk n0 rank p (n + 2) rd (off ++ [n / 2]) (nr + 1) sn
  | .stm :: p, n, rd, off, nr, _ => (n % 2 = 0 ∧ tbl nr = .inr rank) && okH ro tbl kk n0 rank p (n + 2) rd (off ++ [n / 2]) (nr + 1) true
  | .coin keys :: p, n, rd, off, nr, sn => (n % 4 = 0 ∧ 0 < n ∧ off = ro rd ∧ keys.length ≤ n0 ∧ keys.zipIdx.all fun q => q.1 = kk rd q.2) && okH ro tbl kk n0 rank p 0 (rd + 1) [] nr sn
  | .opn l nb qs tk :: p, n, rd, off, nr, sn => (l < nr ∧ 0 < nb ∧ nb ≤ 1024 ∧ tk.reverse.map (·.length) = (List.range tk.length).map (2 ^ ·) ∧
      qs.all fun q => q.gi ≤ tk.length ∧ q.j < 2 ^ q.gi ∧ 0 < q.gi + q.st.length ∧ tbl l = .inl (q.gi + q.st.length - 1)) && okH ro tbl kk n0 rank p n rd off nr sn
  | _, _, _, _, _, _ => false
def mute : List HI → Bool
  | .fin :: _ => true
  | .ar _ :: p | .opn .. :: p => mute p
  | _ => false
/-- no message after the last coin -/
def ends : List HI → Bool
  | [] | .fin :: _ => false
  | .coin _ :: p => mute p || ends p
  | _ :: p => ends p
def after : List HI → List HI
  | [] => []
  | .fin :: p => p
  | _ :: p => after p
end TowerProofs.SlotProgramsModel
