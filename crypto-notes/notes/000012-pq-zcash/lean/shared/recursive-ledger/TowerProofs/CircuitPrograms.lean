import TowerProofs.SlotPrograms
import TowerProofs.KeccakPermutation
/-! Programs in the circuit format: relation, native and symbolic readings over Keccak calls, the leaf's hash layout. Definitions only. -/
namespace TowerProofs.KeccakPrograms
open TowerProofs.SlotProgramsModel
abbrev K := TowerField.K
inductive Wire
  /-- also hints: a view of two committed lanes -/
  | view (m : Nat) (lo hi : List Nat)
  | sum (c : Q) (ls : List (Q × Nat)) (ps : List (Nat × Nat))
  | pub (k : Nat)
structure Prog where
  ncall : Nat
  mp : Array (Array Q)
  w : Array Wire
  az : List Nat
  fx : List (List Nat × List Nat × Q)
def xs (ln : Nat → K) : List Nat → K
  | [] => 0
  | l :: r => ln l ^^^ xs ln r
def wv (P : Prog) (ln pub : Nat → K) (val : Nat → Q) : Wire → Q
  | .view m a b => ap P.mp m (q2 (xs ln a) (xs ln b))
  | .sum c ls ps => dotV (dotV c (ls.map fun t => (t.1, val t.2))) (ps.map (Prod.map val val))
  | .pub k => q2 (pub k) 0
/-- ln = lanes (50 s + 2 l in, + 1 out), val = wires -/
def Prog.Sat (P : Prog) (ln pub : Nat → K) (val : Nat → Q) : Prop :=
  (∀ i x, P.w[i]? = some x → val i = wv P ln pub val x) ∧ (∀ i ∈ P.az, val i = 0) ∧ ∀ r ∈ P.fx, q2 (xs ln r.1) (xs ln r.2.1) = r.2.2
def gate (ln : Nat → K) (s : Nat) : KeccakPerm.S × KeccakPerm.S := (fun l => ln (50 * s + 2 * l), fun l => ln (50 * s + 2 * l + 1))
def lo (x : Q) : K := BitVec.extractLsb' 0 64 x
def hi (x : Q) : K := BitVec.extractLsb' 64 64 x
def mkS (a : List Q) : KeccakPerm.S := fun i => lo (a.getD i 0)
/-- call = Keccak-f on 25 lanes (gives the answer, then input lanes 0..3); mux x = the two halves of x; inp = one lane -/
def nat (π : Par) : PG Q → List K → OP KeccakPerm.S KeccakPerm.S (Option (List Q))
  | .ret a, p => .ret (if p = [] then some a else none)
  | .op (.call _ _ a) k, p => .ask (mkS a) fun y => nat π (k (List.ofFn (fun i => q2 (y i) 0) ++ [0, 1, 2, 3].map fun i => q2 (mkS a i) 0)) p
  | .op .inp k, p => match p with | u :: p => nat π (k [q2 u 0]) p | _ => .ret none
  | .op (.mux x _ _) k, p => nat π (k [q2 (lo x) 0, q2 (hi x) 0]) p
  | .op i k, p => match arith π i with | some o => nat π (k o) p | none => .ret none
/-- views 2 m, 2 m + 1: map m on a lane in the low, high half -/
def Prog.VT (P : Prog) : Array (Array Q) := Array.ofFn (n := 2 * P.mp.size) fun v => (P.mp.getD (v / 2) #[]).extract (64 * (v % 2)) (64 * (v % 2) + 64)
def place (ln pub : Nat → K) (val : Nat → Q) (n : Nat) : Q := if n % 4096 = 0 then q2 (ln (n / 4096)) 0 else if n % 4096 = 1 then val (n / 4096) else if n % 4096 = 2 then val (n / 4096 / 2 ^ 20) * val (n / 4096 % 2 ^ 20) else q2 (pub (n % 4096 - 53)) 0
def lv (v : Nat) (l : List Nat) : Fm := l.map fun l => (4096 * (4096 * l) + v + 1, 1)
def Prog.fw (P : Prog) (i : Nat) : Fm := match P.w[i]? with
  | some (.view m a b) => if m < 2048 then lv (2 * m) a ++ lv (2 * m + 1) b else pl (4096 * i + 1)
  | some (.pub k) => if k < 4000 then pl (53 + k) else pl (4096 * i + 1)
  | _ => pl (4096 * i + 1)
def Prog.row (P : Prog) (i : Nat) : Row := match P.w[i]? with
  | some (.sum c ls ps) => ⟨ps.map (Prod.map P.fw P.fw), (0, c) :: ls.flatMap fun t => scale t.1 (P.fw t.2)⟩
  | _ => ⟨[], P.fw i⟩
/-- the product of two wires as an atom; a sum wire as a form in such atoms -/
def pa (t : Nat × Nat) : Fm := pl (4096 * (2 ^ 20 * t.1 + t.2) + 2)
def Prog.lrow (P : Prog) (o : Fm) (i : Nat) : List Row := match P.w[i]? with
  | some (.sum _ _ ps) => if ps.all (·.2 < 2 ^ 20) then nrm [] (o ++ ((P.row i).c ++ ps.flatMap pa)) :: ps.map fun t => nrm [(P.fw t.1, P.fw t.2)] (pa t) else []
  | _ => []
def half (h : Nat) : Fm → Fm
  | [] => []
  | e :: l => if e.1 = 0 then (0, q2 (if h = 0 then lo e.2 else hi e.2) 0) :: half h l else if e.1 % 4096 = h + 1 then (e.1 - h, 1) :: half h l else half h l
/-- a row on whole lanes is kept and also gives two rows, one per half -/
def split (r : Row) : List Row := if r.ps = [] ∧ r.c.all fun e => e.1 = 0 ∨ e.2 = 1 ∧ (e.1 - 1) % 16777216 < 2 then [r, nrm [] (half 0 r.c), nrm [] (half 1 r.c)] else [r]
def Prog.tb (P : Prog) : Tb := ⟨0, P.VT, #[], (((List.range P.w.size).map fun i => let r := P.row i; nrm r.ps (P.fw i ++ r.c)) ++
  (P.az.map (fun i => let r := P.row i; nrm r.ps r.c) ++ P.fx.map fun r => nrm [] ((0, r.2.2) :: (lv 0 r.1 ++ lv 1 r.2.1))).flatMap split ++
  ((List.range P.w.size).flatMap (fun i => P.lrow (P.fw i) i) ++ P.az.flatMap (P.lrow []))).toArray, #[]⟩
def symK (n : Nat) (τ : Tb) (e : Nat → Fm) (c : Nat) : Ins Fm → List Fm × List Row × Bool
  | .call _ _ a => (List.ofFn (fun i : Fin 25 => lv 0 [50 * c + 2 * i + 1]) ++ [0, 1, 2, 3].map fun i : Fin 25 => lv 0 [50 * c + 2 * i], (List.range 25).map fun g => ⟨[], a.getD g [] ++ lv 0 [50 * c + 2 * g]⟩, c < n)
  | .inp => ([lv 0 [c]], [], true)
  | .mux x _ _ => ([lv 0 [c], lv 0 [c + 2]], [⟨[], x ++ (lv 0 [c] ++ lv 1 [c + 2])⟩], true)
  | i => symI τ e c i
section
variable {σ : Type} (n : Nat) (τ : Tb) (A : Adv σ)
def stepS (s : σ) (i : Ins Fm) : Option (σ × List Fm) :=
  let a := A.next s i; let r := symK n τ (a.2.1.getD · []) a.2.2 i; let q := r.2.1.map fun r => let r := nrm r.ps r.c; (r, A.find r)
  if r.2.2 && q.all fun r => τ.R[r.2]? = some r.1 then some (A.note a.1 (q.map (·.2)), r.1) else none
def sym : PG Fm → σ → Option (List Fm × σ)
  | .ret a, s => some (a, s)
  | .op i k, s => match stepS n τ A s i with | some (s, o) => sym (k o) s | none => none
def rdK (ln : Nat → K) (c : Nat) : Ins Fm → List K
  | .inp => [ln c]
  | _ => []
def tapes (ln : Nat → K) : PG Fm → σ → List K
  | .ret _, _ => []
  | .op i k, s => match stepS n τ A s i with
    | some (s', o) => rdK ln (A.next s i).2.2 i ++ tapes ln (k o) s'
    | none => []
end
def check {σ} (P : Prog) (A : Adv σ) (s : σ) (v : PG Fm) : Bool := (List.range 128).all (fun i => (P.mp.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) && (sym P.ncall P.tb A v s).isSome
/-! ### The leaf's hash layout; kf = feed-forward mode, tl = tag lane -/
section modes
variable {V : Type} [Cst V] (kf : Bool) (tl : Nat)
def g (l : List V) (i : Nat) : V := l.getD i (cst 0)
def fm (ts : List (Nat × V)) (c : Q) (k : V → PG V) : PG V := .op (.form (ts.map fun t => (1, t.1, t.2)) c) fun o => k (g o 0)
/-- k gets the digest and the answer -/
def kc (a : List V) (k : List V → List V → PG V) : PG V := .op (.call 0 0 a) fun y => let d := fun i => (0, g y i) :: if kf then [(0, g y (25 + i))] else []
  fm (d 0) 0 fun u => fm (d 1) 0 fun v => fm (d 2) 0 fun w => fm (d 3) 0 fun x => k [u, v, w, x] (y.take 25)
/-- constants and lanes read; k gets all lanes and those read -/
def fill : List (Option Q) → List V → List V → (List V → List V → PG V) → PG V
  | [], a, w, k => k a w
  | some c :: l, a, w, k => fill l (a ++ [cst c]) w k
  | none :: l, a, w, k => .op .inp fun o => fill l (a ++ [g o 0]) (w ++ [g o 0]) k
/-- a tag lane: read, and tied to the constant t and the position bits in p by map m -/
def tag (p : V) (m : Nat × Q) (k : V → PG V) : PG V := .op .inp fun o => fm [(2 * m.1, g o 0), (2 * m.1 + 1, p)] m.2 fun z => .op (.enf [] z) fun _ => k (g o 0)
/-- the tag lane that holds a nonce: view m of it is a constant -/
def nonce (u : V) (t : Option (Nat × Q)) (k : PG V) : PG V := match t with | some t => fm [(t.1, u)] t.2 fun z => .op (.enf [] z) fun _ => k | none => k
def pb (c : List V) (i : Nat) (k : PG V) : PG V := .op (.pub (i + 1)) fun x => .op (.enf [(cst 1, g c i)] (g x 0)) fun _ => k
def chain (t : V) : Nat → Nat → List V → List V → (List V → PG V) → PG V
  | 0, _, _, d, k => k d
  | n + 1, j, w, d, k => fm [(0, t)] (Q.of (j * 2 ^ 40)) fun u => kc kf ((d ++ w ++ List.replicate tl (cst 0)).take tl ++ [u]) fun x _ => chain t n (j + 1) (w.drop (tl - d.length)) x k
/-- lanes o, o + 1 if b = 0, else o + 4, o + 5, as a product and a sum -/
def mx (c : List V) (o : Nat) (k : V → V → PG V) : PG V := fm [(0, g c o), (0, g c (o + 4)), (1, g c (o + 1)), (1, g c (o + 5))] 0 fun s => fm [(0, g c o), (1, g c (o + 1))] 0 (k s)
def sel4 (b0 b1 : V) (c d : List V) (e : Nat) (k : PG V) : PG V := mx c e fun s u => .op (.dot [(b0, s)] u) fun y => mx c (8 + e) fun s u => .op (.dot [(b0, s)] u) fun z =>
  fm [(0, g y 0), (0, g z 0)] 0 fun s => .op (.dot [] s) fun s => fm [(0, g y 0), (0, g d e), (1, g d (e + 1))] 0 fun u => .op (.enf [(b1, g s 0)] u) fun _ => k
def climb (p : V) : List (Nat × Nat × Nat × Q) → List V → (List V → PG V) → PG V
  | [], d, k => k d
  | s :: l, d, k => inps 16 [] fun c => tag p s.2.2 fun t => fm [(s.1, p)] 0 fun b0 => fm [(s.2.1, p)] 0 fun b1 => sel4 b0 b1 c d 0 <| sel4 b0 b1 c d 2 <|
      kc kf ((c ++ List.replicate tl (cst 0)).take tl ++ [t]) fun x _ => climb p l x k
def sel2 (b : V) (c d : List V) (e : Nat) (k : PG V) : PG V := mx c e fun s u => fm [(0, u), (0, g d e), (1, g d (e + 1))] 0 fun u => .op (.enf [(b, s)] u) fun _ => k
def top (p : V) (b : Option Nat) (c d : List V) (k : PG V) : PG V := match b with
  | some b => fm [(b, p)] 0 fun b => sel2 b c d 0 (sel2 b c d 2 k)
  | none => eq2 c d (eq2 (c.drop 2) (d.drop 2) k)
end modes
inductive HI
  | ar (i : Ins Nat)
  /-- a step that holds the statement and tops; lanes 4..24 -/
  | cap (a : List (Option Q))
  /-- the cap is complete; its first n words (statement, key) become registers -/
  | stm (n : Nat)
  /-- registers: the lanes read, then the answer -/
  | step (a : List (Option Q)) (tg : Option (Nat × Q))
  | seed (a : List Q)
  /-- stratum, shift and number of the position bits in register p; nw words; tag of the column; levels (bit view, bit view, tag); unit o of the cap, or o, o + 1 by bit view b -/
  | qry (x : Nat × Nat × Nat) (p nw : Nat) (t : Nat × Q) (lv : List (Nat × Nat × Nat × Q)) (o : Nat) (b : Option Nat)
structure Tr (V : Type) where (st s0 cap : List V)
def interp {V : Type} [Cst V] (kf : Bool) (tl : Nat) : List HI → Array V → Tr V → PG V
  | [], e, _ => .ret e.toList
  | .ar i :: p, e, s => .op (i.map (e.getD · (cst 0))) fun o => interp kf tl p (e ++ o) s
  | .cap a :: p, e, s => fill a s.st [] fun a w => kc kf a fun d _ => interp kf tl p e ⟨d, d, s.cap ++ w⟩
  | .stm n :: p, e, s => .op (.dot [] (g s.st 0)) fun a => .op (.dot [] (g s.st 1)) fun b => .op (.dot [] (g s.st 2)) fun c => .op (.dot [] (g s.st 3)) fun d =>
      pb s.cap 0 <| pb s.cap 1 <| pb s.cap 2 <| pb s.cap 3 <| interp kf tl p (e ++ s.cap.take n) ⟨a ++ b ++ c ++ d, a ++ b ++ c ++ d, s.cap⟩
  | .step a tg :: p, e, s => fill a s.st [] fun a w => nonce (g a tl) tg <| kc kf a fun d y => interp kf tl p (e ++ w ++ y) ⟨d, s.s0, s.cap⟩
  | .seed a :: p, e, s => .op (.call 0 0 (s.s0 ++ a.map cst)) fun y => interp kf tl p (e ++ y.take 25) s
  | .qry _ r nw t lv o b :: p, e, s => inps nw [] fun w => tag (e.getD r (cst 0)) t fun u => chain kf tl u (1 + (nw - 5) / (tl - 4)) 0 w [] fun d =>
      climb kf tl (e.getD r (cst 0)) lv d fun d => top (e.getD r (cst 0)) b (s.cap.drop (4 * o)) d (interp kf tl p (e ++ w) s)
def start {V : Type} [Cst V] (kf : Bool) (tl : Nat) (cid : List Q) (p : List HI) : PG V := interp kf tl p #[] ⟨cid.map cst, [], []⟩
/-! the body follows the registered layout -/
variable (VT : Array (Array Q))
def selOk (v a : Nat) (σ : Nat → Nat) : Bool := v ≠ 0 && (List.range' a (64 - a)).all fun j => (List.range 128).all fun i => ((VT.getD v #[]).getD i 0).bit j = decide (i = σ j)
def bitOk (v s : Nat) : Bool := (v ≠ 0 ∧ s < 64) && (List.range 128).all fun i => (VT.getD v #[]).getD i 0 = if i = s then 1 else 0
def kj (c : Q) (k j : Nat) : Bool := (lo c).toNat / 2 ^ 32 % 2 ^ 8 = k ∧ (lo c).toNat / 2 ^ 40 % 2 ^ 16 = j
def tagOk (x : Nat × Nat × Nat) (k h : Nat) (t : Nat × Q) : Bool := selOk VT (2 * t.1) 0 id && selOk VT (2 * t.1 + 1) 0 (fun j => if j < x.2.2 - 2 * h then x.2.1 + 2 * h + j else 999) &&
  kj t.2 k h && (lo t.2).toNat % 2 ^ 32 = 2 ^ (x.2.2 - 2 * h) * x.1
def stepOk (kf : Bool) (tl nz : Nat) (a : List (Option Q)) (tg : Option (Nat × Q)) : Bool := (a.length = 21 ∧ (kf ∨ a.drop 17 = [some 0, some 0, some 0, some 0])) &&
  match tg with | some t => selOk VT t.1 32 id && kj t.2 1 nz | none => (a.getD (tl - 4) none).any (kj · 1 nz)
def allAr : List HI → Bool
  | [] => true
  | .ar i :: p => (match i with | .pub _ | .call .. => false | _ => true) && allAr p
  | _ => false
def mute : List HI → Bool
  | [] => true
  | .cap _ :: _ | .step .. :: _ => false
  | _ :: p => mute p
def ends : List HI → Bool
  | [] | .ar .inp :: _ => false
  | .step .. :: p => mute p || ends p
  | _ :: p => ends p
/-- state: steps, words in the cap, seeds, statement seen -/
def okK (kf : Bool) (tl ncap hh nb J hd : Nat) : List HI → Nat → Nat → Nat → Bool → Bool
  | [], _, _, _, sn => sn
  | .ar i :: p, nz, nc, sj, sn => match i with | .pub _ | .call .. => false | .inp => sn && allAr p | _ => okK kf tl ncap hh nb J hd p nz nc sj sn
  | .cap a :: p, nz, nc, sj, sn => let n := a.countP (· = none); (nz < ncap ∧ nc = (tl - 4) * nz ∧ n ≤ tl - 4 ∧ a.take n = List.replicate n none) && stepOk VT kf tl nz a none &&
      okK kf tl ncap hh nb J hd p (nz + 1) (nc + n) sj sn
  | .stm n :: p, nz, nc, sj, _ => (nz = ncap ∧ 4 ≤ nc ∧ n ≤ nc) && okK kf tl ncap hh nb J hd p nz nc sj true
  | .step a tg :: p, nz, nc, sj, sn => decide (ncap ≤ nz) && stepOk VT kf tl nz a tg && okK kf tl ncap hh nb J hd p (nz + 1) nc sj sn
  | .seed a :: p, nz, nc, sj, sn => (0 < nz ∧ sj ≤ J ∧ a.map lo = (List.range' 4 21).map fun i => if i = tl then .ofNat 64 ((if kf then 0 else 0x9f * 2 ^ 56) + 4 * 2 ^ 32 + sj * 2 ^ 40) else 0) &&
      okK kf tl ncap hh nb J hd p nz nc (sj + 1) sn
  | .qry x _ nw t lv o b :: p, nz, nc, sj, sn => (ncap ≤ nz ∧ nb = (nw - 5) / (tl - 4) ∧ nb < 1000 ∧ lv.length = hh + 1 ∧ x.2.1 + x.2.2 ≤ 64 ∧ x.2.2 ≤ 32 ∧ x.2.2 = 2 * (hh + 1) + b.isSome.toNat ∧
      o = 2 ^ b.isSome.toNat * x.1 + hd ∧ 4 * (o + 1 + b.isSome.toNat) ≤ nc) && b.all (bitOk VT · (x.2.1 + 2 * (hh + 1))) && tagOk VT x 2 0 t &&
      (lv.zipIdx.all fun s => bitOk VT s.1.1 (x.2.1 + 2 * s.2) && bitOk VT s.1.2.1 (x.2.1 + 2 * s.2 + 1) && tagOk VT x 3 (s.2 + 1) s.1.2.2) && okK kf tl ncap hh nb J hd p nz nc sj sn
end TowerProofs.KeccakPrograms
