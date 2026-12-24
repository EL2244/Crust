import LedgerSpec.Completeness
import HostPrograms.BlockPacker
import HostPrograms.GroupPlan
/-! Host code: wallet, actions, fee, approvals, close, gather, over any history host K and serialiser. -/
namespace PrimeDesign
variable (c : Cfg) {Hi : Hist}
/-- All words of one item of the group. -/
structure Ln where (it : Item) (e0 : Nat) (acct : Acct) (avk beta au theta nk cm t mk' al w : W) (pair : W × W) (d ar : W)
def Ln.fee (l : Ln) : Bool := l.it.role = .fee
def padOf (o : Note) (w : W) : List W := [o.rcm, o.pk, num o.v, w]
def line (o : Order) (G : Group) (avk m t : W) (e : Nat) (y : Item) : Pg Ln := do
  let n := y.o; let j := y.own.getD 0; let theta := y.theta
  let nk ← h .prf [G.acct.vr, j, 1]; let cm ← n.cm; let mk ← mkey n nk cm
  match y.role with
  | .spend => do
    let beta ← h .prf [G.acct.vr, j, 0]; let au ← h .ak [avk, beta]; let al ← h .sp [theta, cm]; let w ← h .rk [al, au]
    let p := (← nf mk e, ← nf mk (e + 1)); pure ⟨y, o.e0 n, G.acct, avk, beta, au, theta, nk, cm, t, mk, al, w, p, ← dRoot w t (asc p), ← aRoot m (false, w)⟩
  | .out => do
    let beta ← h .be [y.k]; let au ← h .ak [avk, beta]; let al ← h .ou [theta, n.rcm, n.pk, num n.v]; let w ← h .rk [al, au]
    let p := (← (n.at t).cm, ← h .pad (padOf n w))
    pure ⟨y, o.e0 n, G.acct, avk, beta, au, theta, nk, cm, t, mk, al, w, p, ← dRoot w t (asc p), ← aRoot m (false, w)⟩
  | .fee => do
    let beta ← h .be (y.k :: G.ins); let au ← h .ak [avk, beta]; let al ← h .fm [num n.v, ← h .fb [n.pk, n.rcm], num y.em, num y.fm]; let w ← h .fcw [al, au]
    let chg ← (n.at t).change o.fee e >>= Note.cm
    pure ⟨y, o.e0 n, G.acct, avk, beta, au, theta, nk, cm, t, mk, al, w, (chg, chg), ← fRoot w o.fee chg o.x.vb e t, ← aRoot m (true, w)⟩
def fix (w : Wit Hi) : Bld Hi → Bld Hi → Bld Hi := node c fun _ _ => pure w
def sets (k : Kind) (l r o : List W) : Pg Sets := do pure ⟨0, fill c l, fill c r, fill c o, ← nm c k o⟩
variable (K : HHost Hi) (B : List (List (W × List W))) (s : Hi.St) (R : W → Nat → W)
def secret (l : Ln) : Bld Hi := fix c (.noteStart l.it.o.v l.it.o.psi l.it.o.rcm l.au l.nk) .nil .nil
def clearOne (l : Ln) (e : Nat) : Bld Hi := do
  let x ← nf l.mk' e; let q := K.absent B s (R x e) x e
  fix c .bind (node c (fun a _ => do pure (.clearOpen (← q.w a) x)) q.b .nil) (secret c l)
def aged (l : Ln) : Nat → Bld Hi
  | 0 => let q := K.member B s (R l.cm l.e0) l.cm l.e0; node c (fun _ a => do pure (.oldOpen (← q.w a))) (clearOne c K B s R l l.e0) q.b
  | n + 1 => fix c .liveExtend (aged l n) (clearOne c K B s R l (l.e0 + n + 1))
def able (l : Ln) : Bld Hi := if K.now s ≤ l.e0 then node c (fun _ _ => do pure (.liveOpen (← K.born B s l.cm l.e0) l.e0)) (secret c l) .nil
  else aged c K B s R l (K.now s - l.e0 - 1)
def action (l : Ln) : Bld Hi := let sw := decide (l.pair.2 < l.pair.1)
  if l.it.role = .spend then do
    let d ← fix c (.spendRoot l.theta l.au l.nk l.t sw) (fix c .spendAttach (able c K B s R l) (secret c l)) .nil
    match d.2 with | some (.act a _ _) => K.lift B s (K.now s) a (pure d) | _ => .fail
  else fix c (.outputRoot l.theta l.au l.t (K.tip s (K.now s)) sw) (fix c (.outputAttach l.it.o.rcm l.it.o.pk l.it.o.v) .nil .nil) .nil
def actions (l : Ln) : List Ln → Bld Hi
  | [] => action c K B s R l
  | l' :: r => node c (fun _ _ => do pure (.merge (← sets c .act [l.d] ((l' :: r).map (·.d)) ((l :: l' :: r).map (·.d))))) (action c K B s R l) (actions l' r)
def bundle (o : Order) (f : Ln) : List Ln → Bld Hi
  | [] => fix c (.feeStart f.it.o.pk f.t f.it.o.rcm f.au (K.tip s (K.now s)) (K.now s) f.it.em) .nil .nil
  | l :: r => node c (fun _ _ => do pure (.feeJoin (f.it.o.at f.t) f.au o.fee o.x.vb (K.now s) f.it.em f.it.fm
      (← sets c .act ((l :: r).map (·.d)) [] ((l :: r).map (·.d) ++ [f.d]))))
      (actions c K B s R l r) .nil
/-- The policy opened, m, the list's start and head. -/
structure Pol where (ls : List W) (kr hv avk m c0 cl : W)
def auths (a : Acct) (z : Pol) (ls : List Ln) (b : Bld Hi) (next left : Nat) : List (Nat × Str) → Bld Hi
  | [] => node c (fun _ _ => do pure (.authWalk z.avk z.m (some (num next)) z.c0 (ls.map fun l => (l.fee, l.al, l.beta)) (← sets c .act [] [] (ls.map (·.ar))))) b .nil
  | k :: r => auths a z ls (node c (fun _ _ => do pure (.authSign ⟨a.alg, a.t, z.kr, z.hv, z.m, z.cl, next, left, ← get a.ks[k.1]?, k.1,
      ← sibs .kn (fun l => pure (l.headD 0)) 1 k.1 4 z.ls, k.2⟩)) b .nil) (k.1 + 1) (left - 1) r
def rootsOf (f : Ln) (as : List Ln) : List W := f.d :: f.ar :: as.map (·.d) ++ as.map (·.ar)
/-- A group opened: account, signatures, policy, lines, account word. -/
structure Gp where (a : Acct) (sg : List (Nat × Str)) (z : Pol) (ls : List Ln) (u : W)
/-- Approvals join one by one; the last name is on fin. -/
def joins (fin : List W) (b : Bld Hi) (cur : List W) : List Gp → Bld Hi
  | [] => b
  | g :: r => let nx := if r.isEmpty then fin else cur ++ g.ls.map (·.ar)
    joins fin (node c (fun _ _ => do pure (.merge (← sets c .act cur (g.ls.map (·.ar)) nx))) b (auths c g.a g.z g.ls .nil 0 g.a.t g.sg)) nx r
def rank (zs : List Gp) : List Gp := zs.mergeSort fun p q => swap p.u ≤ swap q.u
def closed (o : Order) (zs : List Gp) (f : Ln) (as : List Ln) : Bld Hi :=
  fix c .close (joins c (sorted (rootsOf f as)) (bundle c K B s o.R o f as) (as.map (·.d) ++ [f.d]) (rank zs)) .nil
def lines1 (o : Order) (m t : W) (e : Nat) (g : Group × List (Nat × Str)) : Pg Gp := do
  let a := g.1.acct
  let ls ← a.ks.mapM leaf; let kr ← tree .kn (fun l => pure (l.headD 0)) 1 4 ls; let hv ← h .hv [a.vr]; let avk ← h .pol [num a.alg, num a.t, kr, hv]
  let l ← g.1.items.mapM (line o g.1 avk m t e)
  let c0 ← h .c0 []
  let cl ← links c0 (l.map fun l => (l.fee, l.w))
  pure ⟨a, g.2, ⟨ls, kr, hv, avk, m, c0, cl⟩, l, ← h .on [avk, m]⟩
def lines (o : Order) (e : Nat) : Pg (List Gp × List Ln) := do
  let m ← o.x.m; let zs ← o.gs.mapM (lines1 o m (← o.x.txid) e); pure (zs, zs.flatMap (·.ls))
def order (ls : List Ln) : List Ln := (ls.filter (!·.fee)).mergeSort (·.w ≤ ·.w)
variable (ser : Tx → Str) (v : View Hi)
def pay0 (o : Order) : Pg (Dag Hi × (Str → Str)) := do
  let z ← lines o (K.now v.st)
  let f ← get (z.2.filter (·.fee)).head?
  let d ← closed c K v.arch v.st o z.1 f (order z.2)
  let _ ← d.1.ev c fun _ => none
  let b : Body := ⟨o.x, (order z.2).map (·.pair), o.fee, f.pair.1⟩
  let y ← one c Hi v.st v.ch.len (K.tip v.st (K.now v.st)) b o.tsg
  pure ((d.1.flat 0).1, fun pf => ser ⟨b, o.tsg, some ⟨K.tip v.st (K.now v.st), y.1, [], pf⟩⟩)
/-- Stamp p, lifted, cut to the words with g. -/
def piece (e : Nat) (p : Nat × W × List W) (Y : W) (g : W → Bool) : Bld Hi :=
  node c (fun _ _ => do pure (.gather (← sets c .wd p.2.2 [] (p.2.2.filter g)) (← nm c .wd (p.2.2.filter (!g ·))) (fill c (p.2.2.filter (!g ·)))))
    (K.lift v.arch v.st e p.2.1 (pure (.old p.1, some (.stamp p.2.1 Y)))) .nil
def olds (p q : Nat × W × List W) (Y Z : W) (i : Nat) : Option (Obj Hi) :=
  if i = p.1 then some (.stamp p.2.1 Y) else if i = q.1 then some (.stamp q.2.1 Z) else none
def join0 (e n : Nat) (p q : Nat × W × List W) (k : List W) : Pg (Dag Hi) := do
  let Y ← nm c .wd p.2.2; let Z ← nm c .wd q.2.2; let g := fun x => decide (x ∈ k); let g' := fun x => decide (x ∈ k ∧ x ∉ p.2.2)
  let d ← node c (fun _ _ => do pure (.gather (← sets c .wd (p.2.2.filter g) (q.2.2.filter g') k) (← nm c .wd []) (fill c []))) (piece c K v e p Y g) (piece c K v e q Z g')
  let _ ← d.1.ev c (olds p q Y Z)
  pure (d.1.flat n).1
def budget : Nat := 2 ^ (c.cb + c.cd + 19) * ((v.arch.flatMap (·.flatMap (·.2))).length + v.ch.len + 2 ^ 16)
def host : Host Hi where
  pay v o := cap (pay0 c (K.held c v.arch.length) ser v o) (budget c v * o.items.length * (v.ch.len / 2 ^ c.lgE + 2))
  join v e n p q k := cap (join0 c K v e n p q k) (budget c v)
  pack v us := cap (pack0 c v us) (budget c v / 2)
end PrimeDesign
