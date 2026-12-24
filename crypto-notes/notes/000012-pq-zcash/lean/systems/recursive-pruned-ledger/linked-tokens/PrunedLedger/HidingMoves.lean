import PrunedLedger.RecursiveDesign
import Ledger.LazyOracleTerms
/-! # The moves, for the recursive design. The real game runs Plan, Prove and Accept on a function ω;
Leak runs the same code on terms. -/
namespace PrunedLedger
open Hide
/-- C, nmax and K by branch number; ν is the largest -/
structure Rows extends Params where row : Nat → Nat × Nat × Nat
instance : Coe Rows Params := ⟨Rows.toParams⟩
def Rows.of (P : Rows) (ext : List Nat) : Params :=
  { P.toParams with C := (P.row (ext.getD 0 0)).1, nmax := (P.row (ext.getD 0 0)).2.1, K := (P.row (ext.getD 0 0)).2.2 }
structure Rows.Ok (P : Rows) : Prop extends P.toParams.Ok where row : ∀ ext, (P.of ext).Ok
inductive Acc | single (i : Nat) | shared (lab lz thr i : Nat) (l : List Nat)
def Acc.mem : Acc → List Nat | .single i => [i] | .shared _ _ _ i l => i :: l
def Acc.thr : Acc → Nat | .single _ => 1 | .shared _ _ t .. => t
/-- Key i is (device, kind, label). An account lists its keys; lam and file go by branch number. The first word of a request's text picks the places sg of its signers; the rest is the memo. -/
structure Setup extends Scheme Nat where
  (nk : Nat) (lam : Nat → Nat) (file : Nat → M.File) (key : Nat → Nat × Nat × Nat) (acct : Nat → Acc) (sg : Nat → Nat → List Nat)
  kinj : Function.Injective key
  ainj : Function.Injective acct
  lt : ∀ a, ∀ i ∈ (acct a).mem, i < nk
instance : Coe Setup (Scheme Nat) := ⟨Setup.toScheme⟩
variable (P : Rows) (S : Setup) {U : Nat}

/-- a note is named by its plan (output i of the request, or the change at a fee) or written out -/
inductive NoteName | out (p i : Nat) | change (p fee : Nat) | plain (N : Note Nat)
inductive Payee (U : Nat) | addr (a : Fin U) (k : Nat) | word (pk : Nat)
/-- fresh i is the i-th secret z (new, or used before); chosen z is the adversary's -/
inductive ZName | fresh (i : Nat) | chosen (z : Nat)
structure Ask (U : Nat) where
  (ins : List (Nat × NoteName)) (outs : List (Payee U × Nat)) (pks : Payee U) (w cap : Nat) (vb : Int)
  (id : Nat) (ext : List Nat) (eb : Nat) (text : List Nat)
inductive Move (U : Nat)
  | address (a : Fin U) (k : Nat) | opn (N : NoteName) | list (a : Fin U) (k : Nat) (N : NoteName) (f : Nat)
  | credit (a : Fin U) (k : Nat) (N : NoteName) (ch : Chain) | plan (a : Fin U) (q : Ask U) (z : ZName)
  | release (p : Nat) (ch : Chain) (ℓ fee : Nat) | job (p j : Nat) | jobS (p j : Nat)
  | corrupt (a : Fin U) | steal (p : Nat)
  | press (p : Nat) | cache (a : Fin U) (k : Nat) (N : NoteName) | view (a : Fin U)   -- a request, χ, (avk, vr)
inductive Reply | refuse | words (l : List Nat) | form (Y : Form) (an : Nat)
/-- records of V and S, and the cc words of each plan -/
structure Box where (v : List Inst) (s : List (Nat × Nat × Nat)) (m : List (List Nat))
/-- The adversary. A witness comes to the box with a list D that holds the calls of its check. -/
inductive Adv (U : Nat) | out (b : Bool) | ask (c : Call) (k : Nat → Adv U)
  | boxV (x : Inst) (w : Wit) (D : List Call) (k : Adv U)
  | boxS (x : Nat × Nat × Nat) (s : SWit Nat) (D : List Call) (k : Adv U)
  | look (k : Box → Adv U) | move (m : Move U) (k : Reply → Adv U)
def Inst.outs (x : Inst) : List Nat :=
  x.prev :: x.A :: x.pairs.flatMap (fun p => [p.1, p.2]) ++ (x.last.map (·.2)).toList
/-- The box asks less than any row: descriptors, pairs and cm* are 0 or values of listed calls. -/
def Box.addV (_ : Params) (B : Box) (H : Hash Nat) (x : Inst) (_ : Wit) (D : List Call) : Box :=
  if ∀ y ∈ x.outs, y ∈ 0 :: D.map (·.val H) then { B with v := x :: B.v } else B
def Box.addS (B : Box) (H : Hash Nat) (x : Nat × Nat × Nat) (s : SWit Nat) (D : List Call) : Box :=
  if s.calls H x.2.2 ⊆ D ∧ Sj P H S x.1 x.2.1 x.2.2 s then { B with s := x :: B.s } else B

/-! ## Honest code, on words or on terms -/
section
variable {W : Type} [NatCast W]
local notation:max "♯" n:max => ((n : Nat) : W)
structure Env (U : Nat) (W : Type) where
  (H : Hash W) (sk : Fin U → W) (z : Nat → W) (K : Fin U → Keys W)
  (r : Nat → W) (vr : Fin U → W) (eo : List Nat → Bool) (tk : Fin U → List Nat → List W) (ros seeds : Fin U → List W)
section
variable (H : Hash W) (at' vk : Nat → W)
def Setup.kid (i c : Nat) : W := H .kid [at' (2 * (S.key i).1), c]
def Setup.sk (i : Nat) : W := H .acc [S.kid H at' i 1, (S.key i).2.1, (S.key i).2.2]
def Setup.tk (i : Nat) : W := H .tk [H .prf [S.kid H at' i 2, (S.key i).2.1, (S.key i).2.2]]
def Setup.leaves (x : Acc) : List W := x.mem.map fun i => H .lf [vk i, S.tk H at' i]
def Setup.vr : Acc → W
  | .single i => H .key [S.sk H at' i, ♯4]
  | .shared lab lz thr i l => H .vr (♯lab :: ♯lz :: (i :: l).map fun m =>
      H .acc (S.kid H at' m 1 :: ♯2 :: ♯lab :: ♯lz :: ♯thr :: S.leaves H at' vk (.shared lab lz thr i l)))
/-- at' gives seeds and z, vk the public keys, tr the tree of depth 4 -/
def Setup.env (tr : List W → W) : Env U W where
  H := H
  sk a := S.sk H at' ((S.acct a).mem.headD 0)
  z i := at' (2 * i + 1)
  K a := let x := S.acct a; let vr := S.vr H at' vk x
    ⟨H .pol [x.thr, tr (S.leaves H at' vk x), H .hv [vr]], H .key [vr, ♯3], fun k => H .key [vr, ♯1, k],
      fun k => H .key [vr, ♯2, k], fun e => let b := e.getD 1 0
        if S.file b = .Sp ∧ S.lam b < x.thr then some (S.lam b, S.sg a (e.getD 0 0)) else none⟩
  r i := sigKey H (S.sk H at' i)
  vr a := S.vr H at' vk (S.acct a)
  eo e := S.file (e.getD 0 0) = .Eo
  tk a e := (S.sg a (e.getD 0 0)).map fun π => S.tk H at' ((S.acct a).mem.getD π 0)
  ros a := (S.acct a).mem.flatMap (fun i => [sigKey H (S.sk H at' i), S.tk H at' i]) ++
    [♯(S.acct a).thr, H .hv [S.vr H at' vk (S.acct a)]]
  seeds a := (S.acct a).mem.map fun i => at' (2 * (S.key i).1)
end
structure Entry (U : Nat) (W : Type) where (a : Fin U) (q : Req W) (z : W) (dec : W → Nat)
structure Hon (U : Nat) (W : Type) where (plans : List (Entry U W)) (corrupt chosen : List (Fin U))
variable (E : Env U W) (h : Hon U W)
def Entry.plan (e : Entry U W) : Plan W := PrunedLedger.plan (P.of e.q.ext) E.H (E.K e.a) e.q e.z e.dec e.q.text.tail
def Entry.co (e : Entry U W) : Nat → Nat → W := coin E.H (E.K e.a) e.q e.z
/-- η = H(η', A_0) and the token key `tk` of slot number i; slot 0 is linked; slots beyond the signers have host keys -/
def Entry.slot (e : Entry U W) (i : Nat) : List W :=
  [E.H .eta [e.co E 7 (3 + 2 * i), (popen (P.of e.q.ext) E.H (E.K e.a) e.q e.z e.dec 0).desc E.H], (E.tk e.a e.q.text).getD i (E.H .tk [e.co E 7 (4 + 2 * i)])]
def Entry.ots (e : Entry U W) : List W := (List.range (if E.eo e.q.ext then 1 else 0)).map fun i => E.H .ot (e.slot P E i)
def Entry.cell (e : Entry U W) (j : Nat) : Cell W := pcell (P.of e.q.ext) E.H (E.K e.a) e.q e.z e.dec j
def Entry.eff (e : Entry U W) : Eff W := (e.plan P E).run.eff
def Entry.change (e : Entry U W) (fee : Nat) : Note W :=
  ⟨e.q.pks, e.q.w - fee, (e.eff P E).a (e.q.c (P.of e.q.ext) - 1), e.co E 7 2⟩
def Entry.out (e : Entry U W) (i : Nat) : Option (Note W) := e.q.outs[i]?.map fun x =>
  ⟨x.1, x.2, E.H .pad [rho E.H (E.K e.a) e.q e.z e.dec, e.co E 2 (e.q.ins.length + i)], e.co E 3 (e.q.ins.length + i)⟩
def Entry.pairs (e : Entry U W) (ep : Nat) : List (W × W) :=
  (e.plan P E).cells.flatMap fun c => c.acts.map (·.pair E.H c.ρ ep)
def Note.zero : Note W := ⟨♯0, 0, ♯0, ♯0⟩
/-- a name without a plan or output stands for the written note of zeros -/
def NoteName.get : NoteName → Note W
  | .out p i => (h.plans[p]?.bind (·.out E i)).getD .zero
  | .change p fee => (h.plans[p]?.map (·.change P E fee)).getD .zero
  | .plain N => ⟨N.pk, N.v, N.ψ, N.rcm⟩
def Payee.get : Payee U → W
  | .addr a k => ((E.K a).full E.H k .zero).pk E.H | .word pk => pk
def Ask.get (q : Ask U) : Req W :=
  ⟨q.ins.map fun x => (x.1, x.2.get P E h), q.outs.map fun x => (x.1.get E, x.2), q.pks.get E,
    q.w, q.cap, q.vb, q.id, q.ext, q.eb, q.text⟩
def ZName.get : ZName → W | .fresh i => E.z i | .chosen z => z
def Hon.add (a : Fin U) (q : Req W) (z : ZName) (dec : W → Nat) : Hon U W :=
  { h with plans := h.plans ++ [⟨a, q, z.get E, dec⟩]
           chosen := match z with | .chosen _ => a :: h.chosen | _ => h.chosen }
def Opening.ser (x : Opening W) : List W := [x.rk, x.B, x.ρ, x.σ, x.o, x.eb]
def Act.ser : Act W → List W
  | .spend N θ => [♯1, N.v, θ, N.ak, N.nk, N.ψ, N.rcm] | .out ak v θ κ s => [♯0, v, θ, ak, κ, s]
def Cell.ser (c : Cell W) : List W :=
  [♯c.acts.length, c.eb, ♯c.new.toNat, ♯c.clear.toNat, c.w, c.cap] ++ c.prev.ser ++ c.acts.flatMap Act.ser ++
    c.vacant ++ [c.γ, c.ρ, c.τ, c.g, c.κs]
def DCell.ser (c : DCell W) : List W :=
  c.acts.flatMap (fun a => [a.N.pk, a.N.rcm]) ++ c.β ++ [c.ζ] ++ (c.fee.map fun f => [f.pk, f.rcm]).getD []
/-- Job: witness and instance of V_j, less anchor, epoch, nullifiers, fee, cm*, paths and reads -/
def Entry.job (e : Entry U W) (j : Nat) : List W :=
  let c := e.q.c (P.of e.q.ext); let vb := if j = 0 then e.q.vb else 0
  [♯e.q.id, ♯(decide (j + 1 = c)).toNat, ♯vb.toNat, ♯(-vb).toNat] ++ (e.cell P E j).ser ++
    [(e.eff P E).a ((j + c - 1) % c), (e.eff P E).a j] ++
    ((e.cell P E j).outs E.H).flatMap fun t => [t.ψ, t.cm E.H]
/-- JobS: the roster with its r, witness and instance of S_j or the link; a signature follows unless Eo -/
def Entry.jobS (e : Entry U W) (j : Nat) : List W :=
  let i := (j + e.q.c (P.of e.q.ext) - 1) % e.q.c (P.of e.q.ext)
  E.ros e.a ++ [(E.K e.a).avk, ♯j, ♯0, ♯(e.q.c (P.of e.q.ext)), (e.cell P E j).γ,
    (popen (P.of e.q.ext) E.H (E.K e.a) e.q e.z e.dec j).rest E.H] ++ (dcell (P.of e.q.ext) E.H (E.K e.a) e.q e.z e.dec j).β ++
    [(e.eff P E).a j] ++ (if E.eo e.q.ext then (e.eff P E).tx E.H :: e.co E 6 j :: (List.range 16).flatMap (e.slot P E) else [(e.eff P E).tx E.H]) ++
    if ((E.K e.a).bd (e.q.text.getD 0 0 :: e.q.ext)).isSome then [e.co E 6 j, e.co E 6 i, (popen (P.of e.q.ext) E.H (E.K e.a) e.q e.z e.dec i).rest E.H] ++
      (dcell (P.of e.q.ext) E.H (E.K e.a) e.q e.z e.dec i).β else []
def Entry.steal (e : Entry U W) : List W :=
  nats (e.q.ins.map (·.1)) ++ (e.plan P E).run.cells.flatMap DCell.ser ++ (e.plan P E).cells.flatMap Cell.ser ++
    (e.eff P E).args ++ (List.range (e.q.c (P.of e.q.ext))).flatMap fun j => e.co E 6 j :: (List.range 16).map fun i => e.co E 7 (3 + 2 * i)
/-- What a move without a verdict shows, and the plan whose signature it also shows; none refuses. -/
def Move.shows : Move U → Option (List W × Option (Entry U W))
  | .address a k => some ([(Payee.addr a k).get E], none)
  | .opn N => let N := N.get P E h; some ([N.pk, N.v, N.ψ, N.rcm], none)
  | .list a k N f => some ([♯f, ((E.K a).full E.H k (N.get P E h)).nf E.H f], none)
  | .job p j => h.plans[p]?.bind fun e => if j < e.q.c (P.of e.q.ext) then some (e.job P E j, none) else none
  | .jobS p j => h.plans[p]?.bind fun e => if j < e.q.c (P.of e.q.ext) then some (e.jobS P E j, if E.eo e.q.ext then none else some e) else none
  | .corrupt a => if a ∈ h.chosen then none else some (E.ros a ++ E.seeds a, none)
  | .steal p => h.plans[p]?.bind fun e => if e.a ∈ h.corrupt then some (e.steal P E, if E.eo e.q.ext then none else some e) else none
  | .press p => h.plans[p]?.map fun e => (E.ros e.a ++ E.vr e.a :: e.steal P E, none)
  | .cache a k N => some ([((E.K a).full E.H k (N.get P E h)).mk' E.H], none)
  | .view a => some (E.ros a ++ [(E.K a).avk, E.vr a], none)
  | _ => none
def Move.after : Move U → Hon U W
  | .corrupt a => { h with corrupt := a :: h.corrupt } | _ => h
def ZName.Allowed (a : Fin U) : ZName → Prop | .chosen _ => a ∉ h.corrupt | _ => True
instance (a : Fin U) (z : ZName) : Decidable (z.Allowed h a) := by cases z <;> unfold ZName.Allowed <;> infer_instance
end

/-! ## The real game on ω: seeds, z and H -/
def envR (ω : K Tag Nat → Nat) : Env U Nat :=
  let H : Hash Nat := fun t a => ω (.call t a)
  S.env H (fun i => ω (.atom i)) (fun i => S.pub (sigKey H (S.sk H (fun i => ω (.atom i)) i))) (tree (H .mem) 4)
def ccCalls : List Nat → List Call | a :: b :: l => (.cc, [a, b]) :: ccCalls l | _ => []
def Entry.sig (E : Env U Nat) (e : Entry U Nat) : Nat := S.sign (sigKey E.H (E.sk e.a)) ((e.plan P E).run.msg E.H)
def tab (P : Params) : M.Table := ⟨P, P.E.log2, []⟩
/-- all that Release asks of a chain: the bounds on blocks -/
abbrev Room (P : Params) (ch : Chain) : Prop := ch.length < 2 ^ P.d' ∧ ∀ b ∈ ch, (leaves b).length ≤ P.ν
/-- the checks on a chain at the four-word anchor -/
abbrev V8' (P : Params) (H : Hash Nat) (ch : Chain) (ℓ : Nat) (Y : WForm) (j : Nat) : Prop :=
  M.VRest H P (Y.inst P (M.an (tab P) H ch ℓ) j) (Y.v j) (M.span (tab P) H (M.ancs (tab P) H ch ℓ)) ∧
    V8 P H (Y.inst P (M.an (tab P) H ch ℓ) j) (Y.v j)
set_option synthInstance.maxSize 4000 in
instance (P : Params) (H ch ℓ Y j) : Decidable (V8' P H ch ℓ Y j) := inferInstance
def proveForm (P : Params) (H : Hash Nat) (K : Keys Nat) (p : Plan Nat) (sig : Nat) (ch : Chain) (ℓ fee : Nat) : Option WForm :=
  let Y := build P H p sig (ch.take ℓ) fee
  if ℓ ≤ ch.length ∧ (∀ x ∈ p.ins, Accept P H K ch x.1 x.2) ∧ ∀ j < Y.eff.c, V8' P H ch ℓ Y j then some Y else none
def moveR (E : Env U Nat) (h : Hon U Nat) (B : Box) : Move U → Reply × Hon U Nat × Box
  | .credit a k N ch => (.words [(decide (Accept P E.H (E.K a) ch k (N.get P E h))).toNat], h, B)
  | .plan a q z => if z.Allowed h a ∧ (q.get P E h).Ok (P.of q.ext) E.H (E.K a) then
      let os := Entry.ots P E ⟨a, q.get P E h, z.get E, id⟩   -- under Eo shown at once, earlier than needed
      (.words os, h.add E a (q.get P E h) z id, { B with m := B.m ++ [(ccCalls os).map (·.val E.H)] }) else (.refuse, h, B)
  | .release p ch ℓ fee =>
    match h.plans[p]?.bind fun e =>
        if Room P ch then proveForm (P.of e.q.ext) E.H (E.K e.a) (e.plan P E) (e.sig P S E) ch ℓ fee else none with
    | none => (.refuse, h, B)
    | some Y => let an := M.an (tab P) E.H ch ℓ; let js := List.range Y.eff.c; let X : Form := { Y.toForm with eff.memo := Y.eff.memo ++ B.m.getD p [] }
      (.form X an, h,   -- V is recorded if its witness passes, authority unchecked
        ⟨(js.filter fun j => V8' (P.of Y.eff.ext) E.H ch ℓ Y j).map (Y.inst (P.of Y.eff.ext) an) ++ B.v,
         js.map (fun j => (Y.eff.a j, j, X.eff.tx E.H)) ++ B.s, B.m⟩)
  | m => match m.shows P E h with
    | none => (.refuse, h, B)
    | some (l, e) => (.words (l ++ (e.map (·.sig P S E)).toList), m.after h, B)
def gameR (E : Env U Nat) : Adv U → Hon U Nat → Box → Bool
  | .out b, _, _ => b
  | .ask c k, h, B => gameR E (k (c.val E.H)) h B
  | .boxV x w D k, h, B => gameR E k h (B.addV P E.H x w D)
  | .boxS x s D k, h, B => gameR E k h (B.addS P S E.H x s D)
  | .look k, h, B => gameR E (k B) h B
  | .move m k, h, B => let r := moveR P S E h B m; gameR E (k r.1) r.2.1 r.2.2

/-! ## The same moves on terms -/
abbrev T := Tm Tag
def M (α : Type) := (α → Play Tag) → Play Tag
instance : Monad M where
  pure a k := k a
  bind m f k := m fun a => f a k
def each {α β} (f : α → M β) : List α → M (List β)
  | [] => pure [] | a :: l => do let b ← f a; let bs ← each f l; pure (b :: bs)
def shw (x : T) : M Nat := Play.shw x
def dec (x : T) : M Nat := Play.dec x
def eqT (x y : T) : M Bool := Play.test x y
def memT (x : T) (l : List T) : M Bool := do return (← each (eqT x) l).any id
def askAll (D : List Call) : M (Hash Nat) := do
  let vs ← each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D
  return fun t a => ((D.zip vs).lookup (t, a)).getD 0
def treeT (t : Tag) : Nat → List T → T
  | _, [] => .w 0
  | 0, x :: _ => x
  | d + 1, x :: l => .h t [treeT t d ((x :: l).take (2 ^ d)), treeT t d ((x :: l).drop (2 ^ d))]
/-- rs are the decoded r; vk enters terms as the word S.pub r -/
def envT (rs : List Nat) : Env U T := S.env .h .atom (fun i => .w (S.pub (rs.getD i 0))) (treeT .mem 4)
def forestT (t : Tag) (ls : List (List T)) : T := treeT t P.d' (ls.map (treeT t P.d))
def an4 (ℓ : Nat) (ch : Chain) (as : List T) : T :=
  let half := fun e => treeT .spn (P.E.log2 + 1) ((as.zipIdx.filter fun a => ep P a.2 = e).map (·.1))
  let e := ep P as.length
  .h .an [.w (ep P ℓ), forestT P .nd (ch.map fun b => (leaves b).map .w), forestT P .hn
    ((List.range (ep P ch.length)).map fun f => (gaps (F P ch f)).map fun g => .h .gap [.w g.1, .w g.2]),
    if as.length = 0 then .w 0 else .h .spn [if e = 0 then .w 0 else half (e - 1), half e]]
def ancsT (ch : Chain) : Nat → List T | 0 => [] | ℓ + 1 => ancsT ch ℓ ++ [an4 P ℓ (ch.take ℓ) (ancsT ch ℓ)]
def anchorT (ch : Chain) (ℓ : Nat) : T := an4 P ℓ (ch.take ℓ) (ancsT P ch ℓ)
def nodupT : List T → M Bool
  | [] => pure true | x :: l => do let a ← memT x l; let b ← nodupT l; pure (!a && b)
def okT (K : Keys T) (q : Req T) : M Bool := do
  let a ← nodupT (q.ins.map fun x => (x.2.tri .h).cm .h)
  let b ← each (fun x : Nat × Note T => eqT x.2.pk ((K.full .h x.1 x.2).pk .h)) q.ins
  return 1 ≤ q.n ∧ q.n ≤ (P.of q.ext).nmax ∧ q.vb.natAbs ≤ P.M ∧ (∀ x ∈ q.ins, x.2.v ≤ P.M) ∧
    (∀ x ∈ q.outs, x.2 ≤ P.M) ∧ q.cap ≤ q.w ∧ q.w ≤ P.M ∧ a ∧ b.all id ∧
    ((q.ins.map (·.2.v)).sum : Int) - (q.outs.map (·.2)).sum - q.w = q.vb ∧ (q.ins ≠ [] ∨ q.id ≠ 0)
def acceptT (K : Keys T) (ch : Chain) (k : Nat) (N : Note T) : M Bool := do
  let a ← eqT N.pk ((K.full .h k N).pk .h)
  let b ← memT ((K.full .h k N).cm .h) ((ch.flatMap leaves).map .w)
  let c ← each (fun s : Shown => eqT (.w s.tg.1) ((K.full .h k N).nf .h s.e)) (shown P ch)
  return a && b && !c.any id
/-- whether a path and all reads exist, and the number of reads -/
def evidT (ch : Chain) (N : Full T) : M (Bool × Nat) := do
  let i := (← each (fun b => memT (N.cm .h) ((leaves b).map .w)) ch).findIdx id
  let n := ep P ch.length - i / P.E
  let c ← each (fun f => memT (N.nf .h f) ((0 :: F P ch f).map .w)) (List.range' (i / P.E) n)
  return (i < ch.length && !c.any id, n)
def proveT (E : Env U T) (e : Entry U T) (ch : Chain) (ℓ fee : Nat) : M Bool := do
  let a ← each (fun x : Nat × Note T => acceptT P (E.K e.a) ch x.1 x.2) e.q.ins
  let b ← each (fun c : Cell T => each (evidT P (ch.take ℓ)) c.ins) (e.plan P E).cells
  return ℓ ≤ ch.length ∧ a.all id ∧ ep P ℓ ≤ e.q.eb ∧ fee ≤ e.q.cap ∧
    ∀ l ∈ b, l.all (·.1) ∧ (l.map (·.2)).sum ≤ (P.of e.q.ext).K
/-- reads a decoded coin by its last argument: mask 7, order coin 8 i -/
def decT (mask : Nat) (ord : List Nat) : T → Nat
  | .h _ a => match a.getLast? with | some (.w n) => if n = 7 then mask else ord.getD (n / 8) 0 | _ => 0
  | _ => 0
def moveT (rs : List Nat) (h : Hon U T) (B : Box) (m : Move U) : M (Reply × Hon U T × Box) :=
  let E := envT S rs
  match m with
  | .credit a k N ch => do return (.words [(← acceptT P (E.K a) ch k (N.get P E h)).toNat], h, B)
  | .plan a q z => do
    let q := q.get P E h
    if z.Allowed h a ∧ (← okT P (E.K a) q) then
      let mask ← dec (coin .h (E.K a) q (z.get E) 7 0)
      let ord ← each (fun i => dec (coin .h (E.K a) q (z.get E) 0 i)) (List.range q.n)
      let os ← each shw (Entry.ots P E ⟨a, q, z.get E, decT mask ord⟩)
      let cs ← each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) (ccCalls os)
      return (.words os, h.add E a q z (decT mask ord), { B with m := B.m ++ [cs] })
    else return (.refuse, h, B)
  | .release p ch ℓ fee => match h.plans[p]? with
    | none => pure (.refuse, h, B)
    | some e => do
      if Room P ch ∧ (← proveT P E e ch ℓ fee) then
        let x := { e.eff P E with memo := e.q.text.tail ++ B.m.getD p [] }
        let A ← each shw x.A
        let ps ← each (fun p : T × T => do return (← shw p.1, ← shw p.2)) (e.pairs P E (ep P ℓ))
        let cms ← shw (((e.change P E fee).tri .h).cm .h)
        let an ← shw (anchorT P ch ℓ)
        let tx ← shw (x.tx .h)
        let Y : Form := ⟨⟨x.n, x.vb, x.id, x.ext, x.memo, A⟩, ℓ, ep P ℓ, ps, fee, cms⟩
        let js := List.range Y.eff.c   -- recorded without a check
        return (.form Y an, h, ⟨js.map (Y.inst (P.of Y.eff.ext) an) ++ B.v, js.map (fun j => (Y.eff.a j, j, tx)) ++ B.s, B.m⟩)
      else return (.refuse, h, B)
  | m => match m.shows P E h with
    | none => pure (.refuse, h, B)
    | some (l, e) => do
      let l ← each shw l
      let sg ← each (fun e : Entry U T => do return S.sign (rs.getD ((S.acct e.a).mem.headD 0) 0) (← shw ((e.plan P E).run.msg .h))) e.toList
      return (.words (l ++ sg), m.after h, B)
def gameT (rs : List Nat) : Adv U → Hon U T → Box → Play Tag
  | .out b, _, _ => .ret b
  | .ask c k, h, B => .ask c.1 c.2 fun v => gameT rs (k v) h B
  | .boxV x w D k, h, B => askAll D fun H => gameT rs k h (B.addV P H x w D)
  | .boxS x s D k, h, B => askAll D fun H => gameT rs k h (B.addS P S H x s D)
  | .look k, h, B => gameT rs (k B) h B
  | .move m k, h, B => moveT P S rs h B m fun r => gameT rs (k r.1) r.2.1 r.2.2
/-- Leak first decodes each r. -/
def play (A : Adv U) : Play Tag :=
  each (fun i => dec (sigKey .h (S.sk .h .atom i))) (List.range S.nk) fun rs => gameT P S rs A ⟨[], [], []⟩ ⟨[], [], []⟩
end PrunedLedger
