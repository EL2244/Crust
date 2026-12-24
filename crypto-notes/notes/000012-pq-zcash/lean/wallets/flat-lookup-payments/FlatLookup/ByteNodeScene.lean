import FlatLookup.ScanClosureSync
import LedgerRules.QuorumAccountExample
/-! A scene on the node that reads bytes, with BLAKE3, q = 4,096 and true memo sizes, and a toy KEM, cipher and signatures. A 2-of-3 account of kind 0 deposits and pays
    an address of kind 1, on key 0. okN gives the hypotheses of final, and those of bytes_sync for a reader cut to that key, and rules out their failure events. -/
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam LookupSessions
set_option maxRecDepth 100000
def vF (_ : Nat) : Dial := { p := { P0 with own := false, win := 1 }, d := 1, m := 2, R := 4, r := 2 }
theorem okF : DialOk P0 vF := ⟨⟨P0_ok, by decide⟩, fun _ => ⟨{ P0_ok with }, by show 2 < _; decide⟩⟩
abbrev FF := famQ 1 .z .z QuadByteHash.p12 2 okF
abbrev H0 := (vF 0).h P0
variable (o : Ops W4) (F : Fam o P0 H0)
def ekB (s : W4 × W4) : List W4 := .replicate 49 (o.H 200 [s.1])
def kem : PS W4 := ⟨0, 0, 0, 0, ekB o, (·.length == 49), fun ek m => (W4.xr m (o.H 201 (ek.take 1)) :: .replicate 48 (o.H 203 [m]), o.H 202 (m :: ek.take 1)),
  fun s c => o.H 202 (W4.xr (c.headD .z) (o.H 201 ((ekB o s).take 1)) :: (ekB o s).take 1), W4.xr, W4.toNat, fun _ c => c.length == 49⟩
def X : FL W4 := flBytes o (kem o) fun k n => (o.H 255 [k, o.num n]).toNat
/-- the reader cut to key 0, for bytes_sync's list of calls -/
def X1 : FL W4 := { X o with q := fun _ => 1 }
abbrev pol := (RQ o).quo o
abbrev au := (pol o).au o 2
abbrev vr := (RQ o).vr o
def mB : Mean W4 := ⟨1, o.H 204 [], o.H 205 [], (X o).issue o 1 ((X o).ik o (o.H 205 [])) (o.num 7360), 30⟩
structure Sc where
  cl : List (Bytes × Blk W4 × List (Mt W4)) := []
  ws : List (Nat × ChainCircuits.Fact W4 × Wit W4) := []
  lg : List (Pr W4 × List (ChainCircuits.Payee W4) × List (W4 × W4)) := []
  tk : W4 := .z
def Sc.acc (s : Sc) : Acc := let y := (⟨⟨0, [], 0, 0, 0, 0, .z, []⟩, 0, [], 0, .z⟩, 0, .z); ⟨s.cl, s.ws, s.lg.map fun l => (l.1, l.2.2), s.tk, y, y, ⟨.z, .z, .z, 0⟩, [], []⟩
abbrev Sc.ch (s : Sc) := s.acc.ch
abbrev Sc.bl (s : Sc) := s.ch.map (·.1)
abbrev Sc.ar (s : Sc) := archS o P0 H0 F.sch (s.ch.map (mb o))
def sec (q : SReq W4) : Option (readsGap o).Sec := if q.hd.coin = 0 then none else some (100, [2], [], [])
def pr (x : Pr W4) (ys : List (ChainCircuits.Payee W4)) := FL.press o (F.at' x.t) ⟨[], kem o, 8⟩ ((X o).chk o (F.at' x.t) 0 ys) 2 x.sd (readsGap o) ys x.c x.en none false x.q (sec o x.q)
def Sc.send (s : Sc) (r : PS.Ask W4) (fee : Nat) : Option Sc := do
  let t := s.cl.length; let (p, ys) ← (X o).build o (F.at' t) (F.Au t) 0 low (fun _ => true) (au o) (vr o) (P0.x t) r
  let lg ← [0, 2].mapM fun i => do
    let sd ← (sds o)[i]?; let c ← enrol o P0 (KL o) 2 2 sd (RQ o); let x : Pr W4 := ⟨t, sd, c.1, c.2, p.q⟩
    pure (x, ys, (← pr o F x ys).1.1.1.2.2)
  let u ← ChainCircuits.prove o (F.at' t) (upH H0 (F.h t)) (s.ar o F) (fun j => (pakV o (au o) (vr o) j).nk) p (if t = 0 then (F.Au t).sign o p.tmp p.tmp else (pol o).rows o 2 2 [0, 2]) fee t
  pure ⟨(lbC.enc ([sec o p.q], []), [u.1], []) :: s.cl, u.2.filterMap (fun | .own f w => some (t, f, w) | _ => none) ++ s.ws, lg ++ s.lg, if t = 0 then o.H DomainTagNumber.key [p.tmp] else s.tk⟩
def tale : Option Sc := do
  let s ← Sc.send o F {} ⟨[], [], -100, 10, 90, { coin := 2 }, (readsGap o).dig (100, [2], [], []), o.num (77 : Nat)⟩ 3
  s.send o F ⟨(((X o).found o P0 0 (au o) (vr o) (kem o) (rows s.bl) []).filter (·.nt.v > 15)).map fun g => ((0, g.j), g.nt),
    [((X o).adr o P0 1 (mB o).au (mB o).vr (mB o).j, 30, [o.num 42, .z])], 0, 5, 55, {}, .z, o.num (78 : Nat)⟩ 2
variable (s : Sc)
def more := s.lg.flatMap (fun l => devC (F.N l.1.t).sc.core (l.1.c.avk o 2 l.1.sd) l.1.q ++ FL.calls o P0 (X o) l.2.1 [mB o]) ++
  readC o P0 (X1 o) 1 (mB o).au (mB o).vr (kem o) [] (F.N 0).nfC s.bl
def D1 := clear1 F s.ch ++ (stmtC (o := o) F.at' LQ s.ch ++ more o F s) ++ (UQ s.acc).flatMap (cl1 2 F)
def wsOk : Bool := s.ws.all fun x => (R o (F.at' x.1) (upH H0 (F.h x.1)) (F.Au x.1) x.2.1 x.2.2).any (·.all (Ver s.acc ·)) && match x.2.1 with | .d .. => false | _ => true
def pressOk : Bool := s.lg.any fun l => (pr o F l.1 l.2.1).any fun r => DefaultFormat.approves ([mB o].map (·.pg o P0 (X o))) none r.2 && (rows s.bl).any fun b =>
  r.1.1.1.1.txid == b.2.m o P0 && b.1 == 1 && b.2.memo.length == 117
def scanOk : Bool := (rows s.bl).any fun b => ((X1 o).scan o P0 1 (mB o).au (mB o).vr b.2).any fun g => g.nt.v == 30 &&
  (rows s.bl).all (files o P0 H0 (nk o P0 (mB o).au (mB o).vr g) · == false)
def okN (t : List (Safe.Call W4) → BT W4) : Bool := (runQ o F s.acc (LbQ o) s.cl).isSome && clean o o.H (t (D1 o F s)) (D1 o F s) && clean o o.H (t (EQ o F s.acc)) (EQ o F s.acc) &&
  wsOk o F s && pressOk o F s && scanOk o s
theorem brk {U β G enc B us f Q D} (h : OrBreak (W := W4) (U := U) (β := β) G enc oQ.H (zero oQ) B us f Q) (nc : NC oQ.H (zero oQ) D) (k : B ++ us.flatMap f ⊆ D) : Q :=
  h.resolve_right fun ⟨_, a, _, _, e, _⟩ => by
    rw [find_none.2 (nc.mono fun _ m => k (mem_append.2 ((mem_append.1 m).imp_right fun m => let ⟨x, a', b⟩ := mem_flatMap.1 m; mem_flatMap.2 ⟨x, a a', b⟩)))] at e; cases e
abbrev Y := (X oQ).sy oQ P0 H0 16 8 1 (mB oQ).au (mB oQ).vr
def unit (pre : LookupSessions.Tab → Bool × Nat → Nat → Nat) : Job.Unit ((Bool × Nat) × W4) := ⟨2, 2, fun _ => false, [(0, 2)],
  fun T => (X oQ).names oQ 1 (mB oQ).vr pre T (((X oQ).occ oQ P0 pre (rows s.bl) T).filter fun _ => true)⟩
theorem kem_ok (a m) : ¬ (X oQ).X.Fails a m := fun b => b (by simp [X, flBytes, ps1, psB, kem, W4.xr, UInt64.xor_assoc])
variable {s}
/-- B's Restore under any salt ends and holds the 30; it is live -/
theorem node_gives {t} (h : okN oQ FF s t = true) (pre) : (∃ w g, (Y).StepN ((Y).ideal (rows s.bl) []) {} (unit s pre) 0 ((X oQ).part oQ (fun _ => true) true) w ∧ g.nt.v = 30 ∧
      .hld 1 g ∈ (Y).close ((Y).stepG ((Y).ideal (rows s.bl) []) w (w.debts.map (·.2))).met 2) ∧
    ∃ g, g.nt.v = 30 ∧ (s.ar oQ FF).live oQ P0 H0 (nk oQ P0 (mB oQ).au (mB oQ).vr g) = true := by
  simp only [okN, wsOk, pressOk, scanOk, Bool.and_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨r, n1⟩, n2⟩, tr⟩, l, m, r', e, ap, b, mb, ⟨t, b1⟩, _⟩, c, mc, g, mg, gv, fd⟩ := h
  have n1 := clean_nc n1; have n2 := clean_nc n2
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have an : AcceptedN _ _ _ _ _ _ _ _ s.ch _ := runQ_ok r
  have al : AllTrue FF (Ver s.acc) (UQ s.acc) := fun i e m y q => by
    obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 q
    exact (tr x mx).1.imp fun _ v => ⟨v.1, fun y m => of_decide_eq_true (v.2 y m)⟩
  have kn : Knows oQ (FF).at' LQ (chkQ oQ s.acc) (prtQ oQ FF s.acc) s.ch (Ans oQ (UQ s.acc) LQ) := fun ⟨i, _, _⟩ _ k y m => by
    obtain ⟨x, mx, q⟩ := any_eq_true.1 (all_eq_true.1 k y m)
    simp only [Bool.and_eq_true, beq_iff_eq] at q; obtain ⟨rfl, q⟩ := q
    exact ⟨.inr x.2, mem_map_of_mem mx, rfl, q, fun _ _ e => by simpa [e] using (tr x mx).2⟩
  have fr : Fresh s.ch := (lane1_fresh P0_ok.on an.split.2).2.1
  have sub {B} (k : B ⊆ more oQ FF s) : clear1 FF s.ch ++ (stmtC (o := oQ) (FF).at' LQ s.ch ++ ([] ++ B)) ++ (UQ s.acc).flatMap (cl1 2 FF) ⊆ D1 oQ FF s :=
    fun _ m => mem_append.2 ((mem_append.1 m).imp_left fun m => mem_append.2 ((mem_append.1 m).imp_right fun m => mem_append.2 ((mem_append.1 m).imp_right (k ·))))
  have lt := brk (brk (bytes_sync okF al (B := []) nofun an (X1 oQ) 1 1 Nat.one_ne_zero (mB oQ).au (mB oQ).vr (kem oQ) (ms := []) nofun (fun _ _ => fr) fun _ => kn) n2 (Subset.refl _)) n1
    (sub (subset_append_right ..))
  have f := brk (brk (FL.final okF al (B := []) nofun an (F := X oQ) (kem oQ) [] (lawBytes _ _) (fun _ _ _ => id) e ap (forall_mem_singleton.2 ⟨(issue_ok (kd := 1) (by decide)).1,
    (issue_ok (kd := 1) (by decide)).2, show 0 < 4096 by decide⟩) (rows_snd s.bl ▸ mem_map_of_mem mb) t (fun _ _ => fr) fun _ => kn) n2 (Subset.refl _)) n1
    (sub fun _ v => mem_append_left _ (mem_flatMap.2 ⟨l, m, v⟩))
  obtain ⟨⟨w, ew⟩, E⟩ := restore (bd := 0) (m := kem oQ) (ms := []) (s := (Y).ideal (rows s.bl) []) (u := unit s pre) P0_ok.on Nat.one_ne_zero (by decide) ⟨fun _ _ => nofun, nofun⟩
    ⟨Sy.ideal_exact, forall_mem_singleton.2 (Nat.le_refl _), fun _ v => ⟨_, .head _, v⟩, nofun, fun _ _ => named (pi := fun _ => true) P0_ok.on Nat.one_ne_zero, fun _ _ _ => nofun⟩
    Sy.ideal_live (fun | none | some _ => rfl) (Nat.le_refl _)
  obtain ⟨_, _, _, _, _, _, p, q⟩ := join P0_ok.on Nat.one_ne_zero (by decide) (E w ew) mb (Nat.lt_succ_of_le (Nat.le_of_eq b1)) f
  obtain ⟨x, v, ex⟩ := mem_map.1 (p.symm.subset (.head _))
  obtain ⟨y, ey, z⟩ := (q x v _ (.head _) (congrArg Prod.fst ex).symm).2.resolve_right (fun ⟨_, _, bad⟩ => kem_ok _ _ bad) rfl
  exact ⟨⟨w, y, ew, ey ▸ congrArg Prod.snd ex, b1 ▸ z⟩, g, gv, Bool.of_not_eq_false fun u =>
    let ⟨d, v, y⟩ := (lt.live P0_ok.on Nat.one_ne_zero mc mg).1 u; Bool.false_ne_true ((fd d v).symm.trans y)⟩
#guard (tale oQ FF).any fun s => okN oQ FF s (tabOf oQ.H) && (rows s.bl).map (32 * ·.2.memo.length) == [1920, 3744]
end LedgerRules.Safe.NodeL
#print axioms LedgerRules.Safe.NodeL.node_gives
