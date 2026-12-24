import FeeChannel.ViewerBytes
import FeeChannel.SharedKeys
import FeeChannel.DeviceDuties
import FeeChannel.ParserInverse
import LedgerRules.QuorumAccountExample
/-! The tale on THE byte node (headers, lane bytes, pool bytes; tagged BLAKE3), payer a 2-of-3 account, true memo sizes, Check. okN gives ALL premises of finalS, bytes_light, whole_owned, bytes_view and refutes every event (theorem); okN is run here by the interpreter (#guard) and checked by the kernel separately. -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
def vF (_ : Nat) : Dial := { p := { P0 with own := false, win := 1 }, d := 1, m := 2, R := 4, r := 2 }
theorem okF : DialOk P0 vF := ⟨⟨P0_ok, by decide⟩, fun _ => ⟨{ P0_ok with }, by show 2 < _; decide⟩⟩
abbrev FF := famQ 1 .z .z QuadByteHash.p12 2 okF
abbrev H0 := (vF 0).h P0
variable (o : Ops W4) (F : Fam o P0 H0)
def ekB (s : W4 × W4) : List W4 := .replicate 49 (o.H 200 [s.1])
def kem : PS W4 := ⟨0, 0, 0, 0, (ekB o), (·.length == 49), fun ek m => (W4.xr m (o.H 201 (ek.take 1)) :: .replicate 48 (o.H 203 [m]), o.H 202 (m :: ek.take 1)),
  fun s c => o.H 202 (W4.xr (c.headD .z) (o.H 201 (((ekB o) s).take 1)) :: ((ekB o) s).take 1), W4.xr, W4.toNat, fun _ _ => true⟩
/-- two toy memo versions -/
def ver (n : Bool) : FeePay W4 := PS.pf o { psB 1 0 (kem o) with ver := if n then 3 else 2 } fun _ => 4
abbrev X := ver o false
abbrev pol := (RQ o).quo o
abbrev au := (pol o).au o 2
abbrev vr := (RQ o).vr o
def aB : W4 × W4 × Nat := (o.H 204 [], o.H 205 [], 2 ^ 127 + 77)
structure Sc where
  cl : List (Bytes × Blk W4 × List (Mt W4)) := []
  ws : List (Nat × ChainCircuits.Fact W4 × Wit W4) := []
  lg : List (Bool × Pr W4 × List (PyF W4) × List (W4 × W4)) := []
  tk : W4 := .z
def Sc.acc (s : Sc) : Acc := let y := (⟨⟨0, [], 0, 0, 0, 0, .z, []⟩, 0, [], 0, .z⟩, 0, .z); ⟨s.cl, s.ws, s.lg.map fun l => (l.2.1, l.2.2.2), s.tk, y, y, ⟨.z, .z, .z, 0⟩, [], []⟩
abbrev Sc.ch (s : Sc) := s.acc.ch
abbrev Sc.bl (s : Sc) := s.ch.map (·.1)
abbrev Sc.ar (s : Sc) := archS o P0 H0 F.sch (s.ch.map (mb o))
def sec (q : SReq W4) : Option (readsGap o).Sec := if q.hd.coin = 0 then none else some (100, [2], [], [])
def pr (n : Bool) (x : Pr W4) (ys : List (PyF W4)) := pressL o (F.at' x.t) 2 x.sd (readsGap o) ((ver o n).chkS o (F.at' x.t) ys) x.c x.en none false x.q (sec o x.q)
/-- Build, two members press, Prove, mine -/
def Sc.send (s : Sc) (n : Bool) (r : FeePay.Ask W4) (fee : Nat) : Option Sc := do
  let t := s.cl.length; let p ← (ver o n).build o (F.at' t) (F.Au t) low (fun _ => true) (au o) (vr o) (P0.x t) r
  let lg ← [0, 2].mapM fun i => do
    let sd ← (sds o)[i]?; let c ← enrol o P0 (KL o) 2 2 sd (RQ o); let x : Pr W4 := ⟨t, sd, c.1, c.2, p.q⟩
    pure (n, x, r.to, (← pr o F n x r.to).1.1.2.2)
  let u ← ChainCircuits.prove o (F.at' t) (upH H0 (F.h t)) (s.ar o F) (fun i => (r.ks o (au o) (vr o) i).nk) p (if t = 0 then (F.Au t).sign o p.tmp p.tmp else (pol o).rows o 2 2 [0, 2]) fee t
  pure ⟨(lbC.enc ([sec o p.q], []), [u.1], []) :: s.cl, u.2.filterMap (fun | .own f w => some (t, f, w) | _ => none) ++ s.ws, lg ++ s.lg, if t = 0 then o.H DomainTagNumber.key [p.tmp] else s.tk⟩
/-- a restore under both versions, then Send -/
def Sc.pay (s : Sc) (n : Bool) (v cap z fee : Nat) : Option Sc := let live (y : PK W4 × Note W4) := accept o P0 H0 (s.ar o F) y.1 y.2
  let y := (ver o n).lead o (F.at' 0) H0 (au o) (vr o) (rows s.bl) [] live (P0.x s.cl.length + 1) (full o P0 (ver o n) (aB o)) (v + 2 ^ 56 * (2 ^ 24 - 1), [])
  let ins := y.2 ++ ([false, true].flatMap fun m => (ver o m).found o P0 H0 (au o) (vr o) (rows s.bl) []).filter fun n => live n && n.2.v > 15
  s.send o F n ⟨ins, [y.1], 0, .ofNat cap, .ofNat ((ins.map (·.2.v.toNat)).sum - v - cap), {}, .z, o.num z⟩ fee
def tale : Option Sc := do
  let s ← Sc.send o F {} false ⟨[], [], -100, 10, 90, { coin := 2 }, (readsGap o).dig (100, [2], [], []), o.num (77 : Nat)⟩ 3
  (← (← (← s.pay o F false 30 5 78 2).pay o F false 20 4 79 1).pay o F true 9 3 80 1).pay o F false 10 3 81 1
variable (s : Sc)
def Lg : List (FeePay W4 × Pf W4) := s.lg.map fun l => (ver o l.1, l.2.1, .inl l.2.2.1, l.2.2.2)
def hon : Safe.Hon W4 := ⟨((X o).found o P0 H0 (au o) (vr o) (rows s.bl) []).map (·, (pol o)), s.lg.map fun l => ((l.2.1.t, l.2.1.c.key), (au o), l.2.1.q)⟩
abbrev ikB := (X o).ik o (aB o).2.1
abbrev pkB := pkI o (X o) (aB o).1 (o.H DomainTagNumber.nk [(X o).nk o (aB o).2.1]) (ikB o)
/-- all calls of the four theorems -/
def more := (Lg o s).flatMap (fun x => x.2.calls x.1 F 2) ++ polQ o 2 1 (pol o) ++ adrC o (X o) (full o P0 (X o) (aB o)) ++ (lightC (X o) F [] 2 2 [] (pol o) s.bl (aB o).1 (aB o).2.1 ++
  ((hon o s).calls 2 F (P0.x s.ch.length + 2) ++ viewC o P0 H0 (X o) (ikB o) (pkB o) (F.N 0).nfC s.bl))
def D1 := clear1 F s.ch ++ (stmtC (o := o) F.at' LQ s.ch ++ more o F s) ++ (UQ s.acc).flatMap (cl1 2 F)
def okN (t : List (Safe.Call W4) → BT W4) : Bool := (runQ o F s.acc (LbQ o) s.cl).isSome && [D1 o F s, EQ o F s.acc].all (fun D => clean o o.H (t D) D) && !((pol o).ks.map (·.1)).contains s.tk &&
  s.ws.all (fun x => (R o (F.at' x.1) (upH H0 (F.h x.1)) (F.Au x.1) x.2.1 x.2.2).any (·.all (Ver s.acc ·)) && match x.2.1 with | .d .. => false | _ => true) &&
  s.lg.all fun l => (pr o F l.1 l.2.1 l.2.2.1).any (·.1.1.2.2 == l.2.2.2) && l.2.1.c.avk o 2 l.2.1.sd == (au o)
theorem brk {U β G enc B us f Q D} (h : OrBreak (W := W4) (U := U) (β := β) G enc oQ.H (zero oQ) B us f Q) (nc : NC oQ.H (zero oQ) D) (k : B ++ us.flatMap f ⊆ D) : Q :=
  h.resolve_right fun ⟨_, a, _, _, e, _⟩ => by
    rw [find_none.2 (nc.mono fun _ m => k (mem_append.2 ((mem_append.1 m).imp_right fun m => let ⟨x, u, v⟩ := mem_flatMap.1 m; mem_flatMap.2 ⟨x, a u, v⟩)))] at e; cases e
theorem runs (n t ys) : Runs oQ ((FF).at' t) (ver oQ n) ys ((ver oQ n).chkS oQ ((FF).at' t) ys) :=
  runs_strict (X := ver oQ n) ((FF).ok t).on (let w := PS.wd_bytes (o := oQ) rfl (K := (kem oQ)) (q := fun _ => 4); ⟨⟨w.1.1, w.1.2, w.1.3, show (if n then 3 else 2) < 128 by cases n <;> decide⟩, w.2, w.3⟩) rfl ys
variable {s}
theorem node_gives {t} (h : okN oQ FF s t = true) : (∀ x ys ss r, (false, x, ys, ss) ∈ s.lg → pr oQ FF false x ys = some r → ∀ b ∈ rows s.bl, x.q.hd.m oQ P0 = b.2.m oQ P0 →
      Found oQ P0 H0 (X oQ) (s.ar oQ FF) s.bl [] (au oQ) (x.c.view oQ x.sd) b r.1.1.1 r.1.1.2.1 [(aB oQ)]) ∧ Lit oQ P0 H0 (X oQ) [] (s.ar oQ FF) s.bl (aB oQ).1 (aB oQ).2.1 ∧
    (∀ n, FeePay.Has oQ P0 H0 (X oQ) (s.ar oQ FF) s.bl [] (au oQ) (vr oQ) n → FeePay.Owned oQ P0 H0 (X oQ) (s.ar oQ FF) [] s.ch (hon oQ s) (Ver s.acc) (au oQ) (vr oQ) n) ∧ TdV oQ P0 H0 (X oQ) (ikB oQ) (pkB oQ) s.bl.length (rows s.bl) := by
  simp only [okN, Bool.and_eq_true, all_cons, all_nil, and_true, all_eq_true, Option.any_eq_true, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨r, n1, n2⟩, tk⟩, tr⟩, lg⟩ := h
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
  have law : PS.Law oQ (X oQ).toPS := let l := PS.law_bytes (o := oQ) (g := 1) (t := 0) (K := (kem oQ)) rfl Nat.one_pos; ⟨l.1, l.2, l.3, by decide⟩
  have sub {B} (k : B ⊆ more oQ FF s) : clear1 FF s.ch ++ (stmtC (o := oQ) (FF).at' LQ s.ch ++ ([] ++ B)) ++ (UQ s.acc).flatMap (cl1 2 FF) ⊆ D1 oQ FF s := fun _ m =>
    mem_append.2 ((mem_append.1 m).imp_left fun m => mem_append.2 ((mem_append.1 m).imp_right fun m => mem_append.2 ((mem_append.1 m).imp_right (k ·))))
  have pv {n x ys r} (e : pr oQ FF n x ys = some r) := (pressN_inv _ _ _ _ _ ((FF).ok x.t).on (pressL_inv _ _ _ _ _ (((FF).ok x.t).on _) e).1).1
  have mo := append_subset.1 (Subset.refl (more oQ FF s))
  have m1 := append_subset.1 mo.1; have m2 := append_subset.1 mo.2; have m3 := append_subset.1 m2.2
  refine ⟨fun x ys ss r m e b mb t => ?_, (brk (brk (bytes_light okF al (B := []) nofun an law (ms := []) nofun (d := 2) (aB oQ).1 (aB oQ).2.1 (Lg := []) nofun (pol oQ) (fun _ _ => fr) fun _ => kn)
    n2 (Subset.refl _)) n1 (sub m2.1)).1, brk (brk (whole_owned okF al (B := []) nofun an (X oQ) (ms := []) (nil_subset _) (hon := hon oQ s) ⟨held_ok P0_ok.on
      (filed_of an.split.1.toNode.split.1.arch.2.2 (nil_subset _)) rfl, forall_mem_map.2 fun l m => ?_⟩ (fun _ _ => fr) fun _ => kn) n2 (Subset.refl _)) n1 (sub m3.1) (au oQ) (vr oQ),
    brk (brk (bytes_view okF al (B := []) nofun an (X oQ) (ikB oQ) (pkB oQ) (fun _ _ => fr) fun _ => kn) n2 (Subset.refl _)) n1 (sub m3.2)⟩
  · have ea := (lg _ m).2
    refine ea ▸ (brk (brk (finalS okF al (B := []) nofun an law (ms := []) (nil_subset _) (Lg := Lg oQ s) (p := (pol oQ)) (forall_mem_map.2 fun l u => .inl ⟨?_, ?_⟩) ea.symm (runs false _ ys) e mb t [(aB oQ)]
      (fun _ _ => fr) fun _ => kn) n2 (Subset.refl _)) n1 (sub (append_subset.2 ⟨append_subset.2 ⟨append_subset.2 ⟨fun _ v => (append_subset.1 m1.1).1
        (mem_flatMap.2 ⟨_, mem_map_of_mem m, v⟩), (append_subset.1 m1.1).1⟩, (append_subset.1 m1.1).2⟩, fun _ v => m1.2 (by simpa using v)⟩))).resolve_right
      fun ⟨_, _, _, _, l, _, ne, _, k⟩ => ?_
    · cases l.1; exact .inl rfl; exact .inr (par_ne (X := (ver oQ true).toPS) (X' := (X oQ).toPS) (opsQuad_num _ _ _ _) (by decide) (by decide) (by decide))
    · obtain ⟨⟨y, e, q⟩, _⟩ := lg l u; exact ⟨_, _, y.1.1.1, y.1.1.2.1, (pv e).trans (by rw [← q]), runs _ _ _⟩
    · obtain ⟨i, mi⟩ := exists_mem_of_ne_nil _ ne
      obtain ⟨y, p, v | ⟨_, u, v⟩, no⟩ := k i mi
      · exact tk (mem_map.2 ⟨y, mem_of_getElem? p, v⟩)
      · obtain ⟨l, ml, rfl⟩ := mem_map.1 u; exact no _ (mem_map_of_mem (mem_map_of_mem ml)) v
  · obtain ⟨⟨y, e, _⟩, q⟩ := lg l m
    obtain ⟨_, _, _, g, _⟩ := press_inv (pv e)
    exact ⟨byWord, _, _, _, g, q⟩
def out (s : Sc) := (okN oQ FF s (tabOf oQ.H), (rows s.bl).map (32 * ·.2.memo.length), s.lg.map (·.2.2.2.length), (D1 oQ FF s).eraseDups.length,
  [false, true].map fun n => [((au oQ), (vr oQ)), ((aB oQ).1, (aB oQ).2.1)].map fun y => ((ver oQ n).credit oQ P0 H0 y.1 y.2 (s.ar oQ FF) s.bl []).map (·.v.toNat))
#guard (tale oQ FF).map out == some (true, [1824, 1824, 64, 1824, 64], [1, 1, 1, 1, 1, 1, 1, 1, 0, 0], 554, [[[7, 12, 2], [30, 20, 10]], [[2], [9]]])
end LedgerRules.Safe.Node
#print axioms LedgerRules.Safe.Node.node_gives
