import FeeChannel.AccountMint
import FeeChannel.PressLogEntry
import FeeChannel.CountPremise
/-! On the byte node (BLAKE3, 2-of-3, chkO): a mint, fat, thin, a merge. okT gives all premises of bytes_tag with k = 1 (theorem); okT and the list reader are interpreter runs. -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
deriving instance DecidableEq for ChainCircuits.Ev
variable (o : Ops W4) (F : Fam o P0 H0)
def XT : FeePay W4 := (pfB o (kem o) fun _ => 4).tagged o
def prT (x : Pr W4) (ys : List (PyF W4)) := pressL o (F.at' x.t) 2 x.sd (readsGap o) ((XT o).chkO o (F.at' x.t) ys) x.c x.en none false x.q (sec o x.q)
def sendT (s : Sc) (r : FeePay.Ask W4) (fee : Nat) : Option Sc := do
  let t := s.cl.length; let p ← (XT o).buildO o (F.at' t) (F.Au t) low (fun _ => true) (au o) (vr o) (P0.x t) r
  let lg ← [0, 2].mapM fun i => do
    let sd ← (sds o)[i]?; let c ← enrol o P0 (KL o) 2 2 sd (RQ o); let x : Pr W4 := ⟨t, sd, c.1, c.2, p.q⟩
    pure (false, x, r.to, (← prT o F x r.to).1.1.2.2)
  let u ← ChainCircuits.prove o (F.at' t) (upH H0 (F.h t)) (s.ar o F) (fun i => (r.ks o (au o) (vr o) i).nk) p (if t = 0 then (F.Au t).sign o p.tmp p.tmp else (pol o).rows o 2 2 [0, 2]) fee t
  pure ⟨(lbC.enc ([sec o p.q], []), [u.1], []) :: s.cl, u.2.filterMap (fun | .own f w => some (t, f, w) | _ => none) ++ s.ws, lg ++ s.lg, if t = 0 then o.H DomainTagNumber.key [p.tmp] else s.tk⟩
def payT (s : Sc) (v : Nat) : Option Sc := let live (y : PK W4 × Note W4) := accept o P0 H0 (s.ar o F) y.1 y.2; let ms := (msM o).map (·.2)
  let y := (XT o).lead o (F.at' 0) H0 (au o) (vr o) (rows s.bl) ms live (P0.x s.cl.length + 1) (full o P0 (XT o) (aB o)) (v + 2 ^ 56 * (2 ^ 24 - 1), [])
  let ins := (if v = 0 then [] else y.2) ++ ((XT o).found o P0 H0 (au o) (vr o) (rows s.bl) ms).filter fun n => live n && n.2.v > 15
  sendT o F s ⟨ins, if v = 0 then [] else [y.1], 0, 3, .ofNat ((ins.map (·.2.v.toNat)).sum - v - 3), {}, .z, o.num v⟩ 1
def taleT := [30, 20, 0].foldlM (payT o F) { cl := [(lbC.enc ([], [secM o]), [], mtM o)] }
variable (s : Sc)
def zT (q : SReq W4) := ((s.lg.find? (·.2.1.q.hd.As == q.hd.As)).map (FeePay.evs ·.2.2.1)).getD []
def LgT : List (Pf W4) := s.lg.map fun l => (l.2.1, .inl l.2.2.1, l.2.2.2)
def DT := clear1 F s.ch ++ (stmtC (o := o) F.at' LQ s.ch ++ ([] ++ tagC (XT o) (msM o) (zT s) F 2 2 (LgT s) (pol o) s.bl (au o) (vr o))) ++ (UQ s.acc).flatMap (cl1 2 F)
def okT (t : List (Safe.Call W4) → BT W4) : Bool := (runQ o F s.acc (LbQ o) s.cl).isSome && [DT o F s, EQ o F s.acc].all (fun D => clean o o.H (t D) D) && !((pol o).ks.map (·.1)).contains s.tk &&
  s.ws.all (fun x => (R o (F.at' x.1) (upH H0 (F.h x.1)) (F.Au x.1) x.2.1 x.2.2).any (·.all (Ver s.acc ·)) && match x.2.1 with | .d .. => false | _ => true) &&
  s.lg.all fun l => (prT o F l.2.1 l.2.2.1).any (·.1.1.2.2 == l.2.2.2) && (l.2.1.c.avk o 2 l.2.1.sd == au o && (l.2.1.c.view o l.2.1.sd == vr o && zT s l.2.1.q == FeePay.evs l.2.2.1))
variable {s}
theorem tag_gives {t} (h : okT oQ FF s t = true) (mm : ∀ m ∈ msM oQ, (m.1, m.2.2) ∈ mintsT s.ch) : AllOwn (XT oQ) 1 (au oQ) (vr oQ) (rows s.bl) (msM oQ) FF 2 (LgT s) := by
  simp only [okT, Bool.and_eq_true, all_cons, all_nil, and_true, all_eq_true, Option.any_eq_true, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at h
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
  refine ((brk (brk (bytes_tag okF al (B := []) nofun an (X := XT oQ) (PS.wd_bytes (o := oQ) rfl (K := kem oQ) (q := fun _ => 4)).1 mm (Lg := LgT s) (forall_mem_map.2 fun l u => ?_) (p := pol oQ) rfl
    (fun _ _ => fr) fun _ => kn) n2 (Subset.refl _)) n1 (Subset.refl _)).resolve_right fun ⟨_, _, _, _, l, _, ne, _, k⟩ => ?_).imp_right
    fun h t y r b m u _ => h t y r b m u (forall_mem_map.2 fun _ _ _ => ⟨_, rfl⟩)
  · obtain ⟨⟨y, e, q⟩, _, v, z⟩ := lg _ u
    exact (tag_bytes rfl z (fun _ => v) ((pressN_inv _ _ _ _ _ ((FF).ok _).on (pressL_inv _ _ _ _ _ (((FF).ok _).on _) e).1).1.trans (by rw [← q]))).h
  · obtain ⟨i, mi⟩ := exists_mem_of_ne_nil _ ne
    obtain ⟨y, p, v | ⟨_, u, v⟩, no⟩ := k i mi
    · exact tk (mem_map.2 ⟨y, mem_of_getElem? p, v⟩)
    · obtain ⟨l, ml, rfl⟩ := mem_map.1 u; exact no _ (mem_map_of_mem ml) v
def liteT (s : Sc) (y : W4 × W4) := let v := { (XT oQ).indexH oQ P0 1 (fun _ => .z) 1 4 (rows s.bl) (msM oQ) with nf := fun _ _ => none }
  (((XT oQ).syncT oQ P0 H0 y.1 y.2 1 (fun _ => .z) false v {}).bind ((XT oQ).balT oQ P0 H0 y.1 y.2 v)).map (·.map (·.v.toNat) |>.mergeSort)
#guard (taleT oQ FF).any fun s => okT oQ FF s (tabOf oQ.H) && (msM oQ).all (fun m => (mintsT s.ch).contains (m.1, m.2.2)) &&
  (rows s.bl).map (fun b => ((((XT oQ).ents oQ b.2.toHd).take 1).filterMap ((XT oQ).out oQ P0 ((XT oQ).ovk oQ (vr oQ)) b.2)).map (·.v.toNat)) == [[30], [], []] &&
  (rows s.bl).map (32 * ·.2.memo.length) == [1824, 64, 576] && liteT s (au oQ, vr oQ) == some [2, 2, 43] && liteT s ((aB oQ).1, (aB oQ).2.1) == some [20, 30]
end LedgerRules.Safe.Node
#print axioms LedgerRules.Safe.Node.tag_gives
