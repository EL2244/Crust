import RecursiveGate.HashCasesClosed
import LedgerRules.ReadCapFree
/-! One test on a chain, the provers' files and named notes. If it returns true, the node accepts the blocks, and the transparent pool and the named notes are safe on that chain, up to a collision or a zero of SHA-256 among the pool's calls, with no extraction assumed (chain_safe). The hypotheses of rec_chainP then hold on it (chain_met). -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
open LedgerRules (Bytes)
/-- header words, transparent part, shielded part -/
abbrev Raw := ((W4 × W4) × W4) × Bytes × Bytes
section
variable (I : Inst) (P : Par) (Hs : Hist) (sch : LedgerRules.ChainCircuits.Sched) (Br : ℕ → Branch W4) (L : ℕ → Lim) (Lb : LaneB W4) (Ck : ℕ → Ask → Bool) (Cy : ℕ → Pack W4 × Bytes → Bool)
/-- the node on blocks, newest first -/
def replay : List Raw → Option (List Bytes × List (Blk W4 × List (Mt W4)) × (St W4 (Hs.S W4) × Lb.S) × List (ℕ × Ask) × List (ℕ × Pack W4 × Bytes))
  | [] => some ([], [], (genesis I.o P Hs, Lb.init), [], [])
  | r :: l => (replay l).bind fun y => let s := y.2.2.1; let n := s.1.n; (CompiledCircuits.nodeX I.o (Hs.re (sch n).2) (Br n) (L n) Lb (Ck n) (Cy n) s r.1 r.2.1 r.2.2).map fun u =>
    (r.2.1 :: y.1, u.2 :: y.2.1, u.1, (askedTop I.o (Br n).par s.1 u.2.1 r.2.2).map (n, ·) ++ y.2.2.2.1, (u.2.1.zip (evs (Br n).par r.2.2)).map (n, ·) ++ y.2.2.2.2)
variable {I P Hs sch Br L Lb Ck Cy}
theorem replay_acc : ∀ {l y}, replay I P Hs sch Br L Lb Ck Cy l = some y → AccX I P Hs sch Br L Lb Ck Cy y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    obtain ⟨y, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨u, b, rfl⟩ := Option.map_eq_some_iff.1 h; exact .cons (replay_acc a) b
end
/-- Gt.R, Gt.Vf and onFile, in forms that run fast -/
def fastR (g : Gt) : RecursiveGate.Rg := let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); RecursiveGate.Rg.of g.key g.k g.S g.kids (memo t shOf)
theorem fastR_eq (g) : fastR g = g.R := by simp only [fastR, memo_eq]; rfl
def fastVf (g : Gt) := RootCheck.vfS g.key g.k g.S (xof cF) g.V
theorem fastVf_eq (g) : fastVf g = g.Vf := by rw [fastVf, cF_eq]; rfl
def tables (g : Gt) (n : ℕ) (F : ℕ → Fil) : List (ℕ × Asg) := let R := fastR g
  (range n).flatMap fun j => let w := (obW R F j).w; (R.ids.map fun i => (i, g.nr i w)).filter fun x => (x.2 173).toNat = x.1
theorem tables_eq (g n F) : tables g n F = onFile g n F := by simp only [tables, fastR_eq]; rfl
theorem safe_imp {o : LedgerRules.Ops W4} {P Hs a J ch} {h : Hon W4} {U V : W4 × W4 → Prop} (i : ∀ y, U y → V y) (s : h.Safe o P Hs a U J ch) : h.Safe o P Hs a V J ch :=
  ⟨s.1.imp fun _ _ _ g x m e => (g x m e).imp fun _ => i _, fun x m l b mb g mg e => (s.2 x m l b mb g mg e).imp fun _ v => v.imp fun _ v => ⟨i _ v.1, v.2⟩⟩
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (sh : Rgy) (ex : Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (S : Shp) (z : Fs) (ct : ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (sv : AdQ)
  (ad : ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC) (st : Bytes → Bytes) (ln v0 sub : ℕ) (raw : List Raw)
  (n : ℕ) (Fl : ℕ → Fil) (E : Array Cx) (find : UInt64 → ℕ) (ix : TowerField.K → ℕ) (P : List HistoryLog.Pf) (P' : List ServiceLog.Pf) (J : ℕ × Pack W4 × Bytes → ℕ)
  (f : Cs W4 → (Array (Call W4) × (Call W4 → ℕ)) × (W4 → Option (Call W4)) × (W4 → Option (Call W4))) (N : List (LedgerRules.Safe.HN W4 × Quo W4))
def gt : Gt := let p := b.2.1.pin; gtH (S := S) b.2.1.c z ct ad (decW ⟨p.a, p.b, p.c, p.d⟩)
/-- the chain that the node accepts, under the one row b of the branch table -/
def chainOf (k : tabX b [] (fun _ => ex) = true) := let h := tab_ex k; let cs := cfg b []; let I := I0 h; let c := cs 0; let v := fastVf (gt b S z ct ad)
  replay I c.P (H0 cs) (schC cs) (brAt b [] fun _ => ex) (fun _ => L) (laneNet (primL ln v0) I.o (laneC b [] ln v0 sub [])) (fun _ _ => true)
    (fun t y => sealOk I.o (cs t).P (rgy (fun _ => sh) b.2.1.pin) v st y.1 y.2) raw
/-- The parts of the test: circuit files; the provers' tables and trees; the inner proofs; the block proofs; the named notes; no collision among the listed calls. -/
def chainParts : List (Thunk Bool) := if k : tabX b [] (fun _ => ex) = true then match chainOf b sh ex L S z ct ad st ln v0 sub raw k with
  | none => [.pure false]
  | some y => let h := tab_ex k; let cs := cfg b []; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let g := gt b S z ct ad; let gy := rgy (fun _ => sh) b.2.1.pin
    let ch := y.2.1; let Q := y.2.2.2.2; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    [.mk fun _ => isC (fun _ => ex) b && mixAll b [] (fun _ => none) (fun _ => sh) (fun _ => ex) m cap cbLn L (fun _ => S) (fun _ => z) (fun _ => ct) (fun _ => sv) (fun _ => ad),
     .mk fun _ => forW g n Fl E find (ix · % n), .mk fun _ => kidsB E find c.chid P P',
     .mk fun _ => Q.all fun y => (Fl (J y)).e = (st y.2.2).tail && rootW g n Fl gy I.o 0 0 true (anc I.o y.2.1) (opens I.o c.P y.2.1) (J y),
     .mk fun _ => N.all fun x => x.1.2.pk = x.1.1.pk I.o c.P ∧ x.2.au I.o c.d = x.1.1.au,
     .mk fun _ => let Y := tables g n Fl
      let D0 := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length))
      let D1 := D0 ++ Q.flatMap fun y => (evH I.o (F.at' y.1) y.2.1 [] []).own I.o (F.at' y.1) 4094 y.2.1
      shutB (N := S) c z I Y P P' (D1 ++ devD h ch Q (((DerivationTables.pool (S := S) c z I Y).flatMap (·.2.2)).flatMap (·.base)) ++ Hon.calls c.d F (c.P.x ch.length + 2) ⟨N, []⟩)
        (Q.map fun y => (gy.n, hdr I.o gy true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail)) f]
  else [.pure false]
variable {b sh ex m cap cbLn L S z ct sv ad st ln v0 sub raw n Fl E find ix P P' J f N}
/-- If the test passes, the node accepts the blocks, and the transparent pool and the named notes are safe on that chain, where a signature counts if it verifies in one of
    the given tables. The one case left is a collision or a zero of SHA-256 among the transparent pool's calls. -/
theorem chain_safe (t : (chainParts b sh ex m cap cbLn L S z ct sv ad st ln v0 sub raw n Fl E find ix P P' J f N).all (·.get) = true) :
    ∃ k, ∃ y ∈ chainOf b sh ex L S z ct ad st ln v0 sub raw k, let cs := cfg b []; let o := (I0 (tab_ex k)).o; let c := cs 0; let q := laneC b [] ln v0 sub []; let ch := y.2.1
    ∀ Sh Bx, Sm Bx → let lz := y.1.map fun x => (cutG x).1; let BL := laneB o q Sh Bx (lblks o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe o c.P q (q.lim BL) Sh lz ch y.2.2.1.2.1 ∧
      Hon.Safe o c.P (H0 cs) c.d ⟨N, []⟩ (fun u => ∃ x ∈ onFile (gt b S z ct ad) n Fl, ∃ v ∈ sgs c z.d x.1 x.2, c.Ver v u) (c.P.x ch.length + 2) ch) := by
  unfold chainParts at t; split at t; swap; cases t
  rename_i k; refine ⟨k, ?_⟩; split at t; cases t
  rename_i y e; refine ⟨y, e, ?_⟩
  simp only [all_cons, all_nil, Bool.and_true, Thunk.get, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, tables_eq] at t
  obtain ⟨⟨i, o⟩, t1, t2, t3, t4, t5⟩ := t
  obtain ⟨k', u⟩ := closed_safe o i
  have cy : ∀ t, isC (fun _ => ex) ([b].getD (idx ([] : List (Ln3 σ τ ρ)) t) b) = true := fun _ => i
  have a := replay_acc e; rw [fastVf_eq] at a
  have q : y.2.2.2.2.filter (fun x => isC (fun _ => ex) ([b].getD (idx ([] : List (Ln3 σ τ ρ)) x.1) b)) = y.2.2.2.2 := filter_eq_self.2 fun _ _ => cy _
  replace u := u st (fun _ _ => true) ln v0 sub [] _ _ _ _ _ (by simp only [cy]; exact a)
  dsimp only at u; rw [q] at u
  obtain ⟨X, tb, ts, x, -, u⟩ := u n Fl E find ix P P' J f _ t1 t2 t3 t5
  intro cs o c q ch Sh Bx s
  refine (u Sh Bx s).imp_left (.imp_right fun ⟨R, v⟩ => ?_)
  obtain ⟨-, B, b1, -, Y, -, -, v⟩ := v R le_rfl
  have w := fun U V => cap_free (cy := fun t => isC (fun _ => ex) ([b].getD (idx ([] : List (Ln3 σ τ ρ)) t) b)) (tab_ex k) R ⟨N, []⟩ U V (c.P.x ch.length + 2) ch
  have s := (v B ⟨N, []⟩ (fun _ => id) (fun _ m => liftS_tg _ _ (b1 m)) ((w (fun _ => True) fun _ _ => True).1.2 ⟨t4, nofun⟩)
    (append_subset.2 ⟨fun _ m => mem_append_left _ (b1 m), fun _ m => mem_append_right _ ((w (fun _ => True) fun _ _ => True).2.1.1 ▸ m)⟩)).1.2.1
  refine safe_imp (fun u ⟨t, _, h⟩ => ?_) ((w _ fun _ _ => True).2.2.1.1 s)
  replace h := (if_pos (cy t)).mp h; obtain ⟨y, m, -, z, p, h⟩ := @of_decide_eq_true _ (_) h; exact ⟨z, (x y m).2 p, h⟩
/-- Each stamp of an accepted chain passed the node's check of its proof. -/
theorem stamps_pass {I P Hs sch Br L Lb Ck Cy ls ch s A Q} (h : AccX I P Hs sch Br L Lb Ck Cy ls ch s A Q) : ∀ q ∈ Q, Cy q.1 q.2 = true := by
  induction h with
  | nil => nofun
  | cons _ a ih => exact forall_mem_append.2 ⟨forall_mem_map.2 (all_eq_true.1 (Bool.and_eq_true_iff.1 (Option.filter_eq_some_iff.1 a).2).2), ih⟩
theorem seal_node {o P g vf st p e} (h : sealOk o P g vf st p e = true) : nodeR o P g true (st e).tail vf p = true := (Bool.and_eq_true_iff.1 h).2
theorem gt_ok (i : isC (fun _ => ex) b = true) (o : mixAll b [] (fun _ => none) (fun _ => sh) (fun _ => ex) m cap cbLn L (fun _ => S) (fun _ => z) (fun _ => ct) (fun _ => sv) (fun _ => ad) = true) :
    (gt b S z ct ad).ok = true := by
  simp only [mixAll, all_cons, all_nil, i, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.and_true] at o; exact o.2.1.1.2
attribute [local irreducible] forW rootW kidsB shutB mixAll tabX treeW Gt.ok Gt.Loc AllK AllSK recWide fitB RootCheck.rootB RootCheck.name RootCheck.calls nodeR in
/-- If the test passes, the hypotheses of rec_chainP hold, for the one branch b: its mechanical check; the node accepts the blocks; on the log Cs of the provers' calls
    the inner proofs decode (Same, AllK, AllSK); each block proof is accepted and meets Loc; and the named notes are well-formed, with no device's run listed. -/
theorem chain_met (t : (chainParts b sh ex m cap cbLn L S z ct sv ad st ln v0 sub raw n Fl E find ix P P' J f N).all (·.get) = true) :
    ∃ k, ∃ y ∈ chainOf b sh ex L S z ct ad st ln v0 sub raw k, let h := tab_ex k; let cs := cfg b []; let I := I0 h; let c := cs 0
    let g := gt b S z ct ad; let r := rgy (fun _ => sh) b.2.1.pin; let Cs := Calls (treeW g.R Fl) E find
    (isC (fun _ => ex) b = true ∧ mixAll b [] (fun _ => none) (fun _ => sh) (fun _ => ex) m cap cbLn L (fun _ => S) (fun _ => z) (fun _ => ct) (fun _ => sv) (fun _ => ad) = true) ∧
    AccX I c.P (H0 cs) (schC cs) (brAt b [] fun _ => ex) (fun _ => L) (laneNet (primL ln v0) I.o (laneC b [] ln v0 sub [])) (fun _ _ => true)
      (fun t q => sealOk I.o (cs t).P r g.Vf st q.1 q.2) y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 ∧
    (∃ G, Same Cs G ∧ AllK c.chid G ∧ AllSK c.chid G) ∧
    (∀ q ∈ y.2.2.2.2, let e := (st q.2.2).tail; let M := g.nm r I.o c.P q.2.1 e
      nodeR I.o c.P r true e g.Vf q.2.1 = true ∧ g.Loc (g.Blocks Cs) (WB realC Cs) M.2 M.1) ∧
    Hon.Ok c.d (fam h QuadByteHash.p12) ⟨N, []⟩ := by
  unfold chainParts at t; split at t; swap; cases t
  rename_i k; refine ⟨k, ?_⟩; split at t; cases t
  rename_i y e; refine ⟨y, e, ?_⟩
  simp only [all_cons, all_nil, Bool.and_true, Thunk.get, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, tables_eq] at t
  obtain ⟨⟨i, o⟩, t1, t2, t3, t4, -⟩ := t
  have a := replay_acc e; rw [fastVf_eq] at a
  obtain ⟨G, s, k1, k2, lc⟩ := one_calls (gt_ok i o) t1 t2
  refine ⟨⟨i, o⟩, a, ⟨G, s, k1, k2⟩, fun q v => ⟨?_, ?_⟩, t4, nofun⟩
  · have := seal_node (stamps_pass a q v); rwa [show cfg b [] q.1 = cfg b [] 0 from rfl] at this
  have := lc _ _ _ _ _ (t3 q v).2; rw [(t3 q v).1] at this; exact this
#print axioms chain_safe
#print axioms chain_met
end CompiledCircuits.Cfg
