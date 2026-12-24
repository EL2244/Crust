import FeeChannel.NodeKernel
import FeeChannel.PayLiveness
/-! Liveness on the byte node's chain (kernel): a sixth, short, payment meets all premises of bytes_pay and build_press, no event occurs, and the plan lives.
    The unsafe definition genP only collects hash values that the table tb lacks; the kernel checks each (p0 to p9). -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
section
variable (o : Ops W4) (F : Fam o P0 H0)
/-- after a restore under both memo formats: 5 to B, short, on the newest channel note (worth 2), beside the change (12) -/
def rq : FeePay.Ask W4 := let held := [false, true].flatMap fun m => (ver o m).found o P0 H0 (au o) (vr o) (rows sc.bl) []; let a := full o P0 (X o) (aB o)
  ⟨(held.filter fun n => n.2.v == 2).take 1 ++ held.filter fun n => n.2.v == 12,
    (((X o).walk o P0 H0 ((X o).outgoing o P0 ((X o).ovk o (vr o))) (rows sc.bl)).getLast?.bind fun y => (X o).evid o (F.at' 0) H0 (au o) (vr o) held y.1.2 y.2).toList.map fun e =>
      ⟨a.pk, dg o a, (5 + 2 ^ 56 * (2 ^ 24 - 1), []), .inr e⟩, 0, 3, 6, {}, .z, o.num (82 : Nat)⟩
def pl := (X o).build o (F.at' sc.ch.length) (F.Au sc.ch.length) low (fun _ => true) (au o) (vr o) (P0.x 5) (rq o F)
def sg := (pol o).rows o 2 2 [0, 2]
def nkq (i : Nat) := ((rq o F).ks o (au o) (vr o) i).nk
def UP (p : Plan W4) := UQ sc.acc ++ ownU sc.ch.length (prove o (F.at' sc.ch.length) (upH H0 (F.h sc.ch.length)) (now F sc.ch) (nkq o F) p (sg o) 1 5)
def DP (p : Plan W4) := clear1 F sc.ch ++ (stmtC (o := o) F.at' LQ sc.ch ++ ([] ++ ChainCircuits.versC (F.N sc.ch.length).sc.core (fun a => (rq o F).ks o (au o) (vr o) a.2) (nkq o F) ((X o).req o (au o) (rq o F))
  (planCk o (F.at' sc.ch.length) (X o) (au o) (vr o) (P0.x 5) (fun _ => true) (rq o F)) p (now F sc.ch) (sg o) 1 5)) ++ (UP o F p).flatMap (cl1 2 F)
def EP (p : Plan W4) := clear2 F sc.ch ++ (UP o F p).flatMap (cl2 F)
def okP (t : Plan W4 → BT W4) : Bool := sc.ch.length == 5 && (rq o F).to.map (·.how.isRight) == [true] && (rq o F).ins.length == 2 &&
  (rq o F).ins.all (fun y => y.1.au == au o && accept o P0 H0 (now F sc.ch) y.1 y.2 && ((now F sc.ch).leaves.take 5).any (·.contains (y.2.cm o)) &&
    min (F.at' sc.ch.length).C (rq o F).ins.length * (P0.x 5 - (now F sc.ch).born P0 (y.2.cm o)) ≤ 4) &&
  (pl o F).any fun p => p.q.hd.memo.length == 2 && (sg o).map Row.shape == (F.Au sc.ch.length).shape &&
    (F.at' sc.ch.length).ok ((F.Au sc.ch.length).met (val o) p.au (p.q.msg o (F.at' sc.ch.length)) (sg o)) &&
    clean o o.H (t p) (DP o F p) && clean o o.H (t p) (EP o F p) && ((DP o F p).all fun a => o.H a.1 a.2 != oneQuad (val o)) &&
    ((readsGap o).surplus o (F.at' sc.ch.length) p.q.hd none).isSome && sc.lg.any fun l => l.2.1.c.avk o 2 l.2.1.sd == au o && l.2.1.c.view o l.2.1.sd == vr o
end
def tabP : BT W4 := eval% ((pl oQ FF).map fun p => tabOf oQ.H (DP oQ FF p ++ EP oQ FF p)).getD .nil
unsafe def genP : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do
    let y := oQ.H t xs
    if tb.get (Demo.fp t xs) != some (t, y :: xs) then ref.modify (·.put (Demo.fp t xs) (t, y :: xs))
    pure y
  if okP _ (FK H lcProof) (fun _ => tabP) then ref.get else pure .nil
open Lean Elab Term in
elab "tabP%" : term => do pure (toExpr (← unsafe genP))
def tbP : BT W4 := tabP%
theorem p0 : part oQ.H tbP 0 = true := by rw [oQ_fast]; decide +kernel
theorem p1 : part oQ.H tbP 1 = true := by rw [oQ_fast]; decide +kernel
theorem p2 : part oQ.H tbP 2 = true := by rw [oQ_fast]; decide +kernel
theorem p3 : part oQ.H tbP 3 = true := by rw [oQ_fast]; decide +kernel
theorem p4 : part oQ.H tbP 4 = true := by rw [oQ_fast]; decide +kernel
theorem p5 : part oQ.H tbP 5 = true := by rw [oQ_fast]; decide +kernel
theorem p6 : part oQ.H tbP 6 = true := by rw [oQ_fast]; decide +kernel
theorem p7 : part oQ.H tbP 7 = true := by rw [oQ_fast]; decide +kernel
theorem p8 : part oQ.H tbP 8 = true := by rw [oQ_fast]; decide +kernel
theorem p9 : part oQ.H tbP 9 = true := by rw [oQ_fast]; decide +kernel
theorem tbP_ok : memo (memo oQ.H tb) tbP = oQ.H := by
  rw [tb_ok]; exact memo_eq _ _ (n := 10) (by decide +kernel) (by simp only [range_succ, range_zero, nil_append, cons_append, forall_mem_cons, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, true_and]; nofun)
theorem okP_ok : okP _ (FK _ tbP_ok) (fun _ => tabP) = true := by decide +kernel
theorem pay_ex : ∃ st p, runQ oQ FF sc.acc (LbQ oQ) sc.cl = some st ∧ pl oQ FF = some p ∧ p.q.hd.memo.length = 2 ∧
    Lives 1 .z .z QuadByteHash.p12 2 okF sc.ch (LQ sc.ch.length) (LbQ oQ) (chkQ oQ sc.acc sc.ch.length) st (nkq oQ FF) p (sg oQ) 1 5 ∧
    ∃ sd c, (pressN oQ ((FF).at' sc.ch.length) 2 sd (readsGap oQ) ((X oQ).chkS oQ ((FF).at' sc.ch.length) (rq oQ FF).to) c (c.tag oQ 2 sd) none p.q none).isSome = true := by
  have g : ∀ H e, okP _ (FK H e) (fun _ => tabP) = true → okP oQ FF (fun _ => tabP) = true := fun _ e => by subst e; exact id
  have k := g _ _ okP_ok
  have h := node_ex.1
  simp only [okN, Bool.and_eq_true, all_cons, all_nil, and_true, all_eq_true, Option.any_eq_true, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨r, -⟩, -⟩, tr⟩, -⟩ := h
  simp only [okP, Bool.and_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, contains_iff_mem] at k
  obtain ⟨⟨⟨⟨n, -⟩, l2⟩, ins⟩, p, e, ⟨⟨⟨⟨⟨⟨lm, s1⟩, s2⟩, n1⟩, n2⟩, no⟩, su⟩, l, -, ea, ev⟩ := k
  obtain ⟨u, su⟩ := Option.isSome_iff_exists.1 su
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have an : AcceptedN _ _ _ _ _ _ _ _ sc.ch _ := runQ_ok r
  have al : AllTrue FF (Ver sc.acc) (UQ sc.acc) := fun i e m y q => by
    obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 q
    exact (tr x mx).1.imp fun _ v => ⟨v.1, fun y m => of_decide_eq_true (v.2 y m)⟩
  have kn : Knows oQ (FF).at' LQ (chkQ oQ sc.acc) (prtQ oQ FF sc.acc) sc.ch (Ans oQ (UQ sc.acc) LQ) := fun ⟨i, _, _⟩ _ k y m => by
    obtain ⟨x, mx, q⟩ := any_eq_true.1 (all_eq_true.1 k y m)
    simp only [Bool.and_eq_true, beq_iff_eq] at q; obtain ⟨rfl, q⟩ := q
    exact ⟨.inr x.2, mem_map_of_mem mx, rfl, q, fun _ _ e => by simpa [e] using (tr x mx).2⟩
  have fr : Fresh sc.ch := (lane1_fresh P0_ok.on an.split.2).2.1
  refine ⟨st, p, r, e, lm, (brk (brk (bytes_pay okF al (B := []) nofun an ⟨show P0.branch.toNat < _ by decide, show P0.dH - P0.lgE ≤ _ by decide, show P0.room < _ by decide⟩
    (Nat.le_refl 2) (fun _ _ => show P0.room ≤ wideQuad P0 false 1 by decide) rfl e (.inl (ne_nil_of_length_pos (by omega))) (by omega) (Nat.le_of_eq n.symm)
    (fun y m => let ⟨⟨⟨a, b⟩, c⟩, d⟩ := ins y m; ⟨a, b, c, d⟩) (.inl rfl) (.inl rfl) (by rw [n]; decide) (.inr (Nat.le_add_right ..)) (show 1 ≤ 3 by decide) (by rw [n]; decide) ⟨s1, s2⟩
    (fun _ _ => fr) fun _ => kn) (clean_nc n2) (Subset.refl _)) (clean_nc n1) (Subset.refl _)).resolve_left fun ⟨a, m, u⟩ => no a m u, l.2.1.sd, l.2.1.c, ?_⟩
  obtain ⟨_, t, q, _⟩ := build_press (c := l.2.1.c) (d := 2) (sd := l.2.1.sd) (ln := none) ((FF).ok _) rfl (by rw [ea, ev]; exact e) (fun y m => by
    have := (ins y m).1.1.2
    simp only [accept, P0_ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, ea ▸ (ins y m).1.1.1⟩) (ne_nil_of_length_pos (by omega)) (by omega) su
  exact congrArg Option.isSome q
end LedgerRules.Safe.Node
#print axioms LedgerRules.Safe.Node.pay_ex
