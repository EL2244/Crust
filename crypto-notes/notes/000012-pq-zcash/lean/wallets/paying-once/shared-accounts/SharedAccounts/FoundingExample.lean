import SharedAccounts.FoundingScenes
import SharedAccounts.AddressPolicy
import LedgerRules.SafeChain
/-! Non-vacuity of found_end, restore, policy, spend and found_ground on a kernel-run chain (deposit, F, empty, payment, sweep after a restore). -/
namespace LedgerRules.Safe.SetupScenes
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
deriving instance DecidableEq for Card
variable (s : Sc)
def Sc.iss (sd : Nat) : List (Card Nat) := (s.js.filter (·.1 == sd)).map (·.2.card o P0 KL 2 sd)
def rowsOf : ChainCircuits.Fact Nat × Wit Nat → List (Call Nat) | (_, .s w) => rowsQ o 2 1 w.auth | _ => []
def klC (d : Nat) : Call Nat := (DomainTagNumber.kl, [(myLeaf o KL d lab).1, (myLeaf o KL d lab).2])
def Sc.B : List (Call Nat) := s.X.flatMap rowsOf ++ s.js.flatMap (fun h => cardC o 2 h.1 (h.2.card o P0 KL 2 h.1) ++ jnC o P0 2 (h.2.fill o P0 KL h.1)) ++
  s.Lf.flatMap (fun f => (opn o 2 xm (findKey o f.1.sd) f.1.q.hd).toList.flatMap (f.1.calls FF 2 KL)) ++
  s.Lg.flatMap (fun p => devC NS.sc (p.1.c.avk o 2 p.1.sd) p.1.q ++ cardC o 2 p.1.sd p.1.c) ++ shwC FF 2 11 s.x s.vf s.mk0 s.e s.pt ++ hostC o P0 s.L 1 1 ++ klC 11 :: klC 12 :: keyC o (pakV o (s.x.avk o 2 11) s.x.vr 3)
def Sc.D : List (Call Nat) := chainC NS.sc s.ch ++ s.B ++ s.X.flatMap (witC NS.sc)
def Sc.Z := mkZ o P0 (s.ch.map (·, lk s.X, 0))
instance (x : Card Nat) : Decidable (Small x) := inferInstanceAs (Decidable (_ ∧ _))
instance (i sd x) : Decidable (TagForged o 2 i sd x) := inferInstanceAs (Decidable (¬ _))
def Sc.pre : Bool := s.valid && s.js.all (fun h => (join o P0 KL 3 2 h.1 h.2).isSome && Small (h.2.card o P0 KL 2 h.1)) &&
  s.Lf.all (fun f => pressFd o P0 KL 2 f.1.sd xm chkO f.1.q f.1.b f.1.nk == some f.2 &&
    (opn o 2 xm (findKey o f.1.sd) f.1.q.hd).all fun u => Small (u.card o KL 2 f.1.sd) && ¬ TagForged o 2 s.iss f.1.sd (u.card o KL 2 f.1.sd)) &&
  s.Lg.all (fun p => (press o P0 2 p.1.sd chkO p.1.c p.1.en none p.1.q).any (·.2.2 == p.2) && Small p.1.c && ¬ TagForged o 2 s.iss p.1.sd p.1.c) &&
  (shw o P0 HS 2 11 s.x s.en 3 s.vf s.mk0 s.e s.pt == some (s.pk, s.X0) && Small s.x && ¬ TagForged o 2 s.iss 11 s.x) &&
  s.Z.any (fun z => z.b == s.y.1 && 0 < z.c && hostOk o P0 s.X0 (z.vw 0).rt s.L 1 1 && (z.b.leaves.contains (s.n.cm o) && s.n.pk == s.pk)) &&
  (s.Lf.length == 2 && s.Lg.length == 2 && s.ch.length == 5)
abbrev Sg := SgL o 2 (VerLists (· ∈ s.bad) s.Lg s.Lf) s.D
/-- the premises of found_end -/
structure Prem (z : WB Nat) : Prop where
  c : Cx o P0 s.D
  is : ∀ sd, ∀ x ∈ s.iss sd, Iss o P0 s.D 3 2 KL sd x
  lg : ∀ x ∈ s.Lg, x.1.Any o P0 s.D 2 x.2
  lf : ∀ x ∈ s.Lf, x.1.Ok FF s.D 2 xm KL x.2
  H : FF.Ok (Sg s) s.D (leaves o P0 s.ch) (views o P0 s.ch) s.Z []
  h : shw o P0 HS 2 11 s.x s.en 3 s.vf s.mk0 s.e s.pt = some (s.pk, s.X0)
  sc : shwC FF 2 11 s.x s.vf s.mk0 s.e s.pt ⊆ s.D ∧ Small s.x
  mz : z ∈ s.Z
  lt : 0 < z.c
  ho : hostOk o P0 s.X0 (z.vw 0).rt s.L 1 1 = true
  hc : hostC o P0 s.L 1 1 ⊆ s.D
  n0 : ¬ TagForged o 2 s.iss 11 s.x
  n1 : ∀ p ∈ s.Lg, ¬ TagForged o 2 s.iss p.1.sd p.1.c
  n2 : ∀ f ∈ s.Lf, ∀ u, opn o 2 xm (findKey o f.1.sd) f.1.q.hd = some u → ¬ TagForged o 2 s.iss f.1.sd (u.card o KL 2 f.1.sd)
  paid : s.n.cm o ∈ z.b.leaves ∧ s.n.pk = s.pk ∧ s.Lf.length = 2 ∧ s.Lg.length = 2
variable {s}
theorem prem {t : BT Nat} (h : s.pre = true) (n : t.ok kk s.D = true) : ∃ z, Prem s z := by
  simp only [Sc.pre, Sc.valid, Bool.and_eq_true, all_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq, contains_iff_mem, Option.any_eq_true, Option.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ch, u⟩, tr⟩, v⟩, js⟩, lf⟩, lg⟩, ⟨sh, sm⟩, n0⟩, z, mz, ⟨⟨_, lt⟩, ho⟩, pd⟩, ⟨l1, l2⟩, _⟩ := h
  obtain ⟨st, ch⟩ := runCh_ok kk HS ch
  have c : Cx o P0 s.D := ⟨BT.nc n, kk.num, P0_ok⟩
  have bD : s.B ⊆ s.D := fun _ a => mem_append_left _ (mem_append_right _ a)
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, _⟩ := bD
  have t1 : ∀ y ∈ s.X, True1 o P0 HS Au (Sg s) y := fun y m => by
    obtain ⟨l, e, g⟩ := tr y m
    refine ⟨Option.isSome_of_eq_some e, ?_⟩
    obtain ⟨f, w⟩ := y
    rintro x w' ⟨⟩ ⟨⟩
    refine (true_quorumL c (by decide) e (fun y q => ?_) fun _ q => b1 (mem_flatMap.2 ⟨_, m, q⟩)).2 _ _ rfl rfl
    simpa [Sc.ver, VerLists, or_assoc] using g y q
  have wd : ∀ f ∈ s.X.map (·.1), Wd Au NS (Sg s) s.D (lk s.X) f := fun f m => by
    obtain ⟨x, mx, ex⟩ := mem_map.1 m
    cases q : s.X.find? (·.1 == f) with
    | none => simpa [ex] using find?_eq_none.1 q x mx
    | some y =>
      have e : y.1 = f := by simpa using find?_some q
      have my := mem_of_find?_eq_some q
      exact ⟨y.2, by simp only [lk, q]; rfl, e ▸ (t1 y my).1, e ▸ fun _ a => mem_append_right _ (mem_flatMap.2 ⟨y, my, a⟩), e ▸ (t1 y my).2⟩
  have e : (s.ch.map fun b => ((b, lk s.X, 0) : WBlk Nat)).map (·.1) = s.ch := by simp [Function.comp_def]
  have H := link (N := NS) c (e.symm ▸ ch) (e.symm ▸ fun _ a => mem_append_left _ (mem_append_left _ a)) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact wd f (v b mb y my f mf))
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H
  refine ⟨z, c, fun sd x m => ?_, fun x m => ?_, fun x m => ⟨⟨chkO, (lf x m).1⟩, fun y q => ⟨fun _ a => b3 (mem_flatMap.2 ⟨x, m, by simpa [q] using a⟩), ((lf x m).2 y q).1⟩⟩,
    H.fam c, sh, ⟨b5, sm⟩, mz, lt, ho, b6, n0, fun p m => (lg p m).2, fun f m u q => ((lf f m).2 u q).2, pd.1, pd.2, l1, l2⟩
  · obtain ⟨j, mj0, rfl⟩ := mem_map.1 m
    obtain ⟨mj, q⟩ := mem_filter.1 mj0
    obtain rfl : j.1 = sd := by simpa using q
    have w := append_subset.1 (show _ ⊆ s.D from fun _ a => b2 (mem_flatMap.2 ⟨j, mj, a⟩))
    obtain ⟨⟨x, en⟩, q⟩ := Option.isSome_iff_exists.1 (js j mj).1
    exact ⟨w.1, (js j mj).2, .inr ⟨j.2, en, (join_ok P0_ok q).1 ▸ q, w.2⟩⟩
  · have w := append_subset.1 (show _ ⊆ s.D from fun _ a => b4 (mem_flatMap.2 ⟨x, m, a⟩))
    obtain ⟨⟨⟨⟨dp, kp, ss⟩, q, rfl⟩, sm⟩, _⟩ := lg x m
    exact Pr.Ok.any (F := FF) c ⟨⟨chkO, none, dp, kp, q⟩, w.1, w.2, sm⟩
def s0 : Option Sc := (scene 0 0).bind Sc.sweep
def tb : BT Nat := eval% (s0.map fun s => BT.of kk s.D).getD .nil
theorem s0_pre : s0.any (fun s => s.pre) = true := by decide +kernel
theorem s0_nc : s0.all (fun s => tb.ok kk s.D) = true := by decide +kernel
/-- INSTANCE: all premises of found_end hold on a mined chain with two found presses, one bad place and two presses after a restore -/
theorem inst : ∃ s z, s0 = some s ∧ Prem s z := by
  obtain ⟨s, e, h⟩ := (Option.any_eq_true _ _).mp s0_pre
  obtain ⟨z, p⟩ := prem h ((Option.all_eq_true _ _).mp s0_nc s e)
  exact ⟨s, z, e, p⟩
/-- the honest members' side conditions -/
def Sc.mem (s : Sc) : Bool := s.js.any fun h => let R := h.2.fill o P0 KL 11
  h.1 == 11 && h.2.card o P0 KL 2 11 == s.x && R.fits 2 && R.label == lab && R.t == 2 && [(0, 11), (1, 12)].all fun y => R.lv[y.1]? == some (leafOf o KL y.2 lab) &&
    !s.bad.contains (myLeaf o KL y.2 lab).1 && s.Lf.all fun f => (myLeaf o KL f.1.sd lab).1 != (myLeaf o KL y.2 lab).1 || f.1.sd == y.2
theorem s0_mem : s0.all Sc.mem = true := by decide +kernel
/-- side conditions of policy, spend, found_ground, open_seal -/
def Sc.more (s : Sc) : Bool := s.js.any (fun h => h.1 == 12 && h.2.word o P0 KL 2 12 == some (s.x.avk o 2 11)) &&
  s.Z.any (fun z => (FF.sps z).any fun a => (a.note o P0).pk == (pakV o (s.x.avk o 2 11) s.x.vr 3).pk o P0) &&
  s.Lf.any (fun f => f.2 != [] && s.Z.any (·.b.toHd == f.1.q.hd)) &&
  s.js.any fun h => s.Z.any fun z => (opn o 2 xm (findKey o 12) z.b.toHd).any fun y => let A := z.b.As.getLastD (zero o)
    xm.post z.b.memo == sealOf o xm A y h.2.cs && y.lv.length == 3 && y.tags.length == 3 && h.2.cs[1]? == some (partOf o (findKey o 12) (nu o y.label)) &&
      tryAt o xm (findKey o 12) A (xm.post z.b.memo) 0 == none
theorem s0_more : s0.all Sc.more = true := by decide +kernel
attribute [local irreducible] mix myLeaf leafOf Jn.fill Jn.card opn findKey Finds
/-- by found_end: both honest seeds find the roster in one body; so restore applies -/
theorem inst_end {z} (p : Prem s z) (g : s.mem = true) : ∃ R : Jn Nat, ∃ y ∈ s.Z, y.t < z.t ∧ R.fits 2 = true ∧ R.t = 2 ∧
    Finds o P0 2 xm KL s.iss 11 y.b.toHd R 0 ∧ Finds o P0 2 xm KL s.iss 12 y.b.toHd R 1 := by
  obtain ⟨J, a, ⟨f, jc⟩, _, y, b, t, _, u⟩ := found_end p.c p.is (by decide) p.lg p.lf p.H p.h p.sc p.mz p.lt p.ho p.hc p.n0 p.n1 p.n2
  simp only [Sc.mem, any_eq_true, Bool.and_eq_true, beq_iff_eq, all_cons, all_nil, all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', and_true] at g
  obtain ⟨⟨_, J0⟩, m, ⟨⟨⟨⟨rfl, e⟩, f0⟩, lb⟩, tt⟩, g1, g2⟩ := g
  have bD : s.B ⊆ s.D := fun _ a => mem_append_left _ (mem_append_right _ a)
  simp only [Sc.B, append_subset, cons_subset] at bD
  have w := (append_subset.1 (show _ ⊆ s.D from fun _ a => bD.1.1.1.1.1.2 (mem_flatMap.2 ⟨_, m, a⟩))).2
  have sj := p.c.sameJ jc w f f0 (by have := congrArg (Card.avk o 2 11) ((join_ok P0_ok a).1.symm.trans e.symm); rwa [Jn.card, Jn.card, card_avk, card_avk] at this)
  have l1 : (J.fill o P0 KL 11).label = lab := (congrArg Jn.label sj).trans lb
  have l2 : (J.fill o P0 KL 11).lv = _ := congrArg Jn.lv sj
  simp only [l1, l2] at u
  exact ⟨_, y, b, t, f, (congrArg Jn.t sj).trans tt, (u 0 11 g1.1.1 bD.2.1 (fun q => by simp [q] at g1) fun f m e => (g1.2 f m).resolve_left (· e)).2,
    (u 1 12 g2.1.1 bD.2.2.1 (fun q => by simp [q] at g2) fun f m e => (g2.2 f m).resolve_left (· e)).2⟩
theorem inst_restore {z} (p : Prem s z) (g : s.mem = true) (msg) : ∃ R : Jn Nat, ∃ y ∈ s.Z, ∃ u, opn o 2 xm (findKey o 12) y.b.toHd = some u ∧
    allOk (Au.met (val o) ((R.op o P0 2 []).avk o 2) msg (rowsL o 3 2 u.t u.lv (o.H DomainTagNumber.hv [u.vr o]) (fun j => myLeaf o KL ([11, 12].getD j 0) u.label) [0, 1])) := by
  obtain ⟨R, y, m, _, f, t, a, b⟩ := inst_end p g
  obtain ⟨u, e, _, _, _, _, w, _⟩ := restore (r := 3) (sd := ([11, 12].getD · 0)) (s := [0, 1]) (by decide) (by decide) f (forall_mem_cons.2 ⟨a, forall_mem_cons.2 ⟨b, nofun⟩⟩)
    (by rw [t]; decide) (by decide) (by decide) msg 1 (by decide)
  exact ⟨R, y, m, u, e, w⟩
/-- The hypotheses of policy, spend and found_ground can be met. The first conjunct keeps only a weak consequence of policy and spend; the content is that the proof applies them. -/
theorem inst_more {z} (p : Prem s z) (g : s.more = true) : (∃ l : List Nat, (∀ d ∈ [11, 12], leafOf o KL d s.x.label ∈ l) ∧
      ∃ ps : List Nat, ps.Nodup ∧ 2 ≤ ps.length ∧ ∀ i ∈ ps, i < l.length) ∧ ∃ y ∈ s.Z, ∃ n, ∀ a ∈ FF.sps y, a.note o P0 = n := by
  simp only [Sc.more, any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at g
  obtain ⟨⟨⟨⟨⟨_, J⟩, mj, rfl, w⟩, y, my, a, ma, pk⟩, f, mf, ne, y', my', hd⟩, _⟩ := g
  have bD : s.B ⊆ s.D := fun _ a => mem_append_left _ (mem_append_right _ a)
  simp only [Sc.B, append_subset, cons_subset] at bD
  have jc := (append_subset.1 (show _ ⊆ s.D from fun _ a => bD.1.1.1.1.1.2 (mem_flatMap.2 ⟨_, mj, a⟩))).2
  have k : cardC o 2 11 s.x ⊆ s.D ∧ Small s.x := ⟨fun _ a => p.sc.1 (.tail _ (mem_append_left _ (mem_append_left _ a))), p.sc.2⟩
  obtain ⟨l, _, e, pc, _, _, t, _, _, lf⟩ := policy (hon := [12]) p.c p.is p.h k p.n0 fun _ => forall_mem_cons.2 ⟨⟨J, w, jc⟩, nofun⟩
  obtain ⟨_, w⟩ | ⟨mi, _⟩ := found_chain p.c p.is (by decide) p.lg p.lf p.H p.h p.sc p.mz p.lt p.ho p.hc
  · exact (p.n0 w).elim
  obtain ⟨ps, nd, le, al⟩ := spend p.c p.is p.lg p.lf (K := pakV o (s.x.avk o 2 11) s.x.vr 3) mi pc e.symm rfl (p.H.body y my).1 ma bD.2.2.2 pk
  obtain ⟨x, mx⟩ := exists_mem_of_ne_nil _ ne
  obtain ⟨n, _, all, _⟩ := found_ground p.c (p.lf f mf) mx (p.H.body y' my').1 hd.symm
  exact ⟨⟨l, lf, ps, nd, Nat.le_trans t le, fun i m => let ⟨_, _, q, _⟩ := al i m; (List.getElem?_eq_some_iff.1 q).1⟩, y', my', n, all⟩
theorem xm_law : Mask.Law o xm := ⟨fun a p => by show (a ^^^ p) ^^^ p = a; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero], fun _ _ => rfl⟩
end LedgerRules.Safe.SetupScenes
#print axioms LedgerRules.Safe.SetupScenes.inst
#print axioms LedgerRules.Safe.SetupScenes.inst_end
#print axioms LedgerRules.Safe.SetupScenes.s0_mem
#print axioms LedgerRules.Safe.SetupScenes.s0_more
#print axioms LedgerRules.Safe.SetupScenes.inst_restore
#print axioms LedgerRules.Safe.SetupScenes.inst_more
#print axioms LedgerRules.Safe.SetupScenes.xm_law
