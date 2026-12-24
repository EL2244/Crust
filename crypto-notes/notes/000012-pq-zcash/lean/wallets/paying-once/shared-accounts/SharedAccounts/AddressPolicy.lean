import SharedAccounts.RosterRestore
import LedgerRules.WholePressSolo
import LedgerRules.SigningDeviceActs
/-! The address policy with no host premise, spending with found presses in the log, what F does, and the tie to the recursive design's device. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d : Nat} {m : Mask W} {KL : W → W × W}
  {z : WB W} {iss : W → List (Card W)}
theorem card_same (c : Cx o P D) {sd x en en'} {J J' : Jn W} (a : join o P KL r d sd J = some (x, en)) (b : join o P KL r d sd J' = some (x, en'))
    : J.word o P KL d sd = some (x.avk o d sd) ∧ J'.word o P KL d sd = some (x.avk o d sd) := by
  have f : ∀ {J en}, join o P KL r d sd J = some (x, en) → J.word o P KL d sd = some (x.avk o d sd) := fun a => by
    obtain ⟨rfl, _, f, _⟩ := join_ok c.ok a; simp [Jn.word, f]
  exact ⟨f a, f b⟩
/-- With all hosts hostile. cmp: the user pressed Join on x only after each seed of hon drew the same word. An address shown lies on a policy
    with 2 <= t <= n distinct leaves, among them each honest member's. -/
theorem policy (c : Cx o P D) (is : ∀ sd, ∀ x ∈ iss sd, Iss o P D r d KL sd x) {sd x en j vf mk0 e pt pk X} {hon : List W}
    (h : shw o P Hs d sd x en j vf mk0 e pt = some (pk, X)) (k : cardC o d sd x ⊆ D ∧ Small x) (n0 : ¬ TagForged o d iss sd x)
    (cmp : x ∈ iss sd → ∀ s ∈ hon, ∃ J : Jn W, J.word o P KL d s = some (x.avk o d sd) ∧ jnC o P d (J.fill o P KL s) ⊆ D) :
    ∃ l : List W, pk = (pakV o (auL o d x.t l x.vr) x.vr j).pk o P ∧ x.avk o d sd = auL o d x.t l x.vr ∧ polL o d x.t l x.vr ⊆ D ∧ l.length = x.n ∧ l.Nodup ∧
      2 ≤ x.t.toNat ∧ x.t.toNat ≤ x.n ∧ x.n ≤ r ∧ ∀ s ∈ sd :: hon, leafOf o KL s x.label ∈ l := by
  simp only [shw, c.ok.on, Option.ite_none_right_eq_some, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨⟨⟨_, s⟩, _⟩, _⟩, rfl, _⟩ := h
  obtain ⟨mi, J, jj, jc⟩ := (joined c is k s).resolve_left n0
  have w := (card_same c jj jj).1
  have cm := cmp mi
  obtain ⟨e, _, jf, t2, tn, nr, nd⟩ := join_ok c.ok jj
  have f1 : (J.fill o P KL sd).t = J.t := by rw [fill_on c.ok]
  have f2 : (J.fill o P KL sd).lv.length = J.lv.length := by simp [fill_on c.ok]
  have g : ∀ s ∈ sd :: hon, leafOf o KL s (J.fill o P KL sd).label ∈ (J.fill o P KL sd).lv :=
    forall_mem_cons.2 ⟨mem_of_getElem? (same c w w jc jc).2.1, fun s ms => let ⟨_, a, b⟩ := cm s ms; mem_of_getElem? (same c w a jc b).2.2.1⟩
  rw [← f1] at t2 tn; rw [← f2] at tn nr; rw [e]
  exact ⟨_, rfl, rfl, (op_pol (jn_op jc).1).1, rfl, nd, t2, tn, nr, g⟩
/-- of t distinct places among n, all but n - h lie among any h distinct places -/
theorem honest_places {s hp : List Nat} {n} (a : s.Nodup) (b : hp.Nodup) (u : ∀ i ∈ s, i < n) (v : ∀ i ∈ hp, i < n) :
    s.length + hp.length ≤ n + (s.filter (· ∈ hp)).length := by
  have nd : (s.filter (fun i => !decide (i ∈ hp)) ++ hp).Nodup := nodup_append.2 ⟨a.filter _, b, fun x mx y my e => by simpa [e, my] using (mem_filter.1 mx).2⟩
  have := (subperm_of_subset nd fun x mx => mem_range.2 ((mem_append.1 mx).elim (fun q => u x (mem_filter.1 q).1) (v x))).length_le
  have e := length_eq_length_filter_add (l := s) (fun i => decide (i ∈ hp))
  simp only [length_append, length_range] at this; omega
/-- a found press on an unforged tag signs under a founding policy -/
theorem found_au (c : Cx o P D) (is : ∀ sd, ∀ x ∈ iss sd, Iss o P D r d KL sd x) {f : Fp W} {u : Op W} (k : f.calls F d KL u ⊆ D ∧ Small (u.card o KL d f.sd)) :
    TagForged o d iss f.sd (u.card o KL d f.sd) ∨ ∃ J, jnC o P d J ⊆ D ∧ (u.pak o P d f.b f.nk).au = (J.pak o P d).au := by
  simp only [Fp.calls, append_subset] at k
  refine (joined c is ⟨k.1.1.2, k.2⟩ rfl).imp_right fun ⟨_, J, j, jc⟩ => ⟨_, jc, ?_⟩
  have jx := (join_ok c.ok j).1
  have v := (c.two (k.1.1.1.2 (.head _)) ((jn_op jc).1 (.head _)) (congrArg Card.vr jx)).1
  have n : u.lv.length = (J.fill o P KL f.sd).lv.length := congrArg Card.n jx
  have t : root o DomainTagNumber.kn d u.lv = root o DomainTagNumber.kn d (J.fill o P KL f.sd).lv := congrArg Card.root jx
  simp only [Op.pak, Jn.pak, avkF_on c.ok, auL, n, t, v]; rfl
/-- With found presses in the log, a note of an issued card (single or shared) still moves only if t places are bad, forged a tag,
    or made an ORDINARY press on this bundle under this avk that showed the note. -/
theorem spend (c : Cx o P D) (is : ∀ sd, ∀ x ∈ iss sd, Iss o P D r d KL sd x) {bad Lg Lf} (lg : ∀ x ∈ Lg, x.1.Any o P D d x.2) (lf : ∀ x ∈ Lf, x.1.Ok F D d m KL x.2)
    {sd x t l v a} {K : PK W} (mx : x ∈ iss sd) (pc : polL o d t l v ⊆ D) (e : auL o d t l v = x.avk o d sd) (au : x.avk o d sd = K.au)
    (h : F.B (SgL o d (VerLists bad Lg Lf) D) D z) (s : a ∈ F.sps z) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) :
    ∃ ps : List Nat, ps.Nodup ∧ t.toNat ≤ ps.length ∧ ∀ i ∈ ps, ∃ ws, (DomainTagNumber.kl, ws) ∈ D ∧ l[i]? = some (o.H DomainTagNumber.kl ws) ∧ let key := ws.headD (zero o)
      (bad key ∨ (∃ p ∈ Lg, p.1.c.key = key ∧ p.1.c.avk o d p.1.sd = K.au ∧ p.1.q.hd = z.b.toHd ∧ a.note o P ∈ p.1.q.acts true ∧
          (Shown o (F.at' z.t) z p.1.q ∨ ShownF o (F.at' z.t) z p.1.q)) ∨
        ∃ f ∈ Lf, ∃ u, opn o d m (findKey o f.1.sd) f.1.q.hd = some u ∧ TagForged o d iss f.1.sd (u.card o KL d f.1.sd)) := by
  obtain ⟨_, sg, G⟩ := authorityKey c h s kc pk
  obtain ⟨ps, nd, le, al⟩ := sg t l v pc (e.trans au)
  refine ⟨ps, nd, le, fun i mi => ?_⟩
  obtain ⟨ws, w1, w2, w3⟩ := al i mi
  refine ⟨ws, w1, w2, w3.imp_right (Or.imp ?_ ?_)⟩
  · rintro ⟨p, mp, y⟩
    obtain ⟨_, t, q, ks, v⟩ := (lg p mp).2 _ y
    exact ⟨p, mp, (congrArg Prod.fst q).symm, G _ _ _ v t (congrArg Prod.snd q).symm⟩
  · rintro ⟨f, mf, y⟩
    obtain ⟨u, ou, _, q, t, _, ks, v⟩ := (lf f mf).dev c y
    refine ⟨f, mf, u, ou, (found_au c is ((lf f mf).2 u ou)).resolve_right fun ⟨J, jc, g⟩ => ?_⟩
    exact wall c (is _ x mx) jc (au.trans ((G _ _ _ (.inl v) t (congrArg Prod.snd q).symm).1.symm.trans g))
/-- all that F pays comes back to the account -/
theorem found_keeps (h : P.Ok) {sd chk idx q b nk ss} (g : KeepsBy o P chk idx) (e : pressFd o P KL d sd m chk q b nk = some ss) :
    ∃ y, opn o d m (findKey o sd) q.hd = some y ∧ ∀ n ∈ q.paid o P, ∃ j, n.pk = (pakV o (y.avk o d) (y.vr o) j).pk o P := by
  obtain ⟨y, a, _, _, _, ⟨_, _, _, _, ls, k, l, kp⟩, _⟩ := found_inv h e
  refine ⟨y, a, fun n mn => ?_⟩
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem mn
  obtain ⟨j, _, w⟩ := g _ _ _ _ k (_, ls[i]) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨getElem?_eq_getElem hi, getElem?_eq_getElem (l ▸ hi)⟩)) (kp _ (getElem_mem _))
  exact ⟨j, w⟩
/-- for the line: in a mined body with a found press the seed note is the only note spent, and it grounds every cell -/
theorem found_ground (c : Cx o P D) {Sg} {f : Fp W} {ss x} (k : f.Ok F D d m KL ss) (mx : x ∈ ss) (h : F.B Sg D z) (hd : f.q.hd = z.b.toHd) :
    ∃ n, f.q.acts true = [n] ∧ (∀ a ∈ F.sps z, a.note o P = n) ∧ ∀ j < z.c, ∃ t, (z.vw j).rho = o.H DomainTagNumber.r [t, n.cm o] := by
  obtain ⟨_, _, _, _, _, _, ks, v⟩ := k.dev c mx
  obtain ⟨⟨_, e⟩, _⟩ := k
  obtain ⟨_, _, _, l, _, ⟨lo, hi, co, _⟩, _⟩ := found_inv (F.ok f.t) e
  obtain ⟨n, en⟩ := length_eq_one_iff.1 l
  have c' := cx (F := F) c z.t
  have sh := c'.shown h (c'.dev c v) hd
  have all : ∀ a ∈ F.sps z, a.note o P = n := fun a ma => by
    obtain ⟨ma, s⟩ := mem_filter.1 ma
    obtain ⟨j, mj, p⟩ := h.ap ma
    have := sh.spend (mem_range'_1.2 ⟨by omega, by have := p.lt; rw [SReq.hi, hd] at hi; exact hi ▸ this⟩) mj s
    rw [en] at this; exact mem_singleton.1 this
  refine ⟨n, en, all, fun j hj => ?_⟩
  obtain ⟨t, g, _, e, mg⟩ := h.rho c' hj
  rcases mem_append.1 mg with mg | mg
  · obtain ⟨a, ma, rfl⟩ := mem_map.1 mg
    exact ⟨t, by rw [e, ← all a ma, note_cm (mem_filter.1 ma).2]; rfl⟩
  · rw [hd] at co; simp [WB.us, show z.b.coin = 0 from co] at mg
/-- every pool signature that the recursive design's table press gives is a press in the sense of the log -/
theorem table_press {T' : Table W} {sd R occ one sole ys gs x en ln own Q sec y} (h : T'.press o sd R occ one sole ys gs x en ln own Q sec = some y) :
    ∃ b ∈ T'.rows, ∃ B ∈ T'.dev, B.par.branch = Q.q.hd.branch ∧ ∃ chk dp kp, press o B.par b.d sd chk x en ln Q.q = some (dp, kp, y.1.2.1) := by
  obtain ⟨_, b, mb, _, u, w, _⟩ := Table.press_inv h
  obtain ⟨B, mB, e, p, _⟩ := DevicePress.pressK_F u
  have on := Table.dev_on B mB
  exact ⟨b, mb, B, mB, e, _, _, _, (pressN_inv _ _ _ _ _ on (pressL_inv _ _ _ _ _ (on _) (pressF_whole on p w)).1).1⟩
open LedgerRules.ChainCircuits.SingleDevice TransparentLane in
theorem one_press {net c occ seed} {o : Ops W4} {T' : Table W4} {KL act br a ps ls} (h : SingleDevice.release net o T' KL c occ seed act br a = some (.sigs ps ls)) :
    ps = [] ∨ ∃ k en ys q l, a = .press k en ys q l ∧ ∃ b ∈ T'.rows, ∃ B ∈ T'.dev, B.par.branch = q.hd.branch ∧
      ∃ chk ln dp kp, press o B.par b.d (acctSeed net seed) chk k en ln q = some (dp, kp, ps) := by
  obtain ⟨_, _, ⟨_, _, _, k, en, ys, q, l, _, _, e, _, p, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩⟩ := release_sigs h
  · obtain ⟨b, mb, B, mB, g, chk, dp, kp, w⟩ := table_press p
    exact .inr ⟨k, en, ys, q, l, e, b, mb, B, mB, g, chk, _, dp, kp, w⟩
  · exact .inl e
end LedgerRules.Safe
#print axioms LedgerRules.Safe.policy
#print axioms LedgerRules.Safe.honest_places
#print axioms LedgerRules.Safe.spend
#print axioms LedgerRules.Safe.found_keeps
#print axioms LedgerRules.Safe.found_ground
#print axioms LedgerRules.Safe.one_press
