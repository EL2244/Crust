import SharedAccounts.GateNamesCaps
import SharedAccounts.HostIssueSlots
/-! From the gate to the chain. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d tf : Nat} {m : Mask W} {KL : W → W × W} {E : W → Firm W}
  {tm : Branch W → Nat} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {z : WB W} {bad : W → Prop}
/-- one release of an honest device -/
structure GateRun (E : W → Firm W) where
  sd : W
  act : GateAct (E sd)
  br : U
  a : GateAsk (E sd)
  y : Rep (E sd)
def issOf (G : List (GateRun E)) (sd : W) : List (Card W) := (G.filter (·.sd == sd)).flatMap (·.y.tags.map (·.1))
variable (F D r d tf m KL tm) in
/-- released by the gate under one firmware family; calls listed; the card read carries no forged tag -/
def GateRun.Ok (iss : W → List (Card W)) (g : GateRun E) : Prop := gateRelease o (E g.sd) g.sd g.act g.br g.a = some g.y ∧ Listed F D d KL g.sd tm g.a ∧
  (Law o (E g.sd).O (E g.sd).T g.sd ∧ Rows F r d KL (E g.sd) tm ∧ (E g.sd).m = m ∧ (E g.sd).Hs = Hs ∧ (E g.sd).tf = tf) ∧
  (∀ x ∈ g.y.tags, x.1.single = true → cardC o d g.sd x.1 ⊆ D ∧ Small x.1 ∧ (DomainTagNumber.key, [x.1.seed o g.sd, o.num (4 : Nat), o.num (0 : Nat)]) ∈ D) ∧
  ∀ k ∈ gate_reads o d KL g.sd g.a, ¬ TagForged o d iss g.sd k.1
/-- each found press in the log is a release under an act 'found' -/
def Of (G : List (GateRun E)) (Lf : List (Fp W × List (W × W))) : Prop := ∀ f ∈ Lf, ∃ g ∈ G, g.sd = f.1.sd ∧ ∃ u, g.a = .found f.1.q f.1.b f.1.nk u
/-- each ordinary press in the log is a release, with signatures, on that request -/
def OfG (G : List (GateRun E)) (Lg : List (Pr W × List (W × W))) : Prop := ∀ p ∈ Lg, ∃ g ∈ G, g.sd = p.1.sd ∧ g.y.pool = p.2 ∧ p.2 ≠ [] ∧ ∃ a tx t, g.a = .base a tx t ∧ (E g.sd).O.req a = some p.1.q
theorem gate_logs (c : Cx o P D) {iss} : ∀ G : List (GateRun E), (∀ g ∈ G, g.Ok F D r d tf m KL tm iss) → ∃ (Lg : List (Pr W × List (W × W))) (Lf : List (Fp W × List (W × W))), (∀ x ∈ Lg, Pr.Any o P D d x.1 x.2 ∧ ¬ TagForged o d iss x.1.sd x.1.c) ∧
    (∀ x ∈ Lf, Fp.Ok F D d m KL x.1 x.2 ∧ ∀ u, opn o d m (findKey o x.1.sd) x.1.q.hd = some u → ¬ TagForged o d iss x.1.sd (u.card o KL d x.1.sd)) ∧ (Of G Lf ∧ OfG G Lg) ∧
    ∀ s, ((∃ x ∈ Lg, s ∈ x.2) ∨ ∃ x ∈ Lf, s ∈ x.2) ↔ ∃ g ∈ G, s ∈ g.y.pool
  | [], _ => ⟨[], [], nofun, nofun, ⟨nofun, nofun⟩, by simp⟩
  | g :: G, h => by
    obtain ⟨Lg, Lf, a, b, ⟨u, u0⟩, v⟩ := gate_logs c G fun _ m => h _ (.tail _ m)
    have u1 : OfG (g :: G) Lg := fun f m => let ⟨x, q, w⟩ := u0 f m; ⟨x, .tail _ q, w⟩
    have u' : Of (g :: G) Lf := fun f m => let ⟨x, q, w⟩ := u f m; ⟨x, .tail _ q, w⟩
    obtain ⟨h1, h2, ⟨h3, h4, rfl, _⟩, _, h6⟩ := h g (.head _)
    by_cases n : g.y.pool = []
    · exact ⟨Lg, Lf, a, b, ⟨u', u1⟩, fun s => by rw [v s]; simp [n]⟩
    obtain e | ⟨p, ⟨e, ⟨_, t⟩, t'⟩, k⟩ | ⟨f, ⟨e, y, t⟩, k⟩ := gate_sigs c h3 h4 h1 h2
    · exact (n e).elim
    · exact ⟨(p, g.y.pool) :: Lg, Lf, forall_mem_cons.2 ⟨⟨k, by show ¬ TagForged o d iss p.sd p.c; rw [e]; exact h6 _ t⟩, a⟩, b, ⟨u', forall_mem_cons.2 ⟨⟨g, .head _, e.symm, rfl, n, t'⟩, u1⟩⟩, fun s => by simp only [exists_mem_cons_iff, ← v s, or_assoc]⟩
    · refine ⟨Lg, (f, g.y.pool) :: Lf, a, forall_mem_cons.2 ⟨⟨k, fun x q => ?_⟩, b⟩, ⟨forall_mem_cons.2 ⟨⟨g, .head _, e.symm, y, t⟩, u'⟩, u1⟩,
        fun s => by simp only [exists_mem_cons_iff, ← v s, or_left_comm]⟩
      rw [e] at q ⊢; exact h6 (_, _) (by rw [t, gate_reads, q]; rfl)
variable {G : List (GateRun E)} (c : Cx o P D) (rl : r < 256) (ok : ∀ g ∈ G, g.Ok F D r d tf m KL tm (issOf G))
  (H : F.Ok (SgL o d (fun s => bad s.1 ∨ ∃ g ∈ G, s ∈ g.y.pool) D) D lv vs Z M)
include c rl ok H
/-- a chain whose signatures are under bad keys or left the gate is a World, on logs of the gate's own releases -/
theorem gate_world : ∃ Lg Lf, (Of G Lf ∧ OfG G Lg) ∧ World F D r d m KL lv vs Z M (issOf G) bad Lg Lf := by
  obtain ⟨Lg, Lf, a, b, u, v⟩ := gate_logs c G ok
  refine ⟨Lg, Lf, u, c, fun sd x q => ?_, rl, fun x q => (a x q).1, fun x q => (b x q).1, ?_, fun x q => (a x q).2, fun x q => (b x q).2⟩
  · obtain ⟨g, m0, q0⟩ := mem_flatMap.1 q; obtain ⟨mg, e⟩ := mem_filter.1 m0; obtain ⟨y, q1, rfl⟩ := mem_map.1 q0
    obtain rfl : g.sd = sd := by simpa using e
    obtain ⟨h1, h2, ⟨h3, h4, _⟩, h5, _⟩ := ok g mg
    exact (gate_tags c h3 h4 h1 h2 q1 (h5 y q1)).2
  · rwa [show VerLists bad Lg Lf = _ from funext fun s => propext (or_congr_right (v s))]
/-- THE END FROM THE GATE. Any hosts beside the members' devices. A group's address left a device; the payer's page showed its word; a mined cell passed the payer's host. -/
theorem gate_end {g} (mg : g ∈ G) {x en tx k p ct vf mk0 e pt pk fp pk' k' X' i L n} (ga : g.a = .shw x en tx k p ct vf mk0 e pt) (gy : g.y = .adr pk fp)
    (sc : shwC F d g.sd x vf mk0 e pt ⊆ D ∧ Small x) (pg : fp = fpS o P tf pk' k' X') (f1 : (tf, [pk, (val o).n k, (val o).climb DomainTagNumber.nd (Hs.Nf (val o) mk0 e) pt]) ∈ D)
    (f2 : (tf, [pk', (val o).n k', X']) ∈ D) (mz : z ∈ Z) (lt : i < z.c) (ho : hostOkPast o P X' (z.vw i).rt L k'.toNat n = true) (hc : hostC o P L k'.toNat n ⊆ D) :
    ∃ Lf, Of G Lf ∧ Paid F D r d m KL Z (issOf G) n bad Lf g.sd x pk' k' z := by
  obtain ⟨Lg, Lf, ⟨u, -⟩, w⟩ := gate_world c rl ok H
  obtain ⟨h1, _, ⟨_, h4, _, e1, e2⟩, _, h6⟩ := ok g mg
  rw [gy] at h1
  obtain ⟨_, _, _, _, _, q, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, q, s⟩ := gate_show h4 h1 <;> cases ga.symm.trans q
  rw [e1, e2] at s
  exact ⟨Lf, u, (slots w s (h6 (x, tx) (by rw [ga]; rfl)) sc pg f1 f2 mz lt ho hc).2⟩
/-- NO DATED STRINGS. A base ask on a group's card (Show of any kind, press, view) was answered: it had the tag (check 151). If ONE host climbs from the seed key's nullifier to the note root
    of n blocks of the chain (Ready, a true view), the card was joined and F lies below n, pressed by every honest member. -/
theorem gate_ready {g} (mg : g ∈ G) {a tx t x vf mk0 e n} {pt : List (Bool × W)} (ga : g.a = .base a tx t) (on : (E g.sd).off 151 = false) (ca : (E g.sd).O.card a = some x) (sg : x.1.single = false)
    (sc : shwC F d g.sd x.1 vf mk0 e pt ⊆ D ∧ Small x.1) (v : x.1.vr = o.H DomainTagNumber.vr [vf, mk0]) (l : pt.length = P.dI + P.dH)
    (rt : (val o).climb DomainTagNumber.nd (Hs.Nf (val o) mk0 e) pt = AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take n)) :
    x.2 = x.1.tag o d g.sd ∧ ∃ Lf, Of G Lf ∧ ∃ J en, join o P KL r d g.sd J = some (x.1, en) ∧ ∃ b, b.t < n ∧ End F D d m KL Z (issOf G) bad Lf (J.fill o P KL g.sd) b := by
  obtain ⟨Lg, Lf, ⟨u, -⟩, W'⟩ := gate_world c rl ok H
  obtain ⟨h1, _, ⟨_, h4, _⟩, _, h6⟩ := ok g mg
  rw [ga] at h1
  obtain ⟨_, _, _, _, _, _, _, ⟨⟩, _, _, _, _, q⟩ | ⟨_, q, _⟩ := rel_inv h1
  case inr => gate_simp q
  obtain ⟨_, _, b, mb, _, _, q⟩ := q x ca sg
  obtain ⟨sc, sm⟩ := sc
  simp only [shwC, cons_subset, append_subset] at sc
  obtain ⟨s1, ⟨s2, s3⟩, s4⟩ := sc
  obtain ⟨J, en, jj, _, y, _, yn, ye⟩ := ready W' ((joined c W'.is ⟨s2, sm⟩ sg).resolve_left (h6 (x.1, tx) (by rw [ga, gate_reads, ca]; rfl))).1 sg v s1 s3 s4 l ((climb_val ..).symm.trans rt)
  exact ⟨(h4 b mb).2.1 ▸ q on, Lf, u, J, en, jj, y, yn, ye⟩
/-- DATED ASKS (a group's mint or lane string). The word told was recomputed for (v, k', X'). If X' is the note root of a prefix of the chain (a true view), or a mined cell
    passed the payer's host on X', F lies below, pressed by every honest member. -/
theorem gate_dated {g} (mg : g ∈ G) {a tx t y w x v k' X'} (ga : g.a = .base a tx (some t)) (gy : g.y = .base y w) (on : (E g.sd).off 152 = false) (ca : (E g.sd).O.card a = some x) (sg : x.1.single = false)
    (da : (E g.sd).O.dated a = true) (sc : shwC F d g.sd x.1 t.vf t.mk0 t.e t.pt ⊆ D ∧ Small x.1) (pg : w = some (fpS o P tf v k' X'))
    (f1 : (tf, [(E g.sd).O.word y, (val o).n t.k, t.X o (E g.sd)]) ∈ D) (f2 : (tf, [v, (val o).n k', X']) ∈ D) {n} (ho : X' = AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take n) ∨
      ∃ z ∈ Z, z.t = n ∧ ∃ i < z.c, ∃ L j s, hostOk o P X' (z.vw i).rt L j s = true ∧ hostC o P L j s ⊆ D) :
    v = (E g.sd).O.word y ∧ ∃ Lf, Of G Lf ∧ ∃ J en, join o P KL r d g.sd J = some (x.1, en) ∧ ∃ b, b.t < n ∧ End F D d m KL Z (issOf G) bad Lf (J.fill o P KL g.sd) b := by
  obtain ⟨Lg, Lf, ⟨u, -⟩, W'⟩ := gate_world c rl ok H
  obtain ⟨h1, _, ⟨_, h4, _, e1, e2⟩, _, h6⟩ := ok g mg
  rw [ga, gy] at h1
  obtain ⟨_, _, _, _, _, _, _, ⟨⟩, ⟨⟩, _, _, _, q⟩ | ⟨_, q, _⟩ := rel_inv h1
  case inr => gate_simp q
  obtain ⟨_, _, b, mb, _, q, _⟩ := q x ca sg
  obtain ⟨_, ⟨⟩, k, q⟩ := q da on
  obtain ⟨p1, p2, _⟩ := h4 b mb
  simp only [Dt.ok, Bool.and_eq_true, beq_iff_eq, p1] at k
  have q : fpS o P tf v k' X' = fpS o P tf _ t.k _ := Option.some.inj (pg.symm.trans (q.trans (by rw [p1, e2]; rfl)))
  simp only [fpS, u_on c.ok.on] at q
  have q := (c.nc.args f2 f1 q).2
  simp only [cons.injEq, and_true, Dt.X, e1] at q
  obtain ⟨rfl, _, rfl⟩ := q
  obtain ⟨sc, sm⟩ := sc
  simp only [shwC, cons_subset, append_subset] at sc
  obtain ⟨s1, ⟨s2, s3⟩, s4⟩ := sc
  have mi := ((joined c W'.is ⟨s2, sm⟩ sg).resolve_left (h6 (x.1, tx) (by rw [ga, gate_reads, ca]; rfl))).1
  refine ⟨rfl, Lf, u, ?_⟩
  obtain e | ⟨z, mz, rfl, i, lt, L, j, s, ho, hc⟩ := ho
  · obtain ⟨J, en, jj, _, y, _, yn, ye⟩ := ready W' mi sg k.1 s1 s3 s4 k.2 ((climb_val ..).symm.trans e)
    exact ⟨J, en, jj, y, yn, ye⟩
  · obtain ⟨n, nl, _, _, rt, _⟩ := (W'.H.body z mz).2 i lt
    obtain ⟨q, ql, qc, qe, _⟩ := c.prefixRoot ho (let ⟨_, _, t⟩ := nf_tag (F.N 0) s3; c.nz t) k.2 s4 hc
    obtain ⟨J, en, jj, _, y, _, yn, ye⟩ := ready W' mi sg k.1 s1 s3 qc ql (qe.trans rt)
    exact ⟨J, en, jj, y, by omega, ye⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.gate_world
#print axioms LedgerRules.Safe.gate_end
#print axioms LedgerRules.Safe.gate_dated
#print axioms LedgerRules.Safe.gate_ready
