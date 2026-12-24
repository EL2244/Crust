import LedgerRules.ParamSchedule
import LedgerRules.SafeAuth
import LedgerRules.SafeChain
/-! Descent on the recursive design: the maker of a spent note lies in a lower block and was signed under the ground's avk.
    Witnessed chains under any schedule, with mints; up to a collision or a preimage of 0 among the listed calls D. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.NoteDescent
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
  {z r : WB W} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} (c : Cx o P D)
/-- some cell of y was let pass under au, on the message of y's txid and that cell's range -/
def Signed (F : Fam o P Hs) (Sg : W × W → Prop) (au : W) (y : WB W) : Prop :=
  ∃ k < y.c, Sg (au, (y.sw k).msg (val o) (F.at' y.t) (y.b.spub o (F.at' y.t) k))
include c
/-- a body whose root is the cm of a note under K spends that note and is signed under K.au -/
theorem ground {y} (h : F.B Sg D y) {n : Note W} {K : PK W} (nc : noteC o n ⊆ D) (kc : keyC o K ⊆ D) (pk : n.pk = K.pk o P)
    (g : n.cm o ∈ F.sig.roots y) : n ∈ (F.mv y).ins ∧ Signed F Sg K.au y := by
  rcases mem_append.1 g with g | g
  · obtain ⟨b, mb, e⟩ := mem_map.1 g
    obtain ⟨ma, s⟩ := mem_filter.1 mb
    obtain ⟨k, mk, p⟩ := h.ap ma
    have en : b.note o (F.at' y.t) = n := c.note ((cx c y.t).ap_note p.pos s) nc ((note_cm s).trans e)
    have au := (cx c y.t).owner h p.lt mk s kc (en ▸ pk)
    exact ⟨mem_map.2 ⟨b, mb, en⟩, k, p.lt, au ▸ (h.s k p.lt).2.2⟩
  · have t : Tag o D DomainTagNumber.cm (n.cm o) := ⟨_, nc (.head _), rfl⟩
    cases c.tag ⟨_, (h.us (cx c _) g).2⟩ t
variable (H : F.Ok Sg D lv vs Z M) (h : F.B Sg D z) (an : Anch o P Hs lv vs z) {a : AP W} (m : a ∈ F.sps z)
include H h an m
/-- a spent note whose psi is a pad or a descriptor was made by a body of a lower block -/
theorem maker {t} (tg : Tag o D t a.p.f) (ne : t ≠ DomainTagNumber.mt) : ∃ y ∈ Z, y.t < z.t ∧ ∃ x ∈ F.mks y, x.cm o = a.cm o P ∧ x.psi = a.p.f := by
  obtain ⟨i, l, x, ⟨y, my, rfl, mx⟩ | mx, e, _, _, ps, _⟩ := H.birth c h an m
  · exact ⟨y, my, l, x, mx, e, ps⟩
  · exact (ne (c.tag tg (ps ▸ (H.mint _ mx).2.2.2))).elim
/-- descent by an output -/
theorem desc_out {τ s} {n : Note W} {K : PK W} (nc : noteC o n ⊆ D) (kc : keyC o K ⊆ D) (pk : n.pk = K.pk o P)
    (rD : (DomainTagNumber.r, [τ, n.cm o]) ∈ D) (pD : (DomainTagNumber.pad, [o.H DomainTagNumber.r [τ, n.cm o], s]) ∈ D) (ps : a.p.f = o.H DomainTagNumber.pad [o.H DomainTagNumber.r [τ, n.cm o], s]) :
    ∃ y ∈ Z, y.t < z.t ∧ (a.cm o P, a.p.f) ∈ y.b.pairs ∧ n ∈ (F.mv y).ins ∧ Signed F Sg K.au y := by
  obtain ⟨y, my, l, x, mx, e, q⟩ := maker c H h an m (t := DomainTagNumber.pad) ⟨_, pD, ps⟩ (by decide)
  have hy := (H.body y my).1
  refine ⟨y, my, l, ?_, ?_⟩
  · rcases mem_append.1 mx with mx | mx
    · obtain ⟨b, mb, rfl⟩ := mem_map.1 mx
      obtain ⟨mb, sb⟩ := mem_filter.1 mb
      obtain ⟨k, _, p⟩ := hy.ap mb
      obtain ⟨e0, e1, _⟩ := p.out (cx c _) sb
      have : b.g = (a.cm o P, a.p.f) := Prod.ext (e0.trans e) (e1.trans q)
      exact this ▸ hy.aps_pairs (cx c _) ▸ mem_map_of_mem mb
    · cases mem_singleton.1 mx
      have := (hy.cells (cx c _)).1
      cases c.tag (hy.AT (cx c _) (k := y.c - 1) (by omega)) ⟨_, pD, q.trans ps⟩
  · obtain ⟨_, _, _, _, k, lk, u | ⟨s', u, v⟩⟩ := hy.made (cx c _) mx
    · cases c.tag (hy.AT (cx c _) lk) ⟨_, pD, u.symm.trans (q.trans ps)⟩
    · obtain ⟨t, g, d, w, gr⟩ := hy.rho (cx c _) lk
      cases (c.two d rD (w.symm.trans (c.two u pD (v.symm.trans (q.trans ps))).1)).2
      exact ground c hy nc kc pk gr
/-- descent by a fee note, at any fee -/
theorem desc_fee (tg : Tag o D DomainTagNumber.A a.p.f) : ∃ y ∈ Z, y.t < z.t ∧ y.A o (y.c - 1) = a.p.f ∧ y.b.cmF = a.cm o P := by
  obtain ⟨y, my, l, x, mx, e, q⟩ := maker c H h an m tg (by decide)
  have hy := (H.body y my).1
  rcases mem_append.1 mx with mx | mx
  · obtain ⟨b, mb, rfl⟩ := mem_map.1 mx
    obtain ⟨mb, sb⟩ := mem_filter.1 mb
    obtain ⟨k, _, p⟩ := hy.ap mb
    obtain ⟨_, e1, e2, e3⟩ := p.out (cx c _) sb
    cases c.tag tg ⟨_, e2, q.symm.trans (e1.symm.trans e3)⟩
  · cases mem_singleton.1 mx
    exact ⟨y, my, l, q, (hy.chg (cx c _)).1.trans e⟩
/-- r: any witnessed form of a plan with no lane id whose inputs open under au. z spends an output or fee note of r (same psi).
    fresh: a body signed under au that makes a note with this psi has r's txid. -/
theorem kid_on (hr : F.B Sg D r) {x au} (mx : x ∈ F.mks r) (ps : a.p.f = x.psi) (nl : r.b.coin = 0)
    (own : ∀ b ∈ F.sps r, ∃ K : PK W, keyC o K ⊆ D ∧ K.au = au ∧ (b.note o (F.at' r.t)).pk = K.pk o P)
    (fresh : ∀ y ∈ Z, Signed F Sg au y → (∃ x' ∈ F.mks y, x'.psi = x.psi) → y.b.m o P = r.b.m o P) :
    ∃ y ∈ Z, y.t < z.t ∧ y.b.m o P = r.b.m o P := by
  have tg : ∃ t, Tag o D t a.p.f ∧ t ≠ DomainTagNumber.mt := by
    obtain ⟨_, _, _, _, k, lk, u | ⟨s, u, v⟩⟩ := hr.made (cx c _) mx
    · exact ⟨DomainTagNumber.A, ps ▸ u ▸ hr.AT (cx c _) lk, by decide⟩
    · exact ⟨DomainTagNumber.pad, ⟨_, u, ps.trans v⟩, by decide⟩
  obtain ⟨t, tg, ne⟩ := tg
  obtain ⟨y, my, l, x', mx', _, q⟩ := maker c H h an m tg ne
  obtain ⟨g, gr, gy⟩ := share c hr (H.body y my).1 mx mx' (ps.symm.trans q.symm)
  rcases mem_append.1 gr with gr | gr
  · obtain ⟨b, mb, rfl⟩ := mem_map.1 gr
    obtain ⟨K, kc, rfl, pk⟩ := own b mb
    obtain ⟨ma, s⟩ := mem_filter.1 mb
    obtain ⟨k, _, p⟩ := hr.ap ma
    exact ⟨y, my, l, fresh y my (ground c (H.body y my).1 ((cx c r.t).ap_note p.pos s) kc pk (by rw [note_cm s]; exact gy)).2 ⟨x', mx', q.trans ps⟩⟩
  · exact ((hr.us (cx c _) gr).1 nl).elim
/-- a lane ground: r has no shielded input and makes a note with this psi. Then r has a lane id, and the maker of the spent note uses the same one (its authority is the lane's) -/
theorem desc_lane (hr : F.B Sg D r) {x} (mx : x ∈ F.mks r) (ps : a.p.f = x.psi) (ns : F.sps r = []) :
    ∃ y ∈ Z, y.t < z.t ∧ (∃ x' ∈ F.mks y, x'.cm o = a.cm o P ∧ x'.psi = a.p.f) ∧ r.b.coin ≠ 0 ∧ r.b.coin = y.b.coin := by
  have tg : ∃ t, Tag o D t a.p.f ∧ t ≠ DomainTagNumber.mt := by
    obtain ⟨_, _, _, _, k, lk, u | ⟨s, u, v⟩⟩ := hr.made (cx c _) mx
    · exact ⟨DomainTagNumber.A, ps ▸ u ▸ hr.AT (cx c _) lk, by decide⟩
    · exact ⟨DomainTagNumber.pad, ⟨_, u, ps.trans v⟩, by decide⟩
  obtain ⟨t, tg, ne⟩ := tg
  obtain ⟨y, my, l, x', mx', e, q⟩ := maker c H h an m tg ne
  have hy := (H.body y my).1
  obtain ⟨g, gr, gy⟩ := share c hr hy mx mx' (ps.symm.trans q.symm)
  rcases mem_append.1 gr with gr | gr
  · obtain ⟨b, mb, _⟩ := mem_map.1 gr; exact absurd (ns ▸ mb : b ∈ []) not_mem_nil
  · rcases mem_append.1 gy with gy | gy
    · obtain ⟨b, mb, e⟩ := mem_map.1 gy; exact (ucm c hr hy gr mb e.symm).elim
    · exact ⟨y, my, l, ⟨x', mx', e, q⟩, (hr.us (cx c _) gr).1, coin c hr hy gr gy⟩
#print axioms maker
#print axioms desc_lane
#print axioms desc_out
#print axioms desc_fee
#print axioms kid_on
end LedgerRules.NoteDescent
