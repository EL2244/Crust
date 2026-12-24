import SeedRecovery.BaselessTheorems
import SeedRecovery.NodeLink
/-! Under is discharged on the plain ledger (no extra leaf, no floor rule, no pin rule). -/
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} (D : List (Call W)) (ZB : List (List (WB W))) (au : W)
/-- cm of n climbs, in block t', to the root under some anchor k < z.c of a cell of the mined form; psi = H(H(tau, g), s), g a note on a handle of au -/
def Over (t i : Nat) (n : Note W) (t' : Nat) : Prop := ∃ z, AtZ ZB t i z ∧ ∃ k < z.c, ∃ p : Path W Bool, p.length = P.dI + P.dH ∧ AppendTrees.idx (p.drop P.dI) = t' ∧
  climbC o DomainTagNumber.nd (n.cm o) p ⊆ D ∧ AppendTrees.climb (nd o DomainTagNumber.nd) (n.cm o) p = (z.vw k).rt ∧ ∃ tau s bl y, ∃ g : Note W, g.pk = o.H DomainTagNumber.pk [o.H DomainTagNumber.ow [au, bl], y] ∧
    n.psi = o.H DomainTagNumber.pad [o.H DomainTagNumber.r [tau, g.cm o], s] ∧ [(DomainTagNumber.pad, [o.H DomainTagNumber.r [tau, g.cm o], s]), (DomainTagNumber.r, [tau, g.cm o]), (DomainTagNumber.pk, [o.H DomainTagNumber.ow [au, bl], y]), (DomainTagNumber.ow, [au, bl])] ++ noteC o g ⊆ D
variable {o P D ZB au} (c : Cx o P D)
include c
theorem under {lv vs M ex} (H : F.OkY Sg D lv vs ZB.flatten M ex) (L : Lay ZB) : Under o P D Sg (chOf ZB) au (Over o P D ZB au) := by
  rintro t i n _ ⟨z, a, k, lk, p, l, rfl, cl, e, tau, s, bl, w, g, pk, ps, cs⟩ nc
  simp only [noteC, cons_append, nil_append, cons_subset] at cs nc
  have zt : z.t = t := let ⟨_, u, v⟩ := a; L _ _ u _ (mem_of_getElem? v)
  have tc : Tag o D DomainTagNumber.cm (n.cm o) := ⟨_, nc.1, rfl⟩; have tp : Tag o D DomainTagNumber.pad n.psi := ⟨_, cs.1, ps⟩
  obtain ⟨h, lh, _, _, rt, _⟩ := (H.body z a.mem).2 k lk
  obtain ⟨ls, q, m⟩ := c.nc.climb2 cl (H.tree h) l (c.nz tc) (rt ▸ e)
  rw [getElem?_take, Option.ite_none_right_eq_some] at q
  obtain ⟨x, mx, e1, cx', _⟩ := H.made c q.2 m tc
  have e2 := (c.cm cx' nc.1 e1).2.1
  obtain ⟨y, my, yt, mx⟩ | mx := mx
  swap; · cases c.tag tp (e2 ▸ (H.mint _ mx).2.2.2)
  have hy := (H.body y my).1; have c' := cx (F := F) c y.t
  rcases mem_append.1 mx with mx | mx
  swap; · cases mem_singleton.1 mx; cases c.tag tp ((show y.A o _ = _ from e2) ▸ hy.AT c' (by have := (hy.cells c').1; omega))
  obtain ⟨a0, m0, rfl⟩ := mem_map.1 mx
  obtain ⟨m2, s0⟩ := mem_filter.1 m0; obtain ⟨j, _, p0⟩ := hy.ap m2
  obtain ⟨f0, f1, f2, f3⟩ := p0.out c' s0
  obtain ⟨i', ay⟩ := L.atZ my
  refine ⟨by omega, i', y.b, yt ▸ ay.at, mem_map.2 ⟨a0.g, hy.aps_pairs c' ▸ mem_map_of_mem m2, f0.trans e1⟩, ?_⟩
  obtain ⟨_, _, r1, r2, r3⟩ := hy.rho c' p0.lt
  cases (c.two r1 cs.2.1 (r2.symm.trans (c.two f2 cs.1 (f3.symm.trans (f1.trans (e2.trans ps)))).1)).2
  obtain ⟨x, mx, ex⟩ : ∃ a ∈ F.sps y, a.cm o (F.at' y.t) = g.cm o := (mem_append.1 r3).elim mem_map.1 fun m => by
    cases c.tag (⟨_, cs.2.2.2.2.1, rfl⟩ : Tag o D DomainTagNumber.cm (g.cm o)) ⟨_, (hy.us c' m).2⟩
  obtain ⟨mx, sp⟩ := mem_filter.1 mx; obtain ⟨_, _, px⟩ := hy.ap mx
  have en := congrArg Note.pk (c.note (c'.ap_note px.pos sp) (cons_subset.2 ⟨cs.2.2.2.2.1, cons_subset.2 cs.2.2.2.2.2⟩) ((note_cm sp).trans ex))
  have e3 := (c.two (px.pos (by simp [posC, sp])) cs.2.2.1 ((sp_eq c'.ok.on sp x.rho).1.symm.trans (en.trans pk))).1
  obtain ⟨b, mb, eb⟩ := hy.handle c' px; obtain ⟨_, ow, sg⟩ := hy.bind c' px.lt
  refine ⟨_, (c.two (ow b mb) cs.2.2.2.1 (eb.trans e3)).1 ▸ sg, fun au q r t s => ?_⟩
  obtain ⟨_, d, _⟩ := r.dev c'
  exact (c'.press_range hy d px.lt t s).1
/-- Fam.Ok, with the node's expiry and age tests, gives all ledger premises of found0 -/
theorem ledger_premises_nobase {lv vs M} (H : F.Ok Sg D lv vs ZB.flatten M) (L : Lay ZB) (tl : ∀ z ∈ ZB.flatten, z.b.till = 0 ∨ z.t ≤ z.b.till.toNat)
    (ag : ∀ z ∈ ZB.flatten, z.t / P.E ≤ z.b.x.toNat + 1) :
    Facts o P Hs D Sg (F.N 0).nfC (chOf ZB) (insOfZ F ZB) ∧ ∀ au, Under o P D Sg (chOf ZB) au (Over o P D ZB au) :=
  have Y : F.OkY Sg D lv vs _ M fun _ => [] := { H with leaf := fun i l e y m => (H.leaf i l e y m).imp_right .inl, extra := nofun, till := tl, age := ag }
  ⟨facts c Y L, fun _ => under c Y L⟩
omit c in
theorem mbX_nil {ch : List (Blk W × List (Mt W))} : mbX o (fun _ => []) ch = ch.map (mb o) := by induction ch <;> simp_all [mbX, mb]
/-- from blocks that the recursive design's node accepts, and witnesses lk -/
theorem end0 {ch s lk} (h : ChainS o P Hs F.sch (ch.map (mb o)) s) (cD : clearX F (fun _ => []) ch ⊆ D)
    (w : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Wd (F.Au r.length) (F.N r.length) Sg D (lk r.length) f)
    (fr : Fresh ch) (mi : ∀ m ∈ mints ch, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) :
    Facts o P Hs D Sg (F.N 0).nfC (blocks ch) (insOfZ F (mkZB F lk ch)) ∧ ∀ au, Under o P D Sg (blocks ch) au (Over o P D (mkZB F lk ch) au) := by
  obtain ⟨a, b, _, d⟩ := mkZB_eq (F := F) (lk := lk) (ch := ch)
  have Y := (linkX c (mbX_nil (o := o) ▸ h) cD nofun w fr.1 ⟨fr.2, mi⟩).toOkY
  rw [← a] at Y; rw [← b]; exact ⟨facts c Y d, fun _ => under c Y d⟩
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.ledger_premises_nobase
#print axioms LedgerRules.Safe.SeedWalletLaws.end0
