import SignerRow.BlocksToScreens
/-! THE JOIN TO THE DEVICE: EndS, with the requests of unleaked devices read off the device's releases. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe Safe.Fam LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.SingleDevice TransparentLane
theorem Permit.small {o : Ops W4} {P Hs} {F : Fam o P Hs} {A d nt} {c : Cf W4 Bytes} {KL occ seed T' t who act b a ls y} (h : Permit o F A d nt c KL occ seed T' t who act b a ls y) : Small y.c := by
  obtain ⟨-, -, M, L, g, l, -, rfl, -, r, -⟩ := h
  obtain ⟨_, r, -⟩ := Option.map_eq_some_iff.1 r; obtain ⟨b, u, -⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 r).1
  obtain ⟨u, v⟩ := Option.filter_eq_some_iff.1 u; obtain ⟨u, k⟩ := Option.filter_eq_some_iff.1 u; have m := mem_of_find?_eq_some u
  have a : b.alg < 256 := by simp only [Table.ok, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at k; exact (k.2.1.1.1.1 b m b m).1.1.2
  have e : algOf y.c = b.alg := by simpa [Ask.alg] using (Bool.and_eq_true_iff.1 v).1
  unfold algOf at e; split at e; exact ⟨by omega, by omega⟩; omega
variable {ρ ι : Type} (Hd : ι → SingleDevice.Act → Prop) (E : Box ρ) (nt : Prim) (c : Cf W4 Bytes) {o : Ops W4} {P : Par} {Hs : Hist} (F : Fam o P Hs) (A : Table W4) (d : Nat) (ks : ι → Leaf.Dg × Leaf.Dg)
def askOf (j : ι) : W4 × W4 := (decW (ks j).1, decW (ks j).2)
/-- a release of the device on an act that its holder meant (Hd); the request x = the words of its Sign call (release_U), y = its permit -/
def Left (x : ι × TowerProofs.SqueezeOracle.Req) (y : Rel (TransparentLane.reads c)) : Prop := ∃ KL occ seed T' t who dr act br k en ys q l z u r ls, (Hd x.1 act ∧ releaseE E nt o T' KL c occ seed dr act br (.hu k en ys q l z) = some (.hu u r ls)) ∧
  ∃ b ∈ T'.at? br, Permit o F A d nt c KL occ seed T' t who act b (.press k en ys q l) ls y ∧ let sd := k.seed o (acctSeed nt seed); x.2 = ⟨(E.stmU o b sd q z).2, E.alU o q z, encW z.nu⟩ ∧ E.ask sd = askOf ks x.1
variable {Hd E nt c F A d ks}
attribute [local irreducible] Box.alU Card.seed itemS releaseE encW decW hashT Box.tk
theorem Left.spec {x y} : Left Hd E nt c F A d ks x y → y.r.1.2.1 ≠ [] ∧ E.ask (y.c.seed o y.sd) = askOf ks x.1 ∧ itemS (val o) (y.F.q.hd.spub o P 0) = x.2.f := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, b, -, g, e1, e2⟩
  obtain ⟨_, _, _, _, _, ⟨⟩, _⟩ := g.2.2; have a := (Option.filter_eq_some_iff.1 g.1.2.2.1).1
  exact ⟨g.1.2.1, by rw [show y.sd = _ from congrArg (·.2.1) g.2.1]; exact e2, by rw [e1, Box.stmU, (g.1.1.rows _ (mem_of_find?_eq_some a) (by simpa using find?_some a)).1]; rfl⟩
/-- every release under a row of the table is one Sign call, and has its permit if its ask is device j's, for any payees that she means -/
theorem left_of {al KL occ seed T' t dr act br a u r ls j} {who : List (Mean W4)} (ti : TiedBase F A d al) (s : Table.rows T' ⊆ A.rows) (bt : (F.at' t).branch = br) (hm : ∀ m ∈ who, Mean.Z m ∈ all A.tab ∧ m.Z.s.has m.j = true) (v : Hd j act) (h : releaseE E nt o T' KL c occ seed dr act br a = some (.hu u r ls))
    : ∃ sd cid f al nu, r = E.signU dr sd cid (u, f) al nu ∧ (E.ask sd = askOf ks j → ∃ y : Rel _, (y.Ok F A d ∧ Safe.Small y.c ∧ y.who = who) ∧ Left Hd E nt c F A d ks (j, ⟨f, al, encW nu⟩) y) := by
  obtain ⟨_, _, _, _, _, _, rfl, b, hb, -, ⟨_, p⟩, ⟨⟩⟩ := release_U h
  exact ⟨_, _, _, _, _, rfl, fun e => (permit ti s bt hm hb p).imp fun _ g => ⟨⟨g.1.1, g.small, congrArg (·.2.2.1) g.2.1⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨v, h⟩, b, hb, g, rfl, e⟩⟩
variable (net : UInt64) (chid : W4) (d F ks) (ch : List (Blk W4 × List (Mt W4))) (as : List (W4 × W4)) (U : List (ι × TowerProofs.SqueezeOracle.Req)) (Z : List ι)
/-- L holds the permit of each request of an unleaked device on a mined label. Then screens hold, and under a shown honest nullifier max(1, t) places: an unleaked device with this tk RELEASED a row under a permit that was PRESSED for this body, account and note -/
def EndOne {β : Type} (B : List (Safe.Call W4)) (X : List (Nat × Fact W4 × Wit W4)) (G : β → W4) (enc : Safe.Call W4 → β) : Prop := ∀ Hd ρ (E : Box ρ) nt c A KL al N ms I (L : List (Rel (TransparentLane.reads c))), Lawful o A → TiedBase F.boxed A d al →
  (∀ y ∈ L, y.Ok F.boxed A d ∧ Small y.c) → (∀ y ∈ I, y.Ok o A KL) → (∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) → devU d F ch N I L ⊆ B → let bs := Safe.bodies (ch.map (·.1)); let J := P.x ch.length + 2; let Cr := Kept F.boxed A J ch ms
  (∀ x ∈ U, x.1 ∉ Z → x.2.f ∈ bs.map (labU o P ·.toHd) → ∃ y ∈ L, Left Hd E nt c F.boxed A d ks x y) →
  OrBreak G enc o.H (zero o) (clear2 F ch) X (cu2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ (as.map tkC ++
    bs.map fun b => (DomainTagNumber.msg, [b.m o P, (val o).n2 0 (.ofNat b.As.length)])))) X (cu1 F) ((Screened o P Hs d Cr (fun _ => True) J ch N L ∧ More F.boxed A d KL al (fun _ => True) J ch N I L) ∧
    ∀ b ∈ bs, ∀ x ∈ N, x.1.2.cm o ∈ leafs o ch → ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → MetL x.2 fun k => ∀ j ∉ Z, askOf ks j ∈ as → o.H 201 (tkC (askOf ks j)).2 = k.2 →
      ∃ y ∈ L, (∃ q ∈ U, q.1 ∉ Z ∧ askOf ks q.1 = askOf ks j ∧ Left Hd E nt c F.boxed A d ks q y) ∧ y.Pressed o P d Cr b x.1))
variable {net chid d F ks ch as U Z}
theorem EndS.one {β B X G enc} (e : ∀ Rd, EndS (β := β) (R := Rd) net chid d F ch as (Shut ks U Z) B X G enc) : EndOne F d ks net chid ch as U Z B X G enc := fun Hd _ E p c A KL al N ms I L la ti ok io nt k lg =>
  (e _ A KL al N ms I L (fun y a => ∃ q ∈ U, q.1 ∉ Z ∧ askOf ks q.1 = a ∧ Left Hd E p c F.boxed A d ks q y) la ti ok io nt k).imp (·.imp (.imp_right fun h b mb x m l g mg v => (h b mb x m l g mg v).imp fun _ w j n i u =>
    w _ i u ⟨j, n, rfl, fun q z t => (lg (j, q) z n t).imp fun _ => .imp_right fun s => s.spec.imp_right (.imp_left fun _ => ⟨_, z, n, rfl, s⟩)⟩))
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.EndS.one
#print axioms LedgerRules.ChainCircuits.DevicePress.left_of
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe Safe.Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {A : Table W} {KL : Nat → W → W × W} {al : Nat}
/-- the second components of an enrolled policy's quoted entries are distinct -/
theorem enr_nodup {e : Enr W} (k : e.Ok o A KL) : ((e.quo o KL al).ks.map (·.2)).Nodup := by
  obtain ⟨T0, sd, en, br, LZ, lz, a, c⟩ := e
  obtain ⟨-, h, -⟩ := k
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain i | Ro := a
  · simp [Enr.quo]
  · have h := (Option.ite_none_right_eq_some.1 (Option.ite_none_right_eq_some.1 h).2).2
    simp only [ChainCircuits.enrol, Roster.cks, b.on, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq, beq_iff_eq] at h
    exact h.1.2.1.2
omit [DecidableEq W] in
/-- places become keys -/
theorem met_keys {p : Quo W} {Q} (h : MetL p Q) (n : (p.ks.map (·.2)).Nodup) : ∃ l : List (W × W), (l.map (·.2)).Nodup ∧ l ≠ [] ∧ p.t.toNat ≤ l.length ∧ ∀ k ∈ l, k ∈ p.ks ∧ Q k := by
  obtain ⟨s, a, b, c, e⟩ := h
  choose f g using e
  refine ⟨s.attach.map fun i => f i.1 i.2, ?_, by simpa using b, by simpa using c, forall_mem_map.2 fun i _ => ⟨mem_of_getElem? (g _ i.2).1, (g _ i.2).2⟩⟩
  rw [map_map]
  refine (nodup_attach.2 a).map_on fun i _ j _ q => Subtype.ext ?_
  have u : (p.ks.map (·.2))[i.1]? = (p.ks.map (·.2))[j.1]? := by rw [getElem?_map, getElem?_map, (g _ i.2).1, (g _ j.2).1]; exact congrArg some q
  exact (getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 (g _ i.2).1).1) n).1 u
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.enr_nodup
#print axioms LedgerRules.ChainCircuits.DevicePress.met_keys
