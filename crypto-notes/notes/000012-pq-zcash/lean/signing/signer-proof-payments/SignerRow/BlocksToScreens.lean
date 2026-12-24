import SignerRow.TheftStep
import LedgerRules.DeviceSignerRows
/-! FROM BLOCKS TO SCREENS, for the device. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe Safe.Fam
variable {net : UInt64} {chid : W4} {o : Ops W4} {P : Par} {Hs : Hist} (d : Nat) (F : Fam o P Hs) (ch : List (Blk W4 × List (Mt W4))) {R : ChainCircuits.Reads W4} (N : List (HN W4 × Quo W4)) (I : List (Enr W4)) (L : List (Rel R))
/-- the devices' calls -/
def devU : List (Safe.Call W4) := finC o d I L ++ relC F.boxed d (Safe.bodies (ch.map (·.1))) (P.x ch.length + 2) N L ++ L.flatMap fun y => factC o (.s (y.F.q.hd.spub o P 0))
variable (ask : Rel R → W4 × W4 → Prop) (as : List (W4 × W4)) (Sh : W4 × W4 → (W4 → Prop) → Prop) (A : Table W4) (KL : Nat → W4 → W4 × W4) (al : Nat)
/-- L lists all permits, and ask y a says that y is a permit of the secret key a. Each mined permit did what its user approved. If a body shows the nullifier of an honest note, then max(1, t) seats have this property: if the seat's key is listed and unleaked, and signs mined messages only under permits (as in EndOne), then one of its permits was approved for this body, account and note. -/
def SeenU (ms : List (Nat × Nat × W4 × U)) : Prop := let J := P.x ch.length + 2; let Cr := Kept F.boxed A J ch ms
  (Screened o P Hs d Cr (fun _ => True) J ch N L ∧ More F.boxed A d KL al (fun _ => True) J ch N I L) ∧
  ∀ b ∈ Safe.bodies (ch.map (·.1)), ∀ x ∈ N, x.1.2.cm o ∈ leafs o ch → ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → MetL x.2 fun k => ∀ a ∈ as, o.H 201 (tkC a).2 = k.2 →
    Sh a (fun l => l ∈ (Safe.bodies (ch.map (·.1))).map (labU o P ·.toHd) → ∃ y ∈ L, y.r.1.2.1 ≠ [] ∧ ask y a ∧ itemS (val o) (y.F.q.hd.spub o P 0) = l) → ∃ y ∈ L, ask y a ∧ y.Pressed o P d Cr b x.1
variable {d F ch N I L ask as Sh A KL al}
theorem seenU {Row B D D2 ms s} (u : ∀ f y S, Row f y → Sh y S → S f) (la : Lawful o A) (ti : TiedBase F.boxed A d al) (ok : ∀ y ∈ L, y.Ok F.boxed A d ∧ Small y.c) (io : ∀ y ∈ I, y.Ok o A KL)
    (nt : ∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) (cs : ChainS o P Hs F.sch (ch.map (mb o)) s) (fr : Safe.Fresh ch) (k : devU d F ch N I L ++ (B ++ as.map tkC) ⊆ D)
    (w : WitClean F.boxed (ViaE o P (SwU o P d Row B ch D) D) ch D D2) : SeenU d F ch N I L ask as Sh A KL al ms := by
  simp only [devU, append_subset] at k
  have c : Cx o P D := w.elim fun _ w => w.1
  refine (dev_rows (wide := false) (Row := fun z k => factC o (.s z) ⊆ D ∧ (∃ b ∈ Safe.bodies (ch.map (·.1)), z = b.spub o P 0) ∧ OpU o Row B (itemS (val o) z) k) la ti ok io nt (append_subset.2 k.1.1) (by omega) cs fr
    (w.weak fun z ⟨_, _, _, _, x, _, ⟨e, f, y⟩, q⟩ p a b => MetL.imp (y p a b) fun _ v => ⟨x, ⟨f, e, v⟩, fun y _ a b v => q y a (by cases b; exact v)⟩)).imp_right fun h b mb x m l g mg e => ?_
  refine (hu_end c (fun y n => ⟨(ok y n).1, fun _ q => k.1.2 (mem_flatMap.2 ⟨y, n, q⟩)⟩) (fun _ _ => (·.1)) h b mb x m l g mg e).imp fun _ ⟨z, ⟨_, ⟨_, z1, z2⟩, a, y, i, j⟩, q⟩ a' n v t => ?_
  have := (c.nc.args (k.2.1 i) (k.2.2 (mem_map_of_mem n)) (j.trans v.symm)).2
  simp only [cons.injEq, and_true] at this
  exact have ⟨y, p, r, s, t⟩ := u _ _ _ ((Prod.ext this.1 this.2 : a = a') ▸ y) t (z2 ▸ mem_map_of_mem z1); ⟨y, p, s, q y p r t⟩
variable (net chid d F ch as Sh R) in
/-- for all device logs whose calls are in B: SeenU, or the finder of EndU breaks G or BLAKE3 -/
def EndS {β : Type} (B : List (Safe.Call W4)) (X : List (Nat × Fact W4 × Wit W4)) (G : β → W4) (enc : Safe.Call W4 → β) : Prop := ∀ A KL al N ms I (L : List (Rel R)) ask, Lawful o A → TiedBase F.boxed A d al →
  (∀ y ∈ L, y.Ok F.boxed A d ∧ Small y.c) → (∀ y ∈ I, y.Ok o A KL) → (∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) → devU d F ch N I L ⊆ B →
  OrBreak G enc o.H (zero o) (clear2 F ch) X (cu2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ (as.map tkC ++
    (Safe.bodies (ch.map (·.1))).map fun b => (DomainTagNumber.msg, [b.m o P, (val o).n2 0 (.ofNat b.As.length)])))) X (cu1 F) (SeenU d F ch N I L ask as Sh A KL al ms))
theorem _root_.LedgerRules.Safe.EndX.seen {Row B X β G enc s} (u : ∀ f y S, Row f y → Sh y S → S f) (cs : ChainS o P Hs F.sch (ch.map (mb o)) s) (fr : NC o.H (zero o) B → Safe.Fresh ch)
    (e : EndX (β := β) net chid d Row B F X ch ⟨[], []⟩ as Sh G enc) : EndS (R := R) net chid d F ch as Sh B X G enc := fun _ _ _ _ _ _ _ _ la ti ok io nt k => append_nil (as.map tkC) ▸ OrBreak.imp e (·.imp fun ⟨w, _⟩ =>
  have b : B ⊆ _ := fun _ m => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ m)))
  seenU u la ti ok io nt cs (fr (w.elim fun _ w => w.1.nc.mono b)) (append_subset.2 ⟨fun _ m => b (k m), append_subset.2 ⟨b, fun _ m => by simp only [mem_append, m, true_or, or_true]⟩⟩) w)
end LedgerRules.ChainCircuits.DevicePress
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows List
variable {Sh net chid pk Kp P a v0 Row ch s B D vs β Q us R k} (Rd : ChainCircuits.Reads W4)
/-- EndHU, read on the devices' logs: the same units -/
theorem EndHU.seen (u : ∀ f y S, Row f y → Sh y S → S f) (e : EndHU Sh net chid pk Kp P a v0 Row ch s B D vs (β := β) Q us R k) : let o := opsQuadK net chid pk Kp; let C := B ++ D.filter (ledgerTag ·.1)
    ∃ X, (∀ u ∈ X, ∃ q ∈ Q, ∃ x w rows, Got o (upP P (v0 q.1).par) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows })) ∧
      ∀ ks, (NC o.H (zero o) C → Fresh ch) → DevicePress.EndS (R := Rd) net chid a (famQ net chid pk Kp a k) ch ks Sh C X Kp fun c => lanesQuad pk c.1 c.2 :=
  e.2.imp fun _ => .imp_right fun y ks f => (y ⟨[], []⟩ ks ⟨nofun, nofun⟩ f).seen u e.1 f
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.EndHU.seen
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe Safe.Fam LedgerRules.RecursiveRows.RecursiveSoundness
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v : Nat → Safe.Dial} {R : ChainCircuits.Reads W4}
/-- the devices' calls carry the recursive design's tags, so EndS's premise can be met by B -/
theorem devU_tg (k : DialOk P v) (ch N I) (L : List (Rel R)) : Tg (devU a (famQ net chid pk Kp a k) ch N I L) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold cardC; tg, Tg_flat fun _ => by unfold SingleDevice.inC Safe.noteC cmC; tg⟩, Tg_app.2 ⟨Hon.tg (F := (famQ net chid pk Kp a k).boxed) (scQuad (a := a) k) _ _, Tg_flat fun _ =>
    Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩, Tg_app.2 ⟨Tg_flat fun _ => by tg, Tg_flat fun _ => by unfold cardC; tg⟩⟩⟩⟩, Tg_flat fun _ => factC_tg _⟩
/-- they do not move with R (B is fixed before R0) -/
theorem devU_R (r r' : Nat) (k : DialOk P fun t => { v t with R := r }) (k' : DialOk P fun t => { v t with R := r' }) (ch N I) (L : List (Rel R)) :
    devU a (famQ net chid pk Kp a k) ch N I L = devU a (famQ net chid pk Kp a k') ch N I L := rfl
theorem ok_R (r r' : Nat) (k : DialOk P fun t => { v t with R := r }) (k' : DialOk P fun t => { v t with R := r' }) (A) (y : Rel R) (h : y.Ok (famQ net chid pk Kp a k).boxed A a) : y.Ok (famQ net chid pk Kp a k').boxed A a :=
  ⟨h.pr, h.yes, h.rows, h.pi, h.rd, h.hm⟩
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.devU_tg
