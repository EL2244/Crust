import LedgerRules.TheftOnBlake3
import SignerRow.DeviceJoin
import RecursiveNode.EvidenceCut
/-! FROM BLOCKS TO THE DEVICE WITH NO GoodX: EufUReg under the exact cut; a forgery is a named outcome. -/
set_option maxRecDepth 20000
set_option autoImplicit false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe Safe.Fam LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.SingleDevice TransparentLane
variable (net : UInt64) (chid : W4) {o : Ops W4} {P : Par} {Hs : Hist} (d : Nat) (F : Fam o P Hs) (ch : List (Blk W4 × List (Mt W4))) (Row : W4 → W4 × W4 → Prop) {β : Type} (B : List (Safe.Call W4)) (X : List (Nat × Fact W4 × Wit W4)) (G : β → W4) (enc : Safe.Call W4 → β)
/-- L: permits, among them that of each request of an unleaked device on a mined label. Screens hold; under a shown honest nullifier max(1, t) places have a record on the label f of THIS body under H_202(al, tk); every permit on f was PRESSED for this body,
    account and note; an unleaked device whose ask opens tk RELEASED on f under such a permit, or was never asked for f (a win of EUF) -/
def EndD : Prop := ∀ (ι : Type) Hd ρ (E : Box ρ) nt c A KL al N ms I (L : List (Rel (TransparentLane.reads c))) ks (U : List (ι × TowerProofs.SqueezeOracle.Req)) (Z : List ι), Lawful o A → TiedBase F.boxed A d al →
  (∀ y ∈ L, y.Ok F.boxed A d ∧ Small y.c) → (∀ y ∈ I, y.Ok o A KL) → (∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) → devU d F ch N I L ⊆ B →
  let bs := Safe.bodies (ch.map (·.1)); let fs := bs.map (labU o P ·.toHd); let J := P.x ch.length + 2; let Cr := Kept F.boxed A J ch ms; (∀ x ∈ U, x.1 ∉ Z → x.2.f ∈ fs → ∃ y ∈ L, Left Hd E nt c F.boxed A d ks x y) →
  OrBreak G enc o.H (zero o) (clear2 F ch) X (cu2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++
    bs.map fun b => (DomainTagNumber.msg, [b.m o P, (val o).n2 0 (.ofNat b.As.length)]))) X (cu1 F) ((Screened o P Hs d Cr (fun _ => True) J ch N L ∧ More F.boxed A d KL al (fun _ => True) J ch N I L) ∧
    ∀ b ∈ bs, ∀ x ∈ N, x.1.2.cm o ∈ leafs o ch → ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → let f := labU o P b.toHd; MetL x.2 fun k => OpJ o Row B f k.2 ∧
      (∀ y ∈ L, y.r.1.2.1 ≠ [] → itemS (val o) (y.F.q.hd.spub o P 0) = f → y.Pressed o P d Cr b x.1) ∧
      ∀ j ∉ Z, o.H 201 (tkC (askOf ks j)).2 = k.2 → (∃ q ∈ U, ∃ y ∈ L, (q.1 = j ∧ q.2.f = f) ∧ Left Hd E nt c F.boxed A d ks q y ∧ y.Pressed o P d Cr b x.1) ∨ ∀ q ∈ U, q.1 = j → q.2.f ≠ f))
variable {net chid d F ch Row B X G enc}
theorem _root_.LedgerRules.Safe.EndJ.dev {s} (cs : ChainS o P Hs F.sch (ch.map (mb o)) s) (fr : Safe.Fresh ch) (e : EndJ net chid d Row B F X ch ⟨[], []⟩ [] G enc) : EndD net chid d F ch Row B X G enc := by
  refine fun _ _ _ _ _ _ _ _ _ N ms _ L _ _ _ la ti ok io nt k lg => OrBreak.imp e (·.imp fun ⟨w, _⟩ => ?_)
  have c := w.elim fun _ w => w.1
  generalize eD : clear1 F ch ++ _ ++ X.flatMap (cu1 F) = D at w c
  replace k : _ ⊆ D := fun _ m => eD ▸ mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ (k m)))); simp only [devU, append_subset] at k
  have v := dev_words (ms := ms) (J := P.x ch.length + 2) la ti ok io nt (append_subset.2 k.1) (by omega) cs fr (w.weak (Sg' := SgQ o d 1 (fun _ => True) D) fun _ ⟨_, _, _, _, _, _, ⟨_, _, y⟩, _⟩ p a b => MetL.imp (y p a b) fun _ _ => trivial)
  have k1 := (append_subset.1 k.1.2).1
  have n := fun x m => append_subset.1 fun _ q => k1 (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  have rn : ∀ y ∈ L, Ran o P D (y.c.avk o d y.sd, y.F.q) ∧ y.F.q.cells ≠ [] := fun y m => by
    obtain ⟨_, _, _, _, s, e⟩ := ((ok y m).1.run c.ok.on).1
    exact ⟨e ▸ c.ran (N := F.N y.t) (cx c y.t) s fun _ q => k1 (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, e ▸ q⟩)), sign_some (F.ok _) s⟩
  obtain ⟨_, w⟩ := w
  have u := w.wordsE (J := P.x ch.length + 2) (Hn := N.map (·.1)) (Lg := L.map fun y => (y.c.avk o d y.sd, y.F.q)) (forall_mem_map.2 fun x m => by exact ⟨(nt x m).1, (n x m).1⟩) (forall_mem_map.2 rn) (by omega)
  refine ⟨v, fun b mb x m l g mg e => ?_⟩
  obtain ⟨_, p, ⟨⟨b', mb', rfl⟩, f, s⟩, q⟩ := u.2 _ (mem_map_of_mem m) l b mb g mg e
  cases inj_on_of_nodup_map u.1.replay mb' mb p
  have r : ∀ y ∈ L, y.r.1.2.1 ≠ [] → itemS (val o) (y.F.q.hd.spub o P 0) = labU o P b.toHd → y.Pressed o P d (Kept F.boxed _ (P.x ch.length + 2) ch ms) b x.1 := fun y a p t => by
    have z := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (ok y a).1.wh).1
    have g := (c.nc.args (k.2 (mem_flatMap.2 ⟨y, a, .head _⟩)) (f (.head _)) t).2; simp only [cons.injEq, and_true] at g
    have := q _ (mem_map_of_mem a) (((ok y a).1.run c.ok.on).2 _ (head_mem p)).1 (by
      show y.F.q.hd.spub o P y.F.q.lo = _; rw [z]; exact (SPub.mk.injEq ..).mpr ⟨g.1, c.num.n g.2.2.1, g.2.1, g.2.2.2⟩)
    have did := ((v.1 b mb).1 y a (by rw [show y.F.q.hd = _ from this.2.1.hd])).1.1
    exact ⟨did, did.1.1.symm.trans this.1, this.2.2⟩
  exact MetL.imp (s _ (n x m).2 (nt x m).2) fun _ y => ⟨y, r, fun j n _ => Classical.or_iff_not_imp_left.2 fun no a u v t => have ⟨y, i, s⟩ := lg a u (v ▸ n) (t ▸ mem_map_of_mem mb); no ⟨a, u, y, i, ⟨v, t⟩, s, r y i s.spec.1 (s.spec.2.2.trans t)⟩⟩
end LedgerRules.ChainCircuits.DevicePress
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
/-- EufUReg at the records br with cutU; the same V units give EndJ (runs) and EndD (permits, releases), whose TiedBase holds at the table A -/
def OneUReg {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (Z : ℕ → Fs) (ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (g : ℕ → Rgy) (br : ℕ → Branch W4) (A : Table W4) (L : Lim) : Prop :=
    let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12
    ∀ G : Lg, AllK c.chid G → ∃ tb : ℕ → ℕ → Asg → ℕ → ℕ → UInt64,
    ∀ ln v0 sub must, let n := cfBr (primL ln v0) sub must fun t => (cs (t - 1)).branch
    ∀ st Vf xs ch s, let cut := cutU st; AcceptedUR I.o c.P (H0 cs) (schC cs) (fun _ => L) (laneNet (primL ln v0) I.o n) (fun _ => cidH) cut g Vf br xs ch s → ∀ (Ds : Cs W4) (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let W := fun q : ℕ × Pack W4 × LedgerRules.Bytes => rdL (Z q.1) (ct q.1) (X q); let ob := fun q => PaymentCircuits.pool (cs q.1) (Z q.1) I (W q); let sp := fun q => (ob q).flatMap (·.2.2); let rc := Q.flatMap fun q => rcs (Z q.1) (W q)
    let ev := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (cut q.2.1.length q.2.2).2; let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => [[(trE I.o (wsU I.o cidH (stmU I.o (F.at' q.1) cut q.2))).1]]
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun q => LedgerRules.RecursiveRows.RecursiveSoundness.ownU I.o (F.at' q.1) cidH cut q.2 ++ (sp q).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun q => cal (cs q.1) (Z q.1) I (tb q.1) (W q)) ++ Ds)); let E := CachedHistory.rt I.x.o (cE c 9) D
    (∀ a ∈ Ds, domD a) → (∀ q ∈ Q, TreeJ (cs q.1) (Z q.1) (X q) G (digest I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) ∧ ∀ w, (3, w) ∈ W q → Svc (cs q.1) (Z q.1).e I E w) →
    (∀ q ∈ Q, PaymentCircuits.Dec (cs q.1) (Z q.1) (tb q.1) (W q) G) ∧ (∀ q ∈ Q, ∀ x ∈ rcs (Z q.1) (W q), rrU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 (logR ((X q).flatMap fun x => ptsW (cap x.1) x.2)) ∅ x.1 x.2 = true) ∧
    ∀ Sh Bx, Sm Bx → let lz := (xs.map (·.2.1)).map fun x => (cutG x).1; let BL := laneB I.o n Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) ((Fresh ch ∧ LaneSafe I.o c.P n (n.lim BL) Sh lz ch s.2.1) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ q ∈ Q, LostC (cs q.1) (Z q.1) (W q)) ∨ (∃ q ∈ Q, LostP c.nt c.chid ((g q.1).n, hdr I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) (ob q)) ∨ ∀ B, Tg B → ∃ R0, ∀ R ≥ R0,
        let FR := famQ (v := fun t => { (cs t).dial with R := R }) c.nt c.chid c.chid QuadByteHash.p12 c.d ⟨(dials h).base, (dials h).each⟩; let C := B ++ D.filter (ledgerTag ·.1); let en := fun a : LedgerRules.Safe.Call W4 => lanesQuad c.chid a.1 a.2
        DevicePress.TiedBase FR.boxed A c.d 1 ∧ ∃ V, (∀ u ∈ V, ∃ q ∈ Q, ∃ x w rows, RecursiveSoundness.Got I.o (F.at' q.1) (cs q.1).dQuad (cs q.1).m vs ((sp q).flatMap (·.base)) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows })) ∧
        let Row := fun f (y : W4 × W4) => (f, y.1) ∈ rc; (∀ hon : Hon W4, hon.Ok c.d FR → EndJ c.nt c.chid c.d Row C FR V ch hon [] QuadByteHash.p12 en) ∧ DevicePress.EndD c.nt c.chid c.d FR ch Row C V QuadByteHash.p12 en))
end CompiledCircuits.PaymentCircuits
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.PaymentCircuits
attribute [local irreducible] EndJ DevicePress.EndD DevicePress.TiedBase OrBreak LostP LostC KeyHit TreeJ Svc PaymentCircuits.Dec BlakeRowVerifier.rrU AllK rowU uRows rowsOk tabOk BlakeRowVerifier.cidH in
theorem uRows_one {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l ex m cap cbLn L z ct} (o : uRows b l ex m cap cbLn L z ct = true) : let p := fun t => (rw b l (idx l t)).pin
    ∃ k : tabOk b l = true, OneUReg (tab_el k) (z ∘ p) (ct ∘ p) (rgU ∘ p) (brAt b l ex) (tableOf b l ex m cap) L := by
  obtain ⟨k, e⟩ := uRows_euf o; unfold EufUReg at e; refine ⟨k, ?_⟩; unfold OneUReg
  refine fun G a => (e G a).imp fun tb e ln v0 sub must st Vf xs ch s u Ds X wd tr => ?_
  obtain ⟨e1, e2, e⟩ := e ln v0 sub must _ _ Vf xs ch s u Ds X wd tr
  exact ⟨e1, e2, fun Sh Bx sx => (e Sh Bx sx).imp fun ⟨v, e⟩ => ⟨v, OrBreak.imp e (.imp_right (.imp_right fun e B tg => (e B tg).imp fun _ e R i => ⟨tiedU (uRows_ok o).1.1 fun t => (next_el (tab_el k) t).2.2.1,
    (e R i).2.imp fun _ w => ⟨w.1, fun n q => w.2 n [] q fun _ => v.1, (w.2 ⟨[], []⟩ [] ⟨nofun, nofun⟩ fun _ => v.1).dev (e R i).1 v.1⟩⟩))⟩⟩
#print axioms uRows_one
end CompiledCircuits.Cfg
