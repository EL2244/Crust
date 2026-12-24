import RecursiveNode.BlockNodeCheck
import SignerRow.MixedWorldSteps
import SignerRow.DeviceUnforgeability
/-! THEFT: with the devices inside the slice's step, a shut member of a spent note has PRESSED, and a cell that a device rebuilt is mined only under a label that its shut keys were asked to sign. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {net : UInt64} {chid : W4} {o : Ops W4} {P : Par} {Hs : Hist} (d : Nat) (Row : W4 → W4 × W4 → Prop) (B : List (Call W4)) (F : Fam o P Hs) (X : List (Nat × Fact W4 × Wit W4)) (ch : List (Blk W4 × List (Mt W4))) (h : Hon W4) (as : List (W4 × W4))
  (Sh : W4 × W4 → (W4 → Prop) → Prop)
variable (o P Hs) in
/-- Sh y S: y is a shut ask, and each label that it was asked to sign has S. Under each shown nullifier max(1, t) places: a listed ask that is shut, and signs THIS label at a press only, has an agreeing run that lists the note -/
def Hon.SafeX (J : Nat) : Prop := Words o P Hs (fun _ => True) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
  (∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → MetE x.2 fun k => ∀ y ∈ as, o.H 201 (tkC y).2 = k →
    Sh y (fun l => l = labU o P b.toHd → ∃ r ∈ h.runs, r.1.2 = k ∧ r.2.2.tau = none ∧ itemS (val o) (cellQ o P r.2.2) = l) → ∃ r ∈ h.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∧
  ∀ r ∈ h.runs, ∀ p : Quo W4, polQ o d 1 p ⊆ B → p.au o d = r.2.2.tau.getD r.2.1 → ∀ l ∈ ch, ∀ y ∈ l.1.flatten, ∀ x ∈ cov o P r.2.2, x.A ∈ y.1.As → MetE p fun k => ∀ z ∈ as, o.H 201 (tkC z).2 = k → ∀ S, Sh z S → S (labU o P y.1.toHd)
variable {β : Type} (G : β → W4) (enc : Call W4 → β) (net chid)
/-- EndU with SafeX -/
def EndX : Prop := let J := P.x ch.length + 2
  let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ (h.calls d F J ++ (as.map tkC ++ h.runs.flatMap (fun r => factC o (.s (cellQ o P r.2.2))) ++
    (bodies (ch.map (·.1))).map fun b => (DomainTagNumber.msg, [b.m o P, (val o).n2 0 (.ofNat b.As.length)])))); let D := C ++ X.flatMap (cu1 F)
  OrBreak G enc o.H (zero o) (clear2 F ch) X (cu2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cu1 F)
    (WitClean F.boxed (ViaE o P (SwU o P d Row B ch D) D) ch D (clear2 F ch ++ X.flatMap (cu2 F)) ∧ h.SafeX o P Hs d B ch as Sh J))
variable {d Row B F X ch h as Sh G enc net chid}
theorem EndU.theft (u : ∀ f y S, Row f y → Sh y S → S f) (e : EndU net chid d Row B F X ch h as G enc) : EndX net chid d Row B F X ch h as Sh G enc := OrBreak.imp e (·.imp fun ⟨w, s⟩ => ⟨w, s.1,
  fun x m l b mb g mg v => (s.2.1 x m l b mb g mg v).imp fun _ ⟨⟨_, y, _, z⟩, p⟩ a i j t => p.resolve_right fun p => have ⟨q, q1, q2, q3, q4⟩ := u _ a _ (z a i j ▸ y) t rfl; p q q1 q2 q3 q4,
  fun r m p a b l i y j x n k => (s.2.2 r m p a b l i y j x n k).imp fun _ ⟨a, y, c, e⟩ z i j S t => by
    obtain ⟨_, w, -⟩ := w
    have := (w.nc.args (show tkC a ∈ _ by simp [c]) (show tkC z ∈ _ by simp only [mem_append, mem_map_of_mem i, true_or, or_true]) (e.trans j.symm)).2
    simp only [cons.injEq, and_true] at this
    exact u _ _ _ ((Prod.ext this.1 this.2 : a = z) ▸ y) t⟩)
end LedgerRules.Safe
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List Classical
open CompiledCircuits.BlakeRowVerifier hiding Par
open TowerProofs.SlotPrograms (lane)
/-- EndC with EndX -/
def EndHU (Sh : W4 × W4 → (W4 → Prop) → Prop) (net : UInt64) (chid pk : W4) (Kp : List U → W4) (P : Par) (a : Nat) (v0 : Nat → Dial) (Row : W4 → W4 × W4 → Prop) (ch : List (Blk W4 × List (Mt W4))) (s : St W4 (Win W4 × Ch W4)) (B D : Cs W4) (vs : List (View W4))
    {β : Type} (Q : List (Nat × Pack W4 × β)) (us : Nat × Pack W4 × β → List (Step W4)) (R : Nat) (k : DialOk P fun t => { v0 t with R := R }) : Prop :=
  let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let C := B ++ D.filter (ledgerTag ·.1)
  ChainS o P (({ v0 0 with R := R } : Dial).h P) F.sch (ch.map (Fam.mb o)) s ∧ ∃ X, (∀ u ∈ X, ∃ q ∈ Q, ∃ x w rows, Got o (upP P (v0 q.1).par) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows })) ∧
    ∀ (hon : Hon W4) ks, hon.Ok a F → (NC o.H (zero o) C → Fresh ch) → EndX net chid a Row C F X ch hon ks Sh Kp fun c => lanesQuad pk c.1 c.2
variable {ι : Type} (b : ι → Leaf.Dg × Leaf.Dg) (U : List (ι × TowerProofs.SqueezeOracle.Req)) (Z : List ι) (c : BlakeRowVerifier.Par) (net : UInt64) (chid : W4) (m : ℕ) (φ : ℕ → (ℕ × List TowerField.K) × ℕ) (G : ℕ) (D0 D1 : Finset TowerProofs.SqueezeOracle.Ent)
/-- y is the ask of a device that was not leaked, and all its requests have S -/
def Shut (y : W4 × W4) (S : W4 → Prop) : Prop := ∃ j ∉ Z, y = (decW (b j).1, decW (b j).2) ∧ ∀ q, (j, q) ∈ U → S q.f
def rdX (y : ℕ → TowerField.K) : (W4 × W4) × W4 := ((lane y 0 m, lane y 0 (m + 8)), lane y 32 m)
/-- a line on (f, u) that the attacker's calls D0 accept, and the (ask, al) that all calls D1 decode under its cap -/
def RecX (f u : W4) (z : (W4 × W4) × W4) : Prop := ∃ y, RecU c net chid m φ G D0 D1 f u y ∧ z = rdX m y
/-- THE GOOD EVENT of the slice: asks b, requests U, leaked devices Z -/
def GoodX : Prop := (∃ f, ∀ e ∈ D0, TowerProofs.SqueezeOracle.SQ.cell f e.1 = e.2) ∧ TowerProofs.SqueezeOracle.Good (fmB c net chid m ∘ φ) G (encW ·.f) (fun _ => askB m) b U Z D0 D1
variable {b U Z c net chid m φ G D0 D1}
variable (w : GoodX b U Z c net chid m φ G D0 D1)
include w
theorem shut (f y S) : RowU (RecX c net chid m φ G D0 D1) f y → Shut b U Z y S → S f := by
  rintro ⟨u, _, z, r, ⟨⟩⟩ ⟨j, n, e, q⟩
  exact by_contra fun s => (r.good w.2).2 j n (fun x i t => s ((show x.f = f from congrArg decW t) ▸ q x i)) (congrArg (fun x : W4 × W4 => (encW x.1, encW x.2)) e)
end LedgerRules.RecursiveRows.RecursiveSoundness
