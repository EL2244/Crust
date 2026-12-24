import TowerProofs.ShortTower
import TowerProofs.LeafStepHalfWeight
/-! The ladder for games. A game reads the evidence for items through a predicate and is monotone in it; each step keeps the same play and only replaces evidence. -/
open Classical
namespace TowerProofs.SliceQuantum.TShort
open TowerProofs.BlakeCipher Leaf Bt Nt
/-- e.g. 'the chain s passes the native rules and breaks supply' -/
def Game := {g : (Dg → Prop) → Prop // ∀ a b : Dg → Prop, (∀ y, a y → b y) → g a → g b}
variable (t : TShort)
def Down2 (D : LgShort) : Prop := ∀ L U, ∃ L' V, (L'.length ≤ (U.map fun x => 2 ^ ((t.F x.i).gg + 3)).sum ∧ ∀ y ∈ L', ∃ x ∈ U, ∃ f W J, t.DecShort D x f W ∧ y = (t.slot x.i x.L J, f J)) ∧
  (V.length ≤ (U.map fun x => 2 ^ (t.F x.i).gg).sum ∧ ∀ v ∈ V, ∃ x ∈ U, ∃ f W J, t.DecShort D x f W ∧ v = (x.i, W J, t.run x.i x.L J)) ∧ ∀ g : Game, g.1 (t.EvPass (GSeal.prim (· ∈ D)) L U) → g.1 (t.EvClient RealB (L ++ L') V)
def Down1 (D : t.Lg) : Prop := ∀ L V, ∃ L', L'.length ≤ (V.map fun v => t.bs v.1).sum ∧ (∀ y ∈ L', ∃ v ∈ V, ∃ f J, t.Dec D (t.gf v.1).ch f ∧ y = (item v.2.2 J, f J)) ∧ ∀ g : Game, g.1 (t.EvClient (prim t.π (· ∈ D)) L V) → g.1 (t.EvBase RealK (L ++ L'))
variable {t} (h : t.Ok)
def Down0 (D : t.toLf.Lg) : Prop := ∀ L : Lv0, ∃ W : List (ℕ → TowerField.K), W.length ≤ L.length ∧ (∀ w ∈ W, Lf.Dec h.1.1 D w) ∧ ∀ g : Game, g.1 (t.EvBase (FamilyFormats.prim t.κ (· ∈ D)) L) → g.1 fun y => ∃ w ∈ W, t.Cell y w
theorem downList {D} (k : Lf.Know h.1.1 D) : Down0 h D := fun L => (Lf.list _ k L).imp fun _ a => ⟨a.1, a.2.1, fun g => g.2 _ _ fun _ ⟨_, m, r⟩ => a.2.2 _ m r⟩
omit h
theorem downRed {D} (k : t.KnowB D) : t.Down1 D := fun L V => (red1 k L V).imp fun _ a => ⟨a.1, a.2.1, fun g => g.2 _ _ a.2.2⟩
theorem down2_of_know {D} (k : t.KnowShort D) : t.Down2 D := fun L U => (red2 k L U).imp fun _ a => a.imp fun _ a => ⟨a.1, a.2.1, fun g => g.2 _ _ a.2.2⟩
include h
/-- The ladder. G ideal: tower to batches in clear. BLAKE3's cipher ideal: batches to leaves. Keccak-f ideal: leaves to witnesses of the cell circuit over real BLAKE3. -/
theorem ladder {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) :
    (∀ A : OP _ _ β, (∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) → GSeal.ideal.Pr (fun ω => ¬ t.Down2 (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) ∧
    (∀ A : OP _ _ β, (∀ ω, (A.calls ((ideal t.π (hJ h.1)).ans ω)).length ≤ Q) → (ideal t.π (hJ h.1)).Pr (fun ω => ¬ t.Down1 ((ideal t.π (hJ h.1)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q) ∧
    ∀ A : OP _ _ β, (∀ ω, (A.calls (t.toLf.I1.ans ω)).length ≤ Q) → t.toLf.I1.Pr (fun ω => ¬ Down0 h (t.toLf.I1.log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (1 / 2) Q :=
  ⟨fun A a => (Ideal.Pr_mono _ fun _ => mt down2_of_know).trans (stepG h A a), fun A a => (Ideal.Pr_mono _ fun _ => mt downRed).trans (stepH h q0 A a), fun A a => (Ideal.Pr_mono _ fun _ => mt (downList h)).trans (Lf.step0' _ q0 A a)⟩
omit h
/-- the ledger is such a game -/
def led (c : Ce) (P : SealedCell.Par) (S : SealedCell.Qy → Prop) (s : SealedCell.Led) : Game := ⟨fun e => SealedCell.Led0 (SealedCell.real c.C fun _ _ _ => False) P c.hd S e s, fun _ _ i => SealedCell.Led0.mono (fun _ => id) i⟩
/-- the floor: with witnesses in clear no oracle is left -/
theorem floor {c : Ce} (k : c.Ok t.toLf) {P S s} {W : List (ℕ → TowerField.K)} (a : (led c P S s).1 fun y => ∃ w ∈ W, t.Cell y w) : WitW c.C c.Γ t.zb t.cap W S P c.r s ∨ Brk c.C (QW c.C t.zb t.cap W S) :=
  have ⟨⟨_, _, _, _, _, e⟩, r, u⟩ := k; led_wit e r u (fun _ z => z.imp fun _ y => ⟨y.1, y.2.1, y.2.2.1⟩) a
#print axioms ladder
#print axioms floor
end TowerProofs.SliceQuantum.TShort
