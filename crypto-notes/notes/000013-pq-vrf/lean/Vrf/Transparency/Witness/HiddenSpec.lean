import Vrf.Transparency.Statement.HiddenMany
import Vrf.Transparency.Witness.Anchored
import Vrf.Transparency.Witness.PrivacySpec
/-! # The server of Theorem 4 on fixed keys and hashes: honest runs pass the audit, and weaker games are lost -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating Toy
section Fixed
variable {X Key S F Sh C Sd : Type} [Field F] [AddCommGroup Sh] {N : ℕ} (c : Cipher Key F Sh) (H : Hash X S F C Sd)
  (γ : (Fin 4 → F) × Sd) (k : Fin N → Key) (s : Fin N → S)
abbrev No : Empty → Type := fun _ => Unit
def pkOf (j : Fin N) : Pk S F := ⟨false, s j, c.E (k j) (H.seed (false, s j))⟩
def labelOf (j : Fin N) (x : X) : F := c.E (k j) ((H.mask (pkOf c H k s j)).1 * H.name x + (H.mask (pkOf c H k s j)).2)
/-- The pointer of the entry at `y`. -/
def pointer (j : Fin N) (y : F) : F := c.E (c.r (k j) (H.points (pkOf c H k s j) y 0)) (H.points (pkOf c H k s j) y 4)
/-- The back with fixed keys and hashes. A proof is its statement. Without `masks`, the masks of the shares are zero. -/
def fixedBack (masks : Bool) : (q : Transparency.Back (All X S F C (Says S F Sh) Sd Empty) (Arg X S F Sd) (Says S F Sh) N) →
    q.Reply (All.Ans X S F C (Says S F Sh) Sd No) F Key (Pub S F) (Says S F Sh)
  | .pass (.inl (.inl (.inl (.inl t)))) => H.seed t
  | .pass (.inl (.inl (.inl (.inr t)))) => H.mask ⟨t.1.1, t.1.2, t.2⟩
  | .pass (.inl (.inl (.inr (.inl z)))) => fun i => H.points z.1 z.2 i.succ
  | .pass (.inl (.inl (.inr (.inr _)))) => γ
  | .pass (.inl (.inr (.name x))) => .inl (H.name x)
  | .pass (.inl (.inr (.entry p y))) => .inr (H.points p y 0)
  | .pass (.inl (.inr (.mask z i))) => .inr (H.pad z i)
  | .pass (.inr _) => ()
  | .pub j _ => H.pub (pkOf c H k s j)
  | .label j _ (.name x) => labelOf c H k s j x
  | .label j _ (.entry p y) => c.E (k j) (H.points p y 0)
  | .label j _ (.mask z i) => if masks then c.E (k j) (H.pad z i) else 0
  | .key j => some (k j)
  | .prove σ .. => some σ
variable [Inhabited C]
/-- The chance that `A` accepts, where each call `q` meets the server with `first q` and `hidden q`. If these do not depend on the
call, this is `run`. Entries stay in the order in which they came, and there is one shard. -/
def chance [NeZero N] (masks : Bool) (first : Call (All X S F C (Says S F Sh) Sd Empty) X F C N → ℕ)
    (hidden : Call (All X S F C (Says S F Sh) Sd Empty) X F C N → X → Prop) (b : Bool) (A : Attacker X Key S F Sh C (Says S F Sh) Sd No N) : ℝ :=
  (Env.fixed (fixedBack c H γ k s masks)).Pr (sealed c do
    let p : Pub S F ← back' (.pub 0 false)
    Prod.fst <$> A.serve (fun q => server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) (first q) (hidden q) b q)
      ⟨0, p, [], [], fun _ => [], false⟩)
/-- Register `x`, update it, audit, look it up, rotate, and look up `x` and `x'`. Accept if the audits pass and the lookups are accepted. -/
def client (x x' : X) (v v' : C) : Attacker X Key S F Sh C (Says S F Sh) Sd No 2 := do
  let some a ← call (Call.put true x x v 0) | pure False
  let some a' ← call (Call.put false x x v' 1) | pure False
  let some π ← call (Call.audit [a.1]) | pure False
  let some l ← call (Call.lookup x) | pure False
  let some t ← call (Call.rotate 2) | pure False
  let some l₁ ← call (Call.lookup x) | pure False
  let some l₂ ← call (Call.lookup x') | pure False
  let g : Gen S F Sh C (Option (Says S F Sh) × Option (Says S F Sh)) := ⟨pk π.1, 0, [a, a'], id, fun _ => 0, none, none⟩
  let g' : Gen S F Sh C (Option (Says S F Sh) × Option (Says S F Sh)) := ⟨pk t.1, 2, t.2.1.map fun e => (e.1, e.2.1),
    fun y => ((t.2.1.find? (·.1 = y)).map (·.2.2)).getD 0, fun i => t.2.2.2.1.getD i 0, t.2.2.1⟩
  let shown := (π.2 :: l₂.2 :: t.2.2.2.2).reduceOption
  pure (H.Passes shown ![g, g'] (fun _ => γ) 2 ∧ Accepts c H false shown g 1 x l.1 ∧ Accepts c H false shown g' 2 x l₁.1 ∧
    Accepts c H false shown g' 2 x' l₂.1 ∧ (l₁.1.history c H x g'.pk).length = 2)
end Fixed
/-- On any keys and hashes under which the labels of the run differ, the server's output passes the audit of Theorem 3. -/
def Served : Prop := ∀ (X Key S F Sh C Sd : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Inhabited C] (c : Cipher Key F Sh) (H : Hash X S F C Sd)
    (γ : (Fin 4 → F) × Sd) (k : Fin 2 → Key) (s : Fin 2 → S) (x x' : X) (v v' : C) (first : ℕ) (b : Bool),
  let y := labelOf c H k s 0 x; let z := labelOf c H k s 1 x
  Setting F Sh → [y, pointer c H k s 0 y, pointer c H k s 0 (pointer c H k s 0 y)].Nodup → pointer c H k s 1 z ≠ z → x ≠ x' →
  labelOf c H k s 1 x' ≠ z → chance c H γ k s true (fun _ => first) (fun _ _ => False) b (client c H γ x x' v v') = 1

namespace Small
instance : Inhabited F8 := ⟨0⟩
abbrev Att (P : Type) := Prog (Call (All F8 Bool F8 F8 P Unit Empty) F8 F8 F8 2) (Call.Reply (All.Ans F8 Bool F8 F8 P Unit No) F8 Bool F8 F8 F8 P)
abbrev Cl := Call (All F8 Bool F8 F8 (Says Bool F8 F8) Unit Empty) F8 F8 F8 2
def play (masks : Bool) (first : Cl → ℕ) (hidden : Cl → F8 → Prop) (b : Bool) (A : Att (Says Bool F8 F8) Prop) : ℝ :=
  chance c H₀ (γ₀, ()) ![1, 3] ![false, true] masks first hidden b A
/-- The labels of the honest run differ here. -/
def Apart : Prop := let y := labelOf c H₀ ![1, 3] ![false, true] 0 1; let z := labelOf c H₀ ![1, 3] ![false, true] 1 1
  [y, pointer c H₀ ![1, 3] ![false, true] 0 y, pointer c H₀ ![1, 3] ![false, true] 0 (pointer c H₀ ![1, 3] ![false, true] 0 y)].Nodup ∧
  pointer c H₀ ![1, 3] ![false, true] 1 z ≠ z ∧ labelOf c H₀ ![1, 3] ![false, true] 1 2 ≠ z
/-- Have one of two names registered, and look the second up. -/
def look {P : Type} : Att P Prop := do
  let _ ← call (Call.put true 1 2 0 0)
  let some l ← call (Call.lookup 2) | pure False
  pure (l.1 matches .present ..)
/-- Have one of two names registered, steal the key, and compute the label of the second. -/
def steal {P : Type} : Att P Prop := do
  let some a ← call (Call.put true 1 2 0 0) | pure False
  let some p ← call (Call.audit []) | pure False
  let some κ ← call (Call.steal 0) | pure False
  let u : F8 ⊕ F8 ← call (Call.pass (Sum.inl (Sum.inr (Arg.name 2))))
  pure (c.E κ (p.1.α * u.elim id id + p.1.β) = a.1)
/-- Register two names, have one updated, rotate, and compare the shares of the first name's old and new anchors. -/
def cancel {P : Type} : Att P Prop := do
  let _ ← call (Call.put true 1 1 1 0); let _ ← call (Call.put true 2 2 5 0); let _ ← call (Call.put false 1 2 3 1)
  let some t ← call (Call.rotate 2) | pure False
  pure (t.2.2.2.1[0]? = t.2.2.2.1[3]?)
def Loses (A : Att (Says Bool F8 F8) Prop) : Prop := ∀ b, play true (fun _ => 0) (fun _ _ => True) b A = 0
def Wins (masks : Bool) (first : Cl → ℕ) (hidden : Cl → F8 → Prop) (A : Att (Says Bool F8 F8) Prop) : Prop :=
  play masks first hidden true A = 1 ∧ play masks first hidden false A = 0
/-- Three attacks gain nothing in the game. They win if a hidden name may be looked up, if the key of generation `first` may be
stolen, or if the shares have no masks. -/
def Broken : Prop := (Loses look ∧ Wins true (fun _ => 0) (fun q _ => ¬ q matches .lookup _) look) ∧
  (Loses steal ∧ Wins true (fun q => if q matches .steal _ then 1 else 0) (fun _ _ => True) steal) ∧
  Loses cancel ∧ Wins false (fun _ => 0) (fun _ _ => True) cancel
/-- The premises of Theorem 4 hold together, for an attacker whose request on hidden names is served. -/
def Premises : Prop :=
  let Γ : System (c.rel (S := Bool)) No Bool (F8 × F8) := mute _ _
  let T b := run c H₀.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) 0 (fun _ => True) b (look (P := Bool))
  Setting F8 F8 ∧ (unif F8).map c.cut = unif F8 ∧ ¬ Γ.once ∧ Γ.Lawful 0 0 0 0 ∧ Γ.Hides (fun _ => .pure ()) (fun _ _ => 0) ∧
  (∀ w, Γ.secret w = w) ∧ (∀ b, Front.Fits (sealed c (T b)) 0 0) ∧ (∀ b, Law.Calls (· matches .inr (_, true, true, _)) (T b) 1) ∧
  (∀ b, ¬ Law.Calls (· matches .inr (_, true, true, _)) (T b) 0) ∧ Attacker.Fits (look (P := Bool)) 1 0
/-- The budget counts registrations, updates and queries to points, and nothing else. -/
def Budget : Prop := ∀ a q, Attacker.Fits (do
    let _ ← call (Call.put true 1 1 0 0); let _ ← call (Call.put false 1 1 0 0); let _ ← call (Call.rotate 0)
    let _ ← call (Call.pass (Sum.inl (Sum.inl (Sum.inr (Sum.inl (p₀, 0)))))); let _ ← call (Call.pass (Sum.inl (Sum.inr (Arg.name 0))))
    pure True : Att Bool Prop) a q ↔ 2 ≤ a ∧ 1 ≤ q
end Small
end Vrf.Transparency.Anchored
