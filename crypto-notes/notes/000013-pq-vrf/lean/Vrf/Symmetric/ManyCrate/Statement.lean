import Vrf.Symmetric.Statement.CrateTester
import Vrf.Symmetric.Many.Statement.Keys
/-! # The VRF of the crate against quantum queries, for many owners

The bound of Statement/CrateQuantum.lean for m owners under one set, none of them corrupted. The counts cover all owners. A guess, a
test and a check name an owner. The simulator finds the owner of a statement by the seed in its public key, so two equal seeds count
as an error, outside the root. -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum Quantum.Puncture Quantum.Textbook
open Keys (Key)
variable (In : Type) (u : Setting) (m : ℕ)
/-- **The owners in the game of prediction** hold uniform pads for each owner and input. A test passes for the offset of the owner it
names, and a padded check for pad + f k = y. Both give that owner's key and the pads of the entry. -/
@[reducible] def probed [Fintype In] : System (Oracle In u) (Oracles In u) :=
  let C := (frameOf In u).keyed.crowd m
  { C.values with
    σ := (Fin m → Key) × (Fin m × In → Padded.Pads (params In u))
    start := do let y ← C.keygen; let a ← sample (unif _); pure (y.1, y.2, a)
    output := fun pk e k => some <$> C.value pk k.1 e, act := fun _ a => a.elim
    Peek := (((Fin m × In) × Blk) ⊕ (Fin m × In) × Padded.Group (params In u) × (Key → Blk) × Blk) ⊕ (Fin m × In) × Block
    Seen := Two (fun _ => Option (Key × Padded.Pads (params In u))) fun _ => Bool
    peek := fun pk => fun
      | .inl (.inl g), k => pure (if offset (k.1 g.1.1) = g.2 then some (k.1 g.1.1, k.2 g.1) else none)
      | .inl (.inr g), k => pure (if k.2 g.1 g.2.1 + g.2.2.1 (k.1 g.1.1) = g.2.2.2 then some (k.1 g.1.1, k.2 g.1) else none)
      | .inr g, k => (decide <| · = g.2) <$> C.value pk k.1 g.1 }
abbrev values := ((frameOf In u).core (aesSystem (params In u) Stmt.name 0)).system
  (((frameOf In u).core (aesSystem (params In u) Stmt.name 0)).lasting m false true)
def valued : Normal.Valued (values In u m) := Normal.scheme.valued _ _ fun _ _ _ _ => trivial
abbrev outputs := (crate In u).system ((crate In u).lasting m false true)
abbrev Foe := Attacker (outputs In u m).Pub ((Oracle In u ⊕ Point In) ⊕ (outputs In u m).Ask)
  (Two (Two (Oracles In u) fun _ => Dg) (outputs In u m).Reply) Prop
/-- The simulator runs the owners and sets H′ at opened values. -/
def honestly : (outputs In u m).Sim := Normal.toScheme (Normal.honest (valued In u m) Dg id Normal.named)

/-! ## The reduction -/
/-- Its inner calls: oracles, the opening of an entry, and a check of a value. -/
abbrev Inner : Oracle In u ⊕ (Fin m × In) ⊕ (Fin m × In) × Block → Type :=
  Two (Oracles In u) (Two (fun _ => St In × Option (Proof (ops (params In u)))) fun _ => Bool)
/-- Its tables: salts, H′, and the outputs. -/
abbrev Own := (St In → Dg) × (Point In ⊕ Fin m × In → Dg)
variable {In u m} (pk : Fin m → PK) (t : Own In m)
/-- The attacker's calls, after the statements L were opened, each with its owner. -/
def front : (c : (Oracle In u ⊕ Point In) ⊕ (outputs In u m).Ask) → List (Fin m × St In) →
    Prog _ (Inner In u m) (Two (Two (Oracles In u) fun _ => Dg) (outputs In u m).Reply c × List (Fin m × St In))
  | .inl (.inl (.inr (.inl (.salt a)))), L => (·, L) <$> (L.find? fun s => decide (s.2.name = a)).elim (pure (t.1 a)) fun s =>
      call (R := Inner In u m) (.inl (.inr (.inl (.salt s.2))))
  | .inl (.inl c), L => (·, L) <$> call (R := Inner In u m) (.inl c)
  | .inl (.inr z), L => pure (t.2 ((holder pk z.1.1).elim (.inl z) fun i =>
      if ∃ s ∈ L, ((s.2.pk, s.2.x), s.2.y) = z then .inr (i, z.1.2) else .inl z), L)
  | .inr (.output e), L => pure (some (t.2 (.inr e)), L)
  | .inr (.act (.prove i x _)), L =>
      (fun r => ((r.2.map fun π => (r.1.y, dress π), ()), (i, r.1) :: L)) <$> call (R := Inner In u m) (.inr (.inl (i, x)))
  | .inr (.act (.corrupt _)), L => pure (none, L)
  | .inr (.peek p), _ => p.elim
/-- The guess at an unopened value, for the owner of the public key in a call for a salt or for H′. -/
def guess (L : List (Fin m × St In)) : (Oracle In u ⊕ Point In) ⊕ (outputs In u m).Ask → Option ((Fin m × In) × Block)
  | .inl (.inl (.inr (.inl (.salt a)))) => (holder pk a.pk).bind fun i =>
      if a.name = a ∧ ∀ s ∈ L, (s.1, s.2.x) ≠ (i, a.x) then some ((i, a.x), a.y) else none
  | .inl (.inr z) => (holder pk z.1.1).bind fun i => if ∀ s ∈ L, (s.1, s.2.x) ≠ (i, z.1.2) then some ((i, z.1.2), z.2) else none
  | _ => none
def watched (A : Foe In u m) : Prog _ (Inner In u m) (List ((Fin m × In) × Block)) :=
  (watching (front pk t) (guess pk) (fun g => call (R := Inner In u m) (.inr (.inr g))) (A.tree pk) []).shadow
    (Unrolled.beside unflag 0 A.start)
variable [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ)
abbrev Above (In : Type) [Fintype In] (u : Setting) (m : ℕ) := Prog _ (Two (Oracles In u) (probed In u m).Reply)
def ask (c : (probed In u m).Ask) : Above In u m ((probed In u m).Reply c) := right (call c)
/-- The simulator's calls, where sd holds the seeds. A trial goes to the owner of the statement's seed. -/
def trials (sd : Fin m → Math.Bits 128) : (c : Padded.Call (params In u) (Hash In)) →
    Above In u m (Padded.Reply (params In u) (Ans expand In) c) :=
  let give (s : St In) (r : Option (Key × Padded.Pads (params In u))) := r.bind fun y => if Valid s y.1 then some (witness s y.1, y.2) else none
  fun | .inl (.inl c) => left (call c) | .inl (.inr _) => pure true
      | .inr (.inl g) => (holder sd g.1.pk.1).elim (pure none) fun i => give g.1 <$> ask (.peek (.inl (.inl ((i, g.1.x), g.2))))
      | .inr (.inr g) => (holder sd g.1.pk.1).elim (pure none) fun i =>
          give g.1 <$> ask (.peek (.inl (.inr ((i, g.1.x), g.2.1, fun k => g.2.2.1 (witness g.1 k), g.2.2.2))))
/-- The inner calls, answered by the simulator and the owners, where d was read at the start. -/
def back (d : Fin m → (frameOf In u).D) : (c : Oracle In u ⊕ (Fin m × In) ⊕ (Fin m × In) × Block) → Shelf (params In u) →
    Above In u m (Inner In u m c × Shelf (params In u))
  | .inl (.inl g), l => (·, l) <$> left (call (R := Oracles In u) (.inl g))
  | .inl (.inr z), l => (Padded.host ν (.hash z) l).via (trials fun i => (pk i).1)
  | .inr (.inl e), l => do
    let y ← ask (.output e); let s ← left (left ((frameOf In u).claim (pk e.1) (d e.1) e.2 (y.getD 0)))
    (fun r => ((s, r.1), r.2)) <$> (Padded.host ν (.prove s ()) l).via (trials fun i => (pk i).1)
  | .inr (.inr g), l => (·, l) <$> ask (.peek (.inr g))
/-- **The predictor.** -/
def predictor (A : Foe In u m) : (probed In u m).Player (List ((Fin m × In) × Block)) := fun pk => do
  let d ← left (each m fun i => (frameOf In u).read (pk i)); let t ← sample (unif (Own In m))
  Prod.fst <$> (watched pk t A).serve (back pk ν d) []

/-- An offset is 0 or 1, or two seeds are equal. -/
def keyErr (m : ℕ) : ℝ := (2 * m + m.choose 2) / 2 ^ 128
/-- A claim on each attacker with q oracle calls in d layers, h classical ones and n requests, to all owners together. -/
def EachFoe (C : ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (m _ν : ℕ), Foe In u m →
    (_q _d _h _n : ℕ) → Prop) : Prop :=
  ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (m ν : ℕ) (A : Foe In u m) (q d h n : ℕ),
    u.Crate → u.Wired → 0 < ν → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) → C In u m ν A q d h n
/-- The root. The 640 calls of AES-256 for each key count twice. -/
def root (A : Foe In u m) (q d h n : ℕ) : ℝ :=
  √((4 * d + 1) * ((probed In u m).chance (aesWorld In u) ((probed In u m).predicts (q + 1)) (predictor ν A) +
    quantumErr (params In u) ν n (work q d (h + 1280 * m + n * npHide (params In u) : ℕ))))
/-- **The VRF of the crate, for m owners.** -/
def CrateQuantum : Prop := EachFoe fun In _ u _ _ m ν A q d h n =>
  (honestly In u m).Still (fun _ => unif Dg) 3 ∧
  (honestly In u m).delta (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.shadow ≤ root ν A q d h n + keyErr m
/-- The counts of the predictor for one owner, with the calls for the keys m times. -/
def PredictorLifts : Prop := EachFoe fun In _ u _ _ m ν A q d h n => ∀ pk, let h' := h + n * (2 * nvHide (params In u))
  Qrom.Counted (probed In u m).mark tests (2 ^ (ν + 1) - 2) (3 * q) (3 * d) ((2 ^ (ν + 1) - 2) * (h + h')) (predictor ν A pk) ∧
  Qrom.Counted (probed In u m).mark onZ (2 ^ ν) q d (640 * m + 2 ^ ν * h') (predictor ν A pk) ∧
  Law.Calls asks (predictor ν A pk) n ∧
  Qrom.Counted (probed In u m).mark (· matches .inl (.inl _) | .inr (.output _) | .inr (.peek (.inr _))) 1 (3 * q) (3 * d)
    (2 * h + 2 * n + 3 * m) (predictor ν A pk)
abbrev QuantumTester (In : Type) (u : Setting) (m : ℕ) := Attacker (outputs In u m).Pub _ (outputs In u m).Tests Prop
def answering (A : QuantumTester In u m) (b : Bool) : Foe In u m := A.inside ((outputs In u m).answers (fun _ => unif Dg) b)
/-- **Pseudorandomness.** The tester makes n requests and challenges, and both players keep its counts. -/
def CrateTester : Prop := ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (m ν : ℕ)
  (A : QuantumTester In u m) (q d h n : ℕ), u.Crate → u.Wired → 0 < ν → A.Caps Sum.isLeft 1 q d h →
  (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) →
  (∀ b, (answering A b).Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight ((answering A b).tree k).skel n) ∧
  |(outputs In u m).pseudorandom (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.shadow| ≤
    root ν (answering A true) q d h n + root ν (answering A false) q d h n + 2 * keyErr m
end Vrf.Symmetric.AsconVrf.Owners
