import Vrf.Symmetric.Statement.Frame
/-! # The listing and telling games for many owners

There are m owners with independent keys, and none is corrupted. A request, a guess or a test names its owner. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core
variable {Q G Z W K : Type} {A : Q → Type} {RG : G → Type} {V : Z → Type}
namespace Keyed
variable (C : Keyed Q A K) (m : ℕ)
/-- The owners as one owner, whose inputs name a key. -/
@[reducible] def crowd : Keyed Q A (Fin m → K) where
  PK := Fin m → C.PK
  Key := Fin m → C.Key
  In := Fin m × C.In
  Val := C.Val
  keygen := (fun y => (fun i => (y i).1, fun i => (y i).2)) <$> each m fun _ => C.keygen
  value pk k e := C.value (pk e.1) (k e.1) e.2
  offset k i := C.offset (k i)
/-- **The listing game.** The last word lists an owner with its offset, or an early guess was right. -/
def listsAny : (C.crowd m).values.guessing.Goal (List (Fin m × K)) := fun w s =>
  pure ((∃ i, (i, C.offset (s.2.1 i)) ∈ w) ∨ (C.crowd m).Early s.2.2)
def listingAny (E : Env Q A) (B : (C.crowd m).values.guessing.Player (List (Fin m × K))) : ℝ :=
  (C.crowd m).values.guessing.chance E (C.listsAny m) B
/-- The owners with tests. A right guess at an owner's offset gets that owner's key. -/
@[reducible] def testedAny : System Q A :=
  { (C.crowd m).values with
    Peek := Fin m × K, Seen := fun _ => Option C.Key
    peek := fun _ g k => pure (if g.2 = C.offset (k g.1) then some (k g.1) else none) }
/-- The ideal owners show independent public keys of law ν and refuse every guess. Their values are independent draws. -/
def blankAny (ν : PMF C.PK) : (C.testedAny m).Sim where
  τ := Unit
  Z := Empty
  V _ := Unit
  ν _ := .pure ()
  start := (·, ()) <$> sample (each m fun _ => ν)
  oracle x _ := (·, ()) <$> left (left (call x))
  defined _ _ := pure true
  agrees a := a.elim
  act a := a.elim
  peek _ _ := pure none
  keeps a := a.elim
/-- **The telling game.** -/
def tellingAny (E : Env Q A) (ν : PMF C.PK) (η : PMF C.Val) (B : (C.testedAny m).Player Prop) : ℝ :=
  (C.blankAny m ν).delta E (fun _ => η) B
/-- The chance that a key is not good, or that two public keys are equal. -/
def flawed (good : C.Key → Prop) (E : Env Q A) : ℝ :=
  E.Pr ((fun y => (∃ i, ¬ good (y.2 i)) ∨ ¬ Function.Injective y.1) <$> (C.crowd m).keygen)
end Keyed
/-- An owner with the public key p, if there is one. -/
def holder {PK : Type} {m : ℕ} (pk : Fin m → PK) (p : PK) : Option (Fin m) := if h : ∃ i, pk i = p then some h.choose else none
end Vrf.Symmetric
