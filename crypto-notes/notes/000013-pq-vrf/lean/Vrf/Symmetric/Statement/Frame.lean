import Vrf.Nizk.Statement
import Vrf.Core.Statement
import Vrf.Vole.Statement.System
/-! # The common frame (designs/d-symmetric/README.md, section 1)

A VRF from a key commitment, a function at hashed inputs and a proof system. The key's hashes are in G and the proof's in Z.
The code of the key may call both, since the crate expands its matrices by the cipher that the proof uses. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core
open Nizk (World own)
variable {Q G Z W P K α : Type} {A : Q → Type} {RG : G → Type} {V : Z → Type}

/-! ## A function under a committed key, with no proof -/
structure Keyed (Q : Type) (A : Q → Type) (K : Type) where
  (PK Key In Val : Type) (keygen : Prog Q A (PK × Key)) (value : PK → Key → In → Prog Q A Val)
  /-- The part of the key that a proof hides only as long as nobody guesses it. -/
  offset : Key → K
namespace Keyed
variable (C : Keyed Q A K)
/-- One owner, who shows the public key and gives the value at each requested input. -/
@[reducible] def values : System Q A where
  Pub := C.PK
  σ := C.Key
  Entry := C.In
  Out := C.Val
  Act := Empty
  Ans _ := Unit
  start := C.keygen
  output pk x k := some <$> C.value pk k x
  act _ a := a.elim
  done _ _ := true
  opens _ _ := False
/-- A guess at a value, sent before the first request for its input, was right, as a later request shows. -/
def Early (l : C.values.guessing.Log) : Prop := ∃ x y l', ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ l ∧ System.Fresh l' x ∧
  ⟨.output x, some y⟩ ∈ l
/-- **The listing game.** The last word lists the offset, or an early guess was right. -/
def lists : C.values.guessing.Goal (List K) := fun w s => pure (C.offset s.2.1 ∈ w ∨ C.Early s.2.2)
def listing (E : Env Q A) (B : C.values.guessing.Player (List K)) : ℝ := C.values.guessing.chance E C.lists B
/-- The owner with tests, which may be made in superposition. A right guess at the offset gets the key. -/
@[reducible] def tested : System Q A :=
  { C.values with Peek := K, Seen := fun _ => Option C.Key, peek := fun _ g k => pure (if g = C.offset k then some k else none) }
/-- The ideal owner shows a public key of law ν and refuses every guess. Its values are independent draws. -/
def blank (ν : PMF C.PK) : C.tested.Sim where
  τ := Unit
  Z := Empty
  V _ := Unit
  ν _ := .pure ()
  start := (·, ()) <$> sample ν
  oracle x _ := (·, ()) <$> left (left (call x))
  defined _ _ := pure true
  agrees a := a.elim
  act a := a.elim
  peek _ _ := pure none
  keeps a := a.elim
/-- **The telling game.** -/
def telling (E : Env Q A) (ν : PMF C.PK) (η : PMF C.Val) (B : C.tested.Player Prop) : ℝ := (C.blank ν).delta E (fun _ => η) B
end Keyed

/-! ## The frame -/
/-- A statement: the key, the input and the value, with what the verifier reads for them. -/
structure Stmt (PK In Val D H X : Type) where (pk : PK) (x : In) (y : Val) (d : D) (h : H) (e : X)
/-- The statement with all that is read put to a fixed value. A salt that hashes (pk, x, y) is the oracle at these points. -/
def Stmt.name {PK In Val D H X : Type} [Nonempty D] [Nonempty H] [Nonempty X] (s : Stmt PK In Val D H X) : Stmt PK In Val D H X :=
  { s with d := Classical.arbitrary _, h := Classical.arbitrary _, e := Classical.arbitrary _ }
structure Frame {G Z : Type} (RG : G → Type) (V : Z → Type) (W K : Type) where
  (PK Key In Val D H X : Type) (keygen : World RG V (PK × Key)) (offset : Key → K)
  /-- What is read for a public key, for an input, and for a whole claim. -/
  (read : PK → World RG V D) (point : PK → In → Prog G RG H) (extra : PK → In → Val → Prog G RG X)
  (opens : PK → D → Key → Prop) (fn : Key → H → Val) (witness : Stmt PK In Val D H X → Key → Prog G RG W)
  plain : (∀ pk, NoDraw (read pk)) ∧ (∀ pk x, NoDraw (point pk x)) ∧ (∀ pk x y, NoDraw (extra pk x y)) ∧ ∀ s k, NoDraw (witness s k)
namespace Frame
variable (F : Frame RG V W K)
abbrev St := Stmt F.PK F.In F.Val F.D F.H F.X
@[reducible] def keyed : Keyed (G ⊕ Z) (Two RG V) K :=
  ⟨F.PK, F.Key, F.In, F.Val, F.keygen, fun pk k x => left (F.fn k <$> F.point pk x), F.offset⟩
def stmt (pk : F.PK) (x : F.In) (y : F.Val) : World RG V F.St := do
  pure ⟨pk, x, y, ← F.read pk, ← left (F.point pk x), ← left (F.extra pk x y)⟩
variable {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K)
/-- The scheme of values. A proof carries its value. -/
@[reducible] def core : Scheme (G ⊕ Z) (Two RG V) where
  PK := F.PK
  In := F.In
  Out := F.Val
  Proof := F.Val × P
  verify pk x π := do pure (if ← own (Γ.verify (← F.stmt pk x π.1) π.2) then some π.1 else none)
  SK := F.Key
  Aux := Unit
  Leak := Unit
  keygen := F.keygen
  eval pk k x := some <$> F.keyed.value pk k x
  prove pk k x _ := do
    let y ← F.keyed.value pk k x; let s ← F.stmt pk x y
    pure (((← own (Γ.prove s (← left (F.witness s k)))).map (y, ·), ()), k)
/-- **The VRF:** its output is H′(pk, x, y). -/
abbrev scheme (Y : Type) := (F.core Γ).hashed Y
/-- The true value: F(k, h) at one key k that opens pk, chosen from pk and what is read for it. -/
def truth : Truth (G ⊕ Z) (Two RG V) F.PK F.In F.Val where
  at' pk x := do
    let d ← F.read pk; let h ← left (F.point pk x)
    pure (if e : ∃ k, F.opens pk d k then some (F.fn e.choose h) else none)
  plain pk x := Hop.noDraw_bind (F.plain.1 pk) fun _ =>
    Hop.noDraw_bind (Hop.noDraw_via (F.plain.2.1 pk x) fun _ _ => trivial) fun _ => trivial
/-- The public key has two openings, known or not, that are different functions. -/
def twice (pk : F.PK) : World RG V Prop := (fun d => ∃ k k', F.fn k ≠ F.fn k' ∧ F.opens pk d k ∧ F.opens pk d k') <$> F.read pk
/-- A witness shows a key that opens pk and gives y. -/
def Forces (rel : F.St → W → Prop) : Prop := ∀ s w, rel s w → ∃ k, F.opens s.pk s.d k ∧ s.y = F.fn k s.h
/-- On all tables, a new key opens its public key. If it is good, its witnesses are valid and have its offset as their secret. -/
def Honest (good : F.Key → Prop) : Prop := ∀ g, (∀ y ∈ (fixed g F.keygen).support, F.opens y.1 (Vole.val g (F.read y.1)) y.2) ∧
  ∀ s k, good k → F.opens s.pk s.d k → s.y = F.fn k s.h → s.e = Vole.val (fun c => g (.inl c)) (F.extra s.pk s.x s.y) →
    let w := Vole.val (fun c => g (.inl c)) (F.witness s k); rel s w ∧ Γ.secret w = F.offset k
end Frame

/-! ## Hashes that cover a part of the statement -/
section
open Vole
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
/-- The same proof, whose hashes see name s in the place of the statement s. -/
@[reducible] def naming (O : Ops R Z V) (name : R.St → R.St) : Ops R Z V :=
  { O with C := { O.C with first := fun s => O.C.first (name s) }, salt := fun s => O.salt (name s), coins := fun s => O.coins (name s) }
def Faker.naming {O : Ops R Z V} (F : Faker O) (name : R.St → R.St) : Faker (naming O name) :=
  ⟨F.Plan, F.Note, F.plan, F.found, F.install, F.opening, F.blank,
    fun σ π => F.note σ ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩,
    fun σ π => F.guess σ ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩, F.seed⟩
end
end Vrf.Symmetric
