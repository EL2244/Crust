import Games.Rational.Names
/-! The forgery game of `Games/Layer.lean` over programs with finite rational coins, in core Lean.
`Games/Rational/Forge.lean` proves it equal to that game. -/
namespace Games.Rational
variable {X Y M PK SK S : Type}

structure Scheme (X Y M PK SK S : Type) where
  keygen : Prog X Y (PK × SK)
  sign : PK → SK → M → Prog X Y S
  verify : PK → M → S → Prog X Y Bool

abbrev Forger (X Y M PK S : Type) := PK → Prog (X ⊕ M) (Y ⊕ S) (M × S)

def Scheme.signer (F : Scheme X Y M PK SK S) (pk : PK) (sk : SK) (l : List (M × S)) : X ⊕ M → Prog X Y ((Y ⊕ S) × List (M × S))
  | .inl x => .ask x fun y => .ret (.inl y, l)
  | .inr m => (F.sign pk sk m).bind fun s => .ret (.inr s, (m, s) :: l)

def Scheme.forge (F : Scheme X Y M PK SK S) (fresh : List (M × S) → M × S → Bool) (A : Forger X Y M PK S) : Prog X Y Bool :=
  F.keygen.bind fun k => ((A k.1).via (F.signer k.1 k.2) []).bind fun o =>
    (F.verify k.1 o.1.1 o.1.2).bind fun v => .ret (fresh o.2 o.1 && v)

def Scheme.nma (F : Scheme X Y M PK SK S) (A : PK → Prog X Y (M × S)) : Prog X Y Bool :=
  F.keygen.bind fun k => (A k.1).bind fun o => F.verify k.1 o.1 o.2

open Classical in
/-- The message is new, or (strong) the pair of message and signature is. -/
noncomputable def fresh (strong : Bool) (l : List (M × S)) (o : M × S) : Bool :=
  if strong then decide (o ∉ l) else decide (o.1 ∉ l.map Prod.fst)

/-- The chance of `true` when the oracle is a random function with answers uniform on the list `u`. -/
def chance [DecidableEq X] (u : List Y) (T : Prog X Y Bool) : Rat := (T.run (lazy u) []).Pr (·.1)

/-- A game of any form: `step` answers the commands of `A` on a state that starts as `w`, and `won` judges the output. -/
def play {C R W F : Type} (step : W → C → Prog X Y (R × W)) (w : W) (won : F → W → Prog X Y Bool) (A : Prog C R F) : Prog X Y Bool :=
  (A.via step w).bind fun r => won r.1 r.2

/-- Search problems: a valid solution for a random instance, and one that is valid for the value of the oracle at an input of its choice. -/
def search {A S : Type} (pA : Dist A) (valid : A → S → Bool) (B : A → Dist S) : Rat := pA.E fun a => (B a).Pr (valid a)
def target [DecidableEq X] {A T Z : Type} (pA : Dist (A × T)) (u : List Y) (valid : A → T → X → Y → Z → Bool) (B : A × T → Prog X Y (X × Z)) : Rat :=
  pA.E fun a => chance u ((B a).bind fun o => .ask o.1 fun y => .ret (valid a.1 a.2 o.1 y o.2))

/-- No coin that the program can reach stops the run. -/
def Total {Q A α : Type} : Prog Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, Total (k a)
  | .coin d k => d.mass = 1 ∧ ∀ b, d.Supp b → Total (k b)

theorem Total.bind {Q A α β : Type} {T : Prog Q A α} {f : α → Prog Q A β} (h : Total T) (hf : ∀ a, Total (f a)) : Total (T.bind f) := by
  induction T with
  | ret a => exact hf a
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact ⟨h.1, fun b s => ih b (h.2 b s)⟩

structure Scheme.Total (F : Scheme X Y M PK SK S) : Prop where
  keygen : Rational.Total F.keygen
  sign : ∀ pk sk m, Rational.Total (F.sign pk sk m)
  verify : ∀ pk m s, Rational.Total (F.verify pk m s)

end Games.Rational
