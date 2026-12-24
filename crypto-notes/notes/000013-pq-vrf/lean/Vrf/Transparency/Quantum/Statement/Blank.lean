import Vrf.Transparency.Quantum.Statement.Tested
/-! # A simulator with tests for proofs whose further messages are padded

The simulator of `Vole.Ops.Tells` is handed the prover's further messages. Here it sends pads alone. After a right guess it
shifts the pads by the honest messages, and answers as that simulator does. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Vole
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z W : Type} {V : Z → Type}

/-- The committed string and the messages of a witness, messages with no witness, the way back from a cut string, and the
shift of the pads at a list of challenges. -/
structure Blank (R : Rel S.K S.Wit S.Pad) (W : Type) where
  (str : R.St → W → Bits S.Wit) (say : R.St → W → R.Say) (blank : R.St → R.Say)
  (read : R.St → Bits S.Label → Option W) (shift : R.St → W → List R.Ch → S.Pad → S.K)
namespace Blank
variable (B : Blank R W)
/-- Witnesses are read back, and each honest message is the blank one at shifted pads. -/
def Ok (rel : R.St → W → Prop) : Prop := ∀ s w, rel s w → B.read s (S.cut (B.str s w)) = some w ∧ (B.say s w).1 = (B.blank s).1 ∧
  ∀ u l l', l' <:+ l → l' ≠ [] → (B.say s w).2 u l' = (B.blank s).2 (u + B.shift s w l) l'
/-- The witnesses in the form of `Vole.QHides`. -/
def wits {G : Type} (RG : G → Type) (wit : R.St → Option W) : Wits R RG := fun s => pure ((wit s).map fun w => (B.str s w, B.say s w))
variable {O : Ops R Z V} {F : Faker O}
/-- What the simulator with the honest messages would have kept. -/
def unshift (m : O.Kept F) (w : W) : O.Kept F :=
  { m with x := (m.x.1, B.say m.x.1 w)
           d := (m.d.1, m.d.2.1, m.d.2.2.1, m.d.2.2.2.1, m.d.2.2.2.2.1, m.d.2.2.2.2.2 - B.shift m.x.1 w (m.v.l.map Prod.fst)) }
variable (T : O.Tells F)
/-- The proof at whose string a query guesses, and the witness that the guess spells. -/
def target (l : List (R.St × Option (O.Kept F))) (z : Z) : Option (O.Kept F × W) :=
  (l.findSome? fun y => y.2.bind fun m => (T.guess m z).map (m, ·)).bind fun x =>
    ((B.read x.1.x.1 x.2).filter fun w => S.cut (B.str x.1.x.1 w) = x.2).map (x.1, ·)
/-- **The simulator.** With `once` a statement that comes again gets the same proof. -/
def tester (once : Prop) : Tester R.St W (Proof O) V where
  σ := List (R.St × Option (O.Kept F))
  start := []
  simulate s l := match l.find? fun y => decide (once ∧ y.1 = s) with
    | some y => pure (y.2.map (·.proof), l)
    | none => (fun m => (m.map (·.proof), (s, m) :: l)) <$> O.keep F (s, B.blank s)
  guess l z := (B.target T l z).map fun x => (x.1.x.1, x.2)
  set l right z := (l.findSome? fun y => y.2.bind fun m => F.install m.plan m.v.h z).or
    (if right then (B.target T l z).bind fun x => T.tell (B.unshift x.1 x.2) (B.str x.1.x.1 x.2) z else none)
end Blank
/-- Under every host, the simulated world of `Post.gap` has the law of the simulator that is handed the messages. -/
def Blanks : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z W G α : Type) (V : Z → Type) (RG : G → Type) (O : Ops R Z V)
  (F : Faker O) (T : O.Tells F) (B : Blank R W) (rel : R.St → W → Prop) (once : Prop) (wit : R.St → Option W)
  (p : Asker RG V R.St Unit (Proof O) α), B.Ok rel → (∀ s, ∀ w ∈ wit s, rel s w) → (∀ m w, T.guess (B.unshift m w) = T.guess m) →
  (Prod.fst <$> p.serve ((B.tester T once).host wit) ([], [])).Same ((T.simulate once p).via (B.wits RG wit).answer)
end Vrf.Transparency.Post
