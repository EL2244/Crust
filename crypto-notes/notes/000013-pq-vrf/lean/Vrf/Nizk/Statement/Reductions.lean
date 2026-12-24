import Vrf.Nizk.Statement
/-! # Named adversaries and systems built from others -/
noncomputable section
namespace Vrf.Nizk
open Classical Common
variable {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}

/-- The same calls without the extractor's outputs and without the guesses. -/
def blindHost : (c : Try G Z S P) → Trier RG V S W P K (c.Reply RG V W K)
  | .other g => call (Try.other g) | .hash z => call (Try.hash z) | .simulate s => call (Try.simulate s)
  | .check s π => (fun r => (r.1, none)) <$> call (Try.check s π) | .guesses => pure []
def blind (X : Trier RG V S W P K α) : Trier RG V S W P K α := X.via blindHost
/-- Code of the system, run by an adversary through its queries. -/
def Ask.own (p : Prog Z V α) : Asker RG V S W P α := p.via fun z => call (Ask.hash z)
def Try.own (p : Prog Z V α) : Trier RG V S W P K α := p.via fun z => call (Try.hash z)
/-- One check for each pair of the list. -/
def checks (l : List (S × P)) : Trier RG V S W P K (List (Bool × Option W)) := l.mapM fun x => call (Try.check x.1 x.2)
/-- The host that lists the checks with their answers. -/
def notes : (c : Try G Z S P) → List ((S × P) × Bool × Option W) →
    Trier RG V S W P K (c.Reply RG V W K × List ((S × P) × Bool × Option W))
  | .check s π, N => (fun r => (r, ((s, π), r) :: N)) <$> call (Try.check s π)
  | c, N => (·, N) <$> call c
def noted (X : Trier RG V S W P K α) : Trier RG V S W P K (α × List ((S × P) × Bool × Option W)) := X.serve notes []
/-- The other calls that `o` marks. -/
def Ask.others (o : G → Bool) : Ask G Z S W → Bool | .other g => o g | _ => false
def Try.others (o : G → Bool) : Try G Z S P → Bool | .other g => o g | _ => false
/-- The calls of oracles: the queries, and the other calls that `o` marks. -/
def Ask.oracle (o : G → Bool) : Ask G Z S W → Bool | .other g => o g | .hash _ => true | _ => false
def Try.oracle (o : G → Bool) : Try G Z S P → Bool | .other g => o g | .hash _ => true | _ => false

namespace System
variable (Γ : System rel V P K)
/-- No statement of `L` is the same as `s`. -/
def Fresh (L : List S) (s : S) : Prop := ∀ s' ∈ L, ¬ Γ.same s' s
/-- The answer to a check holds a witness, unless it is a refusal or the statement is not fresh. -/
def Good (L : List S) (s : S) (r : Bool × Option W) : Prop := r.1 = true → Γ.Fresh L s → ∃ w ∈ r.2, rel s w
/-- The host that refuses a proof of a fresh statement if no witness came out. -/
def strictHost : (c : Try G Z S P) → List S → Trier RG V S W P K (c.Reply RG V W K × List S)
  | .simulate s, L => (·, s :: L) <$> call (Try.simulate s)
  | .check s π, L => (fun r => (if Γ.Good L s r then r else (false, none), L)) <$> call (Try.check s π)
  | c, L => (·, L) <$> call c
def strict (X : Trier RG V S W P K α) : Trier RG V S W P K α := Prod.fst <$> X.serve Γ.strictHost []
/-- The oracle with the points that the simulator has programmed. -/
def patched (u : Γ.σ) (z : Z) : Prog Z V (V z) := (Γ.set u z).elim (call z) pure
/-- The real verifier on each pair of the list. -/
def verdicts (l : List (S × P)) : World RG V (List Bool) := l.mapM fun x => own (Γ.verify x.1 x.2)
def verifyAll (l : List (S × P)) : Prog Z V (List Bool) := l.mapM fun x => Γ.verify x.1 x.2
/-- The same calls, with each check run by the adversary through its queries. -/
def inlineHost : (c : Try G Z S P) → Trier RG V S W P K (c.Reply RG V W K)
  | .check s π => (·, none) <$> Try.own (Γ.verify s π) | .guesses => pure [] | c => call c
def inline (X : Trier RG V S W P K α) : Trier RG V S W P K α := X.via Γ.inlineHost
/-- The world with the real verifier and no simulator. -/
def bare : (c : Try G Z S P) → World RG V (c.Reply RG V W K)
  | .other g => call (Sum.inl g) | .hash z => call (Sum.inr z) | .simulate _ => pure none
  | .check s π => (·, none) <$> own (Γ.verify s π) | .guesses => pure []
/-- A guess hits the secret of a request that was served. -/
def guessed (B : Asker RG V S W P α) : Trier RG V S W P K Prop := do
  let r ← Γ.forget B
  let l ← call Try.guesses
  pure (∃ x ∈ r.2, (x.1, Γ.secret x.2) ∈ l)
def hit (E : Env (G ⊕ Z) (Two RG V)) (B : Asker RG V S W P α) : ℝ := E.Pr (Prod.fst <$> Γ.ideal true (Γ.guessed B))
end System

/-! ## A system for another relation -/
/-- A map from `rel'` to `rel`: of statements, with a left inverse, and of witnesses in both directions. -/
structure Hom {S' W' : Type} (rel' : S' → W' → Prop) (rel : S → W → Prop) where
  (f : S' → S) (back : S → Option S') (wit : S' → W' → W) (fro : S' → W → W')
  back_f : ∀ s, back (f s) = some s
  rel_wit : ∀ s w, rel' s w → rel (f s) (wit s w)
  rel_fro : ∀ s w, rel (f s) w → rel' s (fro s w)
variable {S' W' K' : Type} {rel' : S' → W' → Prop}
def Hom.out (φ : Hom rel' rel) (s : S') (w : Option W) : Option W' := w.bind fun w => if rel (φ.f s) w then some (φ.fro s w) else none
def Hom.list (φ : Hom rel' rel) (cut : S' → K → K') (l : List (S × K)) : List (S' × K') :=
  l.filterMap fun x => (φ.back x.1).map fun s => (s, cut s x.2)
/-- The secrets are `key`, and `cut` turns a guess at a secret of `Γ` into a guess at `key`. -/
def System.comap (Γ : System rel V P K) (φ : Hom rel' rel) (key : W' → K') (cut : S' → K → K') : System rel' V P K' where
  prove s w := Γ.prove (φ.f s) (φ.wit s w)
  verify s := Γ.verify (φ.f s)
  once := Γ.once
  same s s' := Γ.same (φ.f s) (φ.f s')
  σ := Γ.σ
  start := Γ.start
  set := Γ.set
  simulate s := Γ.simulate (φ.f s)
  secret := key
  guess u z := φ.list cut (Γ.guess u z)
  extract L s π := φ.out s (Γ.extract L (φ.f s) π)
/-- An adversary against `Γ.comap φ` as one against `Γ`. It refuses the requests that `Γ.comap φ` refuses. -/
def Hom.askHost (φ : Hom rel' rel) (Γ : System rel V P K) :
    (c : Ask G Z S' W') → List (S' × W') → Asker RG V S W P (c.Reply RG V P × List (S' × W'))
  | .other g, L => (·, L) <$> call (Ask.other g)
  | .hash z, L => (·, L) <$> call (Ask.hash z)
  | .prove s w, L => if rel' s w ∧ (Γ.once → ∀ x ∈ L, Γ.same (φ.f x.1) (φ.f s) → x = (s, w)) then (·, (s, w) :: L) <$> call (Ask.prove (φ.f s) (φ.wit s w)) else pure (none, L)
def Hom.asker (φ : Hom rel' rel) (Γ : System rel V P K) (B : Asker RG V S' W' P α) : Asker RG V S W P α :=
  Prod.fst <$> B.serve (φ.askHost Γ) []
def Hom.tryHost (φ : Hom rel' rel) (cut : S' → K → K') : (c : Try G Z S' P) → Trier RG V S W P K (c.Reply RG V W' K')
  | .other g => call (Try.other g) | .hash z => call (Try.hash z) | .simulate s => call (Try.simulate (φ.f s))
  | .check s π => (fun r => (r.1, φ.out s r.2)) <$> call (Try.check (φ.f s) π)
  | .guesses => φ.list cut <$> call Try.guesses
def Hom.trier (φ : Hom rel' rel) (cut : S' → K → K') (X : Trier RG V S' W' P K' α) : Trier RG V S W P K α := X.via (φ.tryHost cut)

/-! ## A system whose oracles are part of a larger family -/
structure Into {Z' : Type} (V : Z → Type) (V' : Z' → Type) where
  (e : Z → Z') (m : (z : Z) → V' (e z) ≃ V z)
  inj : Function.Injective e
variable {Z' : Type} {V' : Z' → Type}
namespace Into
variable (ι : Into V V')
/-- The oracles of the larger family that the system does not use. -/
abbrev Rest := {y : Z' // ∀ z, ι.e z ≠ y}
abbrev Rest.Val : ι.Rest → Type := fun y => V' y.1
def split (y : Z') : {z // ι.e z = y} ⊕ PLift (∀ z, ι.e z ≠ y) :=
  if h : ∃ z, ι.e z = y then .inl ⟨h.choose, h.choose_spec⟩ else .inr ⟨fun z e => h ⟨z, e⟩⟩
def at' {y : Z'} (z : {z // ι.e z = y}) : V' y ≃ V z.1 := (Equiv.cast (congrArg V' z.2.symm)).trans (ι.m z.1)
def up (p : Prog Z V α) : Prog Z' V' α := p.via fun z => ι.m z <$> call (ι.e z)
def entry (x : Σ y, V' y) : Option (Σ z, V z) := (ι.split x.1).getLeft?.map fun z => ⟨z.1, ι.at' z x.2⟩
def log (L : Log V') : Log V := L.filterMap ι.entry
/-- A query to the larger family, as a query to the system's oracles or as another call. -/
def hash {Q : Type} {R : Q → Type} (own : (z : Z) → Prog Q R (V z)) (rest : (y : ι.Rest) → Prog Q R (V' y.1)) (y : Z') :
    Prog Q R (V' y) := match ι.split y with
  | .inl z => (ι.at' z).symm <$> own z.1
  | .inr h => rest ⟨y, h.down⟩
def world (B : World RG V' α) : World (Two RG (Rest.Val ι)) V α := B.via fun
  | .inl g => call (Sum.inl (Sum.inl g))
  | .inr y => ι.hash (fun z => call (Sum.inr z)) (fun y => call (Sum.inl (Sum.inr y))) y
def askHost : (c : Ask G Z' S W) → Asker (Two RG (Rest.Val ι)) V S W P (c.Reply RG V' P)
  | .other g => call (Ask.other (Sum.inl g))
  | .hash y => ι.hash (fun z => call (Ask.hash z)) (fun y => call (Ask.other (Sum.inr y))) y
  | .prove s w => call (Ask.prove s w)
def asker (B : Asker RG V' S W P α) : Asker (Two RG (Rest.Val ι)) V S W P α := B.via ι.askHost
def tryHost : (c : Try G Z' S P) → Trier (Two RG (Rest.Val ι)) V S W P K (c.Reply RG V' W K)
  | .other g => call (Try.other (Sum.inl g))
  | .hash y => ι.hash (fun z => call (Try.hash z)) (fun y => call (Try.other (Sum.inr y))) y
  | .simulate s => call (Try.simulate s) | .check s π => call (Try.check s π) | .guesses => call Try.guesses
def trier (X : Trier RG V' S W P K α) : Trier (Two RG (Rest.Val ι)) V S W P K α := X.via ι.tryHost
/-- The way back: all calls are answered from the larger family. -/
def down : (c : (G ⊕ ι.Rest) ⊕ Z) → World RG V' (Two (Two RG (Rest.Val ι)) V c)
  | .inl (.inl g) => call (Sum.inl g) | .inl (.inr y) => call (Sum.inr y.1) | .inr z => ι.m z <$> call (Sum.inr (ι.e z))
end Into
def System.along (Γ : System rel V P K) (ι : Into V V') : System rel V' P K where
  prove s w := ι.up (Γ.prove s w)
  verify s π := ι.up (Γ.verify s π)
  once := Γ.once
  same := Γ.same
  σ := Γ.σ
  start := Γ.start
  set u y := (ι.split y).getLeft?.bind fun z => (Γ.set u z.1).map (ι.at' z).symm
  simulate s u := ι.up (Γ.simulate s u)
  secret := Γ.secret
  guess u y := (ι.entry y).elim [] (Γ.guess u)
  extract L := Γ.extract (ι.log L)
end Vrf.Nizk
