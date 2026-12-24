import Vrf.Nizk.Statement.Sum
import Quantum.Lift.Statement.Lift
/-! # The laws that reductions use -/
noncomputable section
namespace Vrf.Nizk
open Classical Common
namespace Laws
open Vrf.Nizk.System
/-- The system's random oracles may be run by the program, and beside random oracles they make one family. -/
def Rom : Prop := ∀ (G Z α : Type) (RG : G → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (p : World RG V α),
  (∀ E, (rom E ν).law p = E.law (aside ν p)) ∧
  ∀ μ, (rom (Env.random μ) ν).law p = (Env.random (R := Two RG V) fun | .inl g => μ g | .inr z => ν z).law p
section
variable {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K) (E : Env (G ⊕ Z) (Two RG V))
/-- With nothing programmed at first, a program that asks for no simulated proof meets the real oracles and the real verifier. -/
def PlainAt : Prop := (∀ z, Γ.set Γ.start z = none) → ∀ α : Type,
  (∀ watch (B : World RG V α) (l : α → List (S × P)), (fun r => (r.1.1, r.1.2.map Prod.fst)) <$>
    Γ.ideal watch (plain B >>= fun a => (a, ·) <$> checks (l a)) = B >>= fun a => (a, ·) <$> Γ.verdicts (l a)) ∧
  ∀ X : Trier RG V S W P K α, Law.Calls (· matches .simulate _) X 0 → E.law (Prod.fst <$> Γ.ideal false X) = E.law (X.via Γ.bare)
/-- The watch shows only in the extractor's outputs and the guesses, and a check is the verifier run through queries. -/
def WatchAt : Prop := ∀ (α : Type) (X : Trier RG V S W P K α),
  Prod.fst <$> Γ.ideal true (blind X) = Prod.fst <$> Γ.ideal false X ∧
  ∀ watch, Prod.fst <$> Γ.ideal watch (Γ.inline X) = Prod.fst <$> Γ.ideal false X
def OrderAt : Prop := ((∀ z, Γ.set Γ.start z = none) → ∀ B, Γ.sound E B ≤ Γ.ext E B ∧
    Γ.sound E B = Γ.simSound E (plain B >>= fun x => call (Try.check x.1 x.2))) ∧
  (∀ (α : Type) (X : Trier RG V S W P K α), Γ.simSound E X ≤ Γ.simExt E (blind X)) ∧
  ∀ B, Γ.slack E B ≤ Γ.zk E B ∧ Γ.zk E B ≤ max (Γ.slack E B) (Γ.slack E (Not <$> B)) + Γ.hit E B ∧
    ((∀ u z, Γ.guess u z = []) → Γ.hit E B = 0)
/-- Extraction in a game hop: for checks anywhere, as a list or as a stricter verdict, and for proofs that the real verifier
reads after real proofs. -/
def HopAt : Prop := (∀ (α : Type) (X : Trier RG V S W P K α) (A : α → Prop), E.Pr ((A ·.1) <$> Γ.ideal true X) ≤ Γ.simExt E X +
    E.Pr ((fun r => A r.1.1 ∧ ∀ e ∈ r.1.2, Γ.Good r.2.simulated e.1.1 e.2) <$> Γ.ideal true (noted X))) ∧
  (∀ X : Trier RG V S W P K Prop, E.Pr (Prod.fst <$> Γ.ideal true X) ≤ Γ.simExt E X + E.Pr (Prod.fst <$> Γ.ideal true (Γ.strict X))) ∧
  ∀ (α : Type) (B : Asker RG V S W P α) (l : α → List (S × P)) (A : α → List Bool → Prop),
    let B' := B >>= fun a => A a <$> Ask.own (Γ.verifyAll (l a))
    let X := Γ.forget B >>= fun r => (r, ·) <$> checks (l r.1)
    E.Pr (Γ.real B >>= fun a => A a <$> Γ.verdicts (l a)) ≤ Γ.slack E B' + Γ.hit E B' + Γ.simExt E X +
      E.Pr ((fun r => A r.1.1.1 (r.1.2.map Prod.fst) ∧
        List.Forall₂ (fun x => Γ.Good (r.1.1.2.map Prod.fst) x.1) (l r.1.1.1) r.1.2) <$> Γ.ideal true X)
def CountAt : Prop := ∀ (α : Type) (o : G → Bool) t np nv ns q n m k, Γ.Lawful t np nv ns →
  (∀ B : World RG V α, Law.Calls Sum.isRight B q → (plain B : Trier RG V S W P K α).Fits q 0 0) ∧
  (∀ B : Asker RG V S W P α, B.Fits q n → Law.Calls (Ask.others o) B k → (Γ.forget B).Fits q n 0 ∧ (Γ.guessed B).Fits q n 0 ∧
    Law.Calls (Try.others o) (Γ.forget B) k ∧ Law.Calls Sum.isRight (Γ.real B) (q + np * n) ∧
    Law.Calls (Sum.elim o fun _ => false) (Γ.real B) k) ∧
  ∀ X : Trier RG V S W P K α, X.Fits q n m → Law.Calls (Try.others o) X k → (blind X).Fits q n m ∧ (noted X).Fits q n m ∧
    (Γ.strict X).Fits q n m ∧ (Γ.inline X).Fits (q + nv * m) n 0 ∧ ∀ watch, Law.Calls Sum.isRight (Γ.ideal watch X) (q + ns * n + nv * m) ∧
    Law.Calls (Sum.elim o fun _ => false) (Γ.ideal watch X) k ∧
    ∀ r ∈ (E.law (Γ.ideal watch X)).support, (r.2.asked.flatMap (Γ.guess r.2.sim)).length ≤ t * (q + nv * m)
/-- The hosts forward queries, so `Quantum.Serve` gives a circuit with no further query and with the hosts' own calls. -/
def LiftAt : Prop := ∀ (U α : Type) (o : G → Bool) (code : (c : G ⊕ Z) → Two RG V c → U) enc mid t np nv ns n m,
  let a := Sum.elim o fun _ : Z => true
  (∀ g, enc (.other g) = code (.inl g) ∧ mid (.other g) = code (.inl g)) → (∀ z, enc (.hash z) = code (.inr z) ∧ mid (.hash z) = code (.inr z)) →
  Quantum.Forwards (Ask.oracle o) a enc code Γ.realHost ∧ Quantum.Forwards (Ask.oracle o) (Try.oracle o) enc mid Γ.forgetHost ∧
  Quantum.Forwards (Try.oracle o) a mid code (Γ.idealHost false) ∧ (Γ.Lawful t np nv ns →
    (∀ (B : Asker RG V S W P α) L, Law.Calls (· matches .prove ..) B n → Law.Own (Ask.oracle o) a Γ.realHost B L (np * n) ∧
      Law.Own (Ask.oracle o) (Try.oracle o) Γ.forgetHost B L 0) ∧
    ∀ (X : Trier RG V S W P K α) u, Law.Calls (· matches .simulate _) X n → Law.Calls (· matches .check ..) X m →
      Law.Own (Try.oracle o) a (Γ.idealHost false) X u (ns * n + nv * m))
end
def Games : Prop := ∀ (G S W Z P K : Type) (RG : G → Type) (V : Z → Type) (rel : S → W → Prop) (Γ : System rel V P K)
  (E : Env (G ⊕ Z) (Two RG V)), PlainAt Γ E ∧ WatchAt (RG := RG) Γ ∧ OrderAt Γ E ∧ HopAt Γ E ∧ CountAt Γ E ∧ LiftAt (RG := RG) Γ
/-- `Γ'` keeps the counts and the bounds of `Γ`. -/
def Keeps {S W Z P K S' W' Z' P' K' : Type} {V : Z → Type} {V' : Z' → Type} {rel : S → W → Prop} {rel' : S' → W' → Prop}
    (Γ : System rel V P K) (ν : (z : Z) → PMF (V z)) (Γ' : System rel' V' P' K') (ν' : (z : Z') → PMF (V' z)) : Prop :=
  (∀ t np nv ns, Γ.Lawful t np nv ns → Γ'.Lawful t np nv ns) ∧ (∀ ε, Γ.Complete ν ε → Γ'.Complete ν' ε) ∧
  (∀ ε, Γ.Hides ν ε → Γ'.Hides ν' ε) ∧ (∀ ε, Γ.Sound ν ε → Γ'.Sound ν' ε) ∧ (∀ ε, Γ.SimSound ν ε → Γ'.SimSound ν' ε) ∧
  ∀ ε, Γ.Extracts ν ε → Γ'.Extracts ν' ε
def Moves : Prop := ∀ (S W Z P K : Type) (V : Z → Type) (rel : S → W → Prop) (Γ : System rel V P K) (ν : (z : Z) → PMF (V z)),
  (∀ (S' W' K' : Type) (rel' : S' → W' → Prop) (φ : Hom rel' rel) (key : W' → K') cut,
    (∀ s w, rel' s w → cut s (Γ.secret (φ.wit s w)) = key w) → Keeps Γ ν (Γ.comap φ key cut) ν) ∧
  ∀ (Z' : Type) (V' : Z' → Type) (ι : Into V V') (ν' : (y : Z') → PMF (V' y)),
    (∀ z, (ν' (ι.e z)).map (ι.m z) = ν z) → Keeps Γ ν (Γ.along ι) ν'
/-- Side by side the bounds add. Extraction holds for adversaries that do not read the guesses. -/
def Sums : Prop := ∀ (I : Type) [Fintype I] (S W Z P K : I → Type) (V : (i : I) → Z i → Type) (rel : (i : I) → S i → W i → Prop)
  (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) (ν : (i : I) → (z : Z i) → PMF (V i z)) t np nv ns,
  let ν' (z : Σ i, Z i) := ν z.1 z.2
  (∀ i, Nonempty (S i × W i) ∧ Nonempty (S i × P i) ∧ (Γ i).Lawful t np nv ns) → (pi Γ).Lawful t np nv ns ∧
  (∀ ε : I → ℕ → ℝ, ((∀ i, (Γ i).Complete (ν i) (ε i)) → (pi Γ).Complete ν' fun q => ∑ i, ε i q) ∧
    ((∀ i, (Γ i).Sound (ν i) (ε i)) → (pi Γ).Sound ν' fun q => ∑ i, ε i q)) ∧
  (∀ ε : I → ℕ → ℕ → ℝ, (∀ i, (Γ i).Hides (ν i) (ε i)) → (pi Γ).Hides ν' fun q n => ∑ i, ε i q n) ∧
  ∀ ε : I → ℕ → ℕ → ℕ → ℝ, ((∀ i, (Γ i).SimSound (ν i) (ε i)) → (pi Γ).SimSound ν' fun q n m => ∑ i, ε i q n m) ∧
    ((∀ i, (Γ i).Extracts (ν i) (ε i)) → ∀ (G α : Type) (RG : G → Type) (E : Env G RG) (X : Trier RG _ _ _ _ _ α) q n m,
      X.Fits q n m → X.Quiet → (pi Γ).simExt (rom E ν') X ≤ ∑ i, ε i q n m)
end Laws
end Vrf.Nizk
