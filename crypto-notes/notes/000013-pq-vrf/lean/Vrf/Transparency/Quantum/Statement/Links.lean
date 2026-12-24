import Vrf.Transparency.Quantum.Statement.Lifts
import Vrf.Transparency.Quantum.Statement.Prp
import Vrf.Transparency.Statement.Rotatable
/-! # The assumption with tests, from the game with none and from a pseudorandom permutation -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom
section
variable {G X U Y Key Pub Z : Type} {R : G → Type} {V : Z → Type} (L : Labelling R U Y Key Pub)
/-- A test is answered by checking whether the key opens the public key. -/
def opened (D : Prober _ (Hashes R X U V) X Y Key Pub Prop) : Teller R X U Y Pub V Prop := Prod.fst <$> D.serve (fun
  | .inl (.pass c), s => (·, s) <$> call (Tell.pass c)
  | .inl .pub, _ => (fun p => (p, some p)) <$> call Tell.pub
  | .inl (.label x), _ => do let p : Pub ← call Tell.pub; (·, some p) <$> call (Tell.label x)
  | .inr k, s => pure (s.any (L.opens · k), s)) none
end
/-- **Tests add nothing but the cost of the checks,** the chance of a second key, and that of a stray key. -/
def Opened : Prop := ∀ (G X U Y Key Pub Z : Type) (R : G → Type) (V : Z → Type) [∀ g, Nonempty (R g)] [Nonempty U] [∀ z, Nonempty (V z)]
    [Nonempty Y] [Nonempty Pub] (L : Labelling R U Y Key Pub) (D : Prober _ (Hashes R X U V) X Y Key Pub Prop),
  (∀ W j ε, Math.Steady W → L.Stray ε → |fresh L W j D| ≤ |L.fresh W j (opened L D)| + lonely L W j + ε) ∧
  (∀ (o : _ → Bool) j q d h, Counted Prober.oracle (toMark o false) j q d h D →
    Counted (· matches .pass _) (fun | .pass c => o c | _ => false) j q d h (opened L D)) ∧
  ∀ m, Law.Calls (toMark (fun _ => false) true) D m → Law.Calls (· matches .label _) (opened L D) m

section
variable {X Z Key S B : Type} {V : Z → Type} [AddCommGroup B] [Fintype S] [Nonempty S] (p : Block.Padding X B)
/-- `Block.reduction`, which passes tests on once the public key is made. -/
def ciphered (D : Prober _ (Hashes (fun _ : S => B) X B V) X B Key (Block.Pub S B) Prop) :
    Prog (((S ⊕ X) ⊕ Z) ⊕ B ⊕ Key) (Two (Hashes (fun _ : S => B) X B V) (Two (fun _ => B) fun _ => Bool)) Prop :=
  let pub (a : Option (Block.Pub S B)) :
      Prog (((S ⊕ X) ⊕ Z) ⊕ B ⊕ Key) (Two (Hashes (fun _ : S => B) X B V) (Two (fun _ => B) fun _ => Bool)) (Block.Pub S B) :=
    a.elim (do
      let s ← sample (unif S); let β : B ← call (Sum.inl (Sum.inl (Sum.inl s)))
      let c₀ : B ← call (Sum.inr (Sum.inl (p.r₀ + β))); let c₁ : B ← call (Sum.inr (Sum.inl (p.r₁ + β)))
      pure ⟨s, c₀, c₁, β⟩) pure
  Prod.fst <$> D.serve (fun
    | .inl (.pass c), a => (·, a) <$> call (Sum.inl c)
    | .inl .pub, a => (fun r => (r, some r)) <$> pub a
    | .inl (.label x), a => do let r ← pub a; let y : B ← call (Sum.inr (Sum.inl (p.pad x + r.β))); pure (y, some r)
    | .inr k, a => (·, a) <$> if a.isSome then call (Sum.inr (Sum.inr k)) else pure false) none
end
/-- **One generation of the AES form is the PRP game,** with tests and without, and the reduction keeps the count of tests. Its calls
under the key are classical, and so it is also counted where they need not be. -/
def BlockLink : Prop := ∀ (X Z Key S B : Type) (V : Z → Type) [AddCommGroup B] [Fintype B] [Fintype Key] [Nonempty Key] [Fintype S]
    [Nonempty S] [∀ z, Nonempty (V z)] (E : Key → Equiv.Perm B) (p : Block.Padding X B) (H : Env S fun _ => B) (E₀ : Env Z V) (j : ℕ),
  let W := world H (fun x => .pure (p.pad x)) E₀
  (∀ D, (Block.labelling E p).fresh W j D = Core.prp W (fun k x => pure (E k x)) (Block.reduction p D)) ∧
  ∀ D, fresh (Block.labelling E p) W j D = prp W (fun k => E k) (ciphered p D) ∧
    (∀ i q d h, Counted Prober.oracle Sum.isRight i q d h D →
      Counted (fun | .inr (.inl _) => false | _ => true) (· matches .inr (.inr _)) i q d h (ciphered p D) ∧
      Counted all (· matches .inr (.inr _)) i q d h (ciphered p D)) ∧
    ∀ m, Law.Calls (toMark (fun _ => false) true) D m → Law.Calls (· matches .inr (.inl _)) (ciphered p D) (m + 2)
end Vrf.Transparency.Post
