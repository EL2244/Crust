import Vrf.Transparency.Quantum.Statement.Tested
import Vrf.Nizk.Statement.Sum
/-! # Several shapes of proof on one shared primitive

Each shape has random oracles of its own, and all shapes call the same oracles `C`, such as one ideal cipher. A statement of no
listed shape gets no proof, and nothing is accepted for it. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core
variable {S W C I α : Type} {VC : C → Type} {rel : S → W → Prop}

/-- A system for the statements `claim t`, with its simulator. `turn` puts the keys in the order of the circuit. -/
structure Part (rel : S → W → Prop) (VC : C → Type) : Type 1 where
  (St Z P : Type) (V : Z → Type) [fin : Fintype Z] [ne : Nonempty (St × P)] (law : (z : Z) → PMF (V z)) (r : St → W → Prop)
  (Γ : System r (Two VC V) P Unit) (T : Tester St W P (Two VC V)) (claim : St → S) (turn : St → W ≃ W)
  iff : ∀ t w, r t (turn t w) ↔ rel (claim t) w
attribute [instance] Part.fin Part.ne
/-- A system given by its prover and verifier. Its simulator is a `Tester`, so the other fields are empty. -/
def bare {Z P : Type} {V : Z → Type} (rel : S → W → Prop) (prove : S → W → Prog Z V (Option P)) (verify : S → P → Prog Z V Bool) :
    System rel V P Unit :=
  { prove, verify, once := False, σ := Unit, start := (), set _ _ := none, simulate _ u := pure (none, u), secret _ := ()
    guess _ _ := [], extract _ _ _ := none }
namespace Part
variable (A : I → Part rel VC)
abbrev Ans := Two VC (All fun i => (A i).V)
/-- The part that serves a statement. -/
def spot (s : S) : Option (Σ i, (A i).St) := if h : ∃ x : Σ i, (A i).St, (A x.1).claim x.2 = s then some h.choose else none
/-- Code of a part, on all oracles. -/
def up (i : I) (p : Prog _ (Two VC (A i).V) α) : Prog _ (Ans A) α :=
  p.via fun | .inl c => call (R := Ans A) (.inl c) | .inr z => call (R := Ans A) (.inr ⟨i, z⟩)
def system : System rel (Ans A) (Σ i, (A i).P) Unit := bare rel
  (fun s w => (spot A s).elim (pure none) fun x => Option.map (Sigma.mk x.1) <$> up A x.1 ((A x.1).Γ.prove x.2 ((A x.1).turn x.2 w)))
  fun s π => (spot A s).elim (pure false) fun x => (pick x.1 π).elim (pure false) fun π => up A x.1 ((A x.1).Γ.verify x.2 π)
/-- Each part's simulator answers at its own oracles. -/
def tester : Tester S W (Σ i, (A i).P) (Ans A) where
  σ := (i : I) → (A i).T.σ
  start i := (A i).T.start
  simulate s u := (spot A s).elim (pure (none, u)) fun x =>
    (fun r => (r.1.map (Sigma.mk x.1), Function.update u x.1 r.2)) <$> up A x.1 ((A x.1).T.simulate x.2 (u x.1))
  guess u
    | .inl _ => none
    | .inr ⟨i, z⟩ => ((A i).T.guess (u i) (.inr z)).bind fun y =>
        if spot A ((A i).claim y.1) = some ⟨i, y.1⟩ then some ((A i).claim y.1, ((A i).turn y.1).symm y.2) else none
  set u b | .inl _ => none | .inr ⟨i, z⟩ => (A i).T.set (u i) b (.inr z)
/-- The shared oracles, and random oracles beside them. -/
def env (E : Env C VC) : Env _ (Ans A) := beside E (.random fun z => (A z.1).law z.2)
def alone (a : Part rel VC) (E : Env C VC) : Env _ (Two VC a.V) := beside E (.random a.law)
/-- The simulator leaves the shared oracles alone, and the prover and the simulator call them at most `k` times. -/
structure Shares (a : Part rel VC) (k : ℕ) : Prop where
  set : ∀ u b c, a.T.set u b (.inl c) = none
  prove : ∀ t w, Law.Calls Sum.isLeft (a.Γ.prove t w) k
  simulate : ∀ t u, Law.Calls Sum.isLeft (a.T.simulate t u) k
end Part

/-- **The errors add up.** Against hiding, the shared calls of the other shapes' proofs count as classical queries. -/
def SharedJoins : Prop := ∀ (S W C I : Type) [Fintype I] (VC : C → Type) [∀ c, Nonempty (VC c)] (rel : S → W → Prop) (A : I → Part rel VC) (E : Env C VC),
  (∀ ε : I → _, (∀ i, Sound (A i).Γ ((A i).alone E) (ε i)) → Sound (Part.system A) (Part.env A E) fun q d h => ∑ i, ε i q d h) ∧
  (∀ keep k (ε : I → _), (∀ i, (A i).Shares k ∧ Hides (A i).Γ (A i).T ((A i).alone E) keep (ε i)) →
    Hides (Part.system A) (Part.tester A) (Part.env A E) keep fun q d h n => ∑ i, ε i q d (h + n * k) n) ∧
  ∀ np nv ns, (∀ i, Lawful (A i).Γ (A i).T np nv ns) → Lawful (Part.system A) (Part.tester A) np nv ns
end Vrf.Transparency.Post
