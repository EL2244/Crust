import VrfRefine.AsconRing.Proof.Games
/-! # Pins: the games are played with the code, on random oracles -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Vrf.Ring Vrf.Ring.Code MeasureTheory
open Vrf.Core hiding table
variable {P Q : Type} {R : Q → Type} {M : Vrf.Core.Ring Q R} {w : Wire M} (c : w.Code)
/-- The scheme of the games runs the four parts of the code. -/
theorem ring_reads (O : P → Type) : let S := c.ring O
    S.keygen = sample c.keygen ∧ (∀ s x, S.eval s x = pure (c.eval s x)) ∧ (∀ s l x m a, S.prove s l x m a = sample (c.prove s l x m a)) ∧
    ∀ l x m π, S.verify l x m π = pure (c.verify l x m π) := ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
/-- Each game that is carried to the model is the game of the code. -/
theorem carries_reads {E} (h : w.Carries c E) (n b) : let S := (c.ring R).system n b; let S' := M.system n b
    (∀ T A, (c.ring R).wrong E (w.truth T) A ≤ M.wrong E T (w.claims A)) ∧ (∀ A, (c.ring R).exceeds E A ≤ M.exceeds E (w.claims A)) ∧
    (∀ T A, (c.ring R).hits E (T ∘ w.inp) A ≤ M.hits E T fun _ => w.claim <$> A ()) ∧
    (∀ A, S.chance E (c.ring R).gaps A ≤ S'.chance E M.gaps ((w.relay n b w.request).run A)) ∧
    (∀ A, S.chance E (c.ring R).forges A ≤ S'.chance E M.forges ((w.relay n b w.claim).run A)) ∧
    (∀ A, S.chance E (c.ring R).frames A ≤ S'.chance E M.frames ((w.relay n b w.frame).run A)) ∧
    ∀ A, S.real E A = S'.real E ((w.relay n b id).run A) := ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2 n).1 b⟩
/-- The mean over tables is the chance on random oracles with uniform answers. -/
theorem uniform_reads (ω) (p : Prog _ (Calls ω) Prop) :
    ∫ t, (Env.fixed t).Pr p ∂uniform ω = (Env.random fun y => unif (Calls ω y)).Pr p :=
  ((Proof.means _ (Calls ω)).2 (fun y => unif (Calls ω y)) p).2.symm
/-- An attacker on the crate's calls keeps its chance when it is run on the model's oracles. -/
theorem turned_reads (ω) (A : Unit → Prog _ (Calls ω) Prop) :
    (design.hashes Out).Pr (turned A ()) = (Env.random fun y => unif (Calls ω y)).Pr (A ()) := by
  rw [← uniform_reads, ← (mean_turn (keeps_turned A)).2]
  exact congrArg _ (funext fun t => by simp only [Vrf.Math.fixed_pr, Vrf.Math.fixed_via _ _ _ (fixed_backAt t)])
end VrfRefine.AsconRing
