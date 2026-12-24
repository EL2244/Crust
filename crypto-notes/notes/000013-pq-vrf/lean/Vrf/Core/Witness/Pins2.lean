import Vrf.Core.Proof.PinsBase
import Vrf.Core.Statement.Laws
import Vrf.Core.Statement.PinsScheme
/-! # Pins: missing outputs of tags, lasting users, δ, costs and forks -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum

/-- The verifier refuses each proof and keeps the link. At the input 7 there is no output, so verdict and output agree. -/
def NoOutput : Prop := let T : Tag Empty Nothing := { pad with verify := fun v _ _ => pure ((none, 6), some v) }
  T.gapAt .closed [] = 0 ∧ T.gapAt .closed [(7, false)] = 1
theorem noOutput : NoOutput := by
  refine ⟨?_, ?_⟩ <;> simp [Tag.gapAt, pr_one, pr_zero, elim_pure]
/-- A proof of a lasting VRF opens its own input alone, δ has no sign, the ideal game shows the gaps that the simulator names, costs count
all calls, and the law on forks covers tags. -/
def Wrappers : Prop := ∀ (Q : Type) (R : Q → Type) (E : Env Q R),
  (∀ (S : Scheme Q R) n c a x x', ¬ (S.lasting n c a).shows x x' ∧ ∀ X, x ∈ (S.lasting n c a).theft X) ∧
  (∀ (S : System Q R) (M : S.Sim) μ, (∀ A, M.delta E μ A = |E.Pr ((M.game μ).run A ()) - S.real E A|) ∧
    ∀ e s, M.defined e s.1 = pure false → (M.game μ).host (.inr (.output e)) s = pure (none, s)) ∧
  (∀ (S : Scheme Q R) k w, S.Costs k w → Law.Calls (fun _ => true) S.keygen k ∧ ∀ pk sk x a,
    Law.Calls (fun _ => true) (S.eval pk sk x) w ∧ Law.Calls (fun _ => true) (S.prove pk sk x a) w) ∧
  (Laws.ForksAreWrong → Tabled E (fun _ => true) → ∀ (T : Tag Q R) t A, T.forks E A ≤ T.wrong E t A)
theorem wrappers : Wrappers := fun Q R E =>
  ⟨fun _ _ _ _ _ _ => ⟨id, fun _ => trivial⟩, fun _ M _ => ⟨fun _ => abs_sub_comm .., fun e s h => by
    simp only [System.Sim.game, h]; rfl⟩, fun _ _ _ h => ⟨h.1, fun pk sk x a => ⟨(h.2 pk sk x).1, (h.2 pk sk x).2 a⟩⟩,
    fun h t => (h Q R E t).2.1⟩
end Vrf.Core.Pins
