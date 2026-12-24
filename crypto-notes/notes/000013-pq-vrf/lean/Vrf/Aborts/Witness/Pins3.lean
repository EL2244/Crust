import Vrf.Aborts.Statement
/-! # Pin: the quantum bound, written out -/
noncomputable section
namespace Vrf.Aborts.Witness
open Classical Common Quantum Core Qrom

/-- With no first step, the claim gives this bound at any number of quantum queries. -/
def Deep : Prop := Aborts.Claim → ∀ (Z X Y Req S Vd : Type) (V : Z → Type) [Fintype Y] [Nonempty Y] (point : Req → S → X)
  (shown : Vd → Bool) (E : Env Z V) (p : Player V X Y Req Vd) (F G : Prover Y Req S Vd) (e η₁ η₂ : ℝ) (hidden : Finset Vd) (q d h n : ℕ),
  Tabled E all → (∀ v, ¬ shown v → v ∈ hidden) → Counted (fun c => !c matches .attempt _) (· matches .hash _) 1 q d h p →
  Law.Calls (· matches .attempt _) p n → 0 ≤ e → 0 ≤ η₁ → 0 ≤ η₂ →
  Only (fun r => Spread ((G.start r).map (point r)) e ∧ statDist (F.start r) (G.start r) ≤ η₁ ∧
    ∀ y a, statDist (F.verdict r y a) (G.verdict r y a) ≤ η₂) p →
  let sim := G.joint point shown
  |real point E (pure ()) (fun _ => p) F - simulated E (pure ()) (fun _ => p) sim| ≤
    (η₁ + η₂) * attempts E (pure ()) (fun _ => p) sim + 3 * √((work q d h + n) * (2 * hidden.card + 1) * n * e)
theorem deep : Deep := fun c Z X Y Req S Vd V _ _ point shown E p F G e η₁ η₂ hidden q d h n a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => by
  have := (c Z X Y Req S Vd Unit V point shown E (pure ()) (fun _ => p) F G (G.joint point shown) (fun _ => True) (fun _ => e) e η₁ η₂
    hidden q d h n a₁ a₂ (fun _ => by convert a₃ using 2 <;> rename_i c <;> cases c <;> rfl)
    (fun _ => by convert a₄ using 2) a₅ a₆ a₇ (by simp) fun _ _ => by simpa only [and_true] using a₈).1
  simpa only [not_true, Set.ofPred_false, Core.mass, MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_add] using this
end Vrf.Aborts.Witness
