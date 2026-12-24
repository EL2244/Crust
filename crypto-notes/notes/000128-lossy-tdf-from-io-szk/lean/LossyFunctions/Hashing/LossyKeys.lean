import LossyFunctions.Definitions
import Shared.Cryptography.Basic

/-!
# A lossy key is collision resistant

A collision would show that the key is not injective, and so would tell the two modes apart.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Shared

/-- A reduction may add polynomially many gates and a negligible error. -/
theorem polynomially_of_reduction {P Q : ℕ → ℕ → ℝ → Prop} {t : ℕ → ℕ} {δ : ℕ → ℝ} (secure : Polynomially P)
    (gates : PolyBounded t) (error : Negligible δ)
    (reduction : ∀ᶠ n in atTop, ∀ S ε, P n (S + t n) ε → Q n S (ε + δ n))
    (hP : Monotonic P := by monotonic) (hQ : Monotonic Q := by monotonic) : Polynomially Q :=
  (secure.and error.polynomially).of_reduces <|
    .linear (hP.and (monotonic_le δ)) hQ (.const 1) gates (.const 2) <| reduction.mono fun n reduction S ε _ h =>
      hQ (reduction S ε (by simpa using h.1)) le_rfl (by push_cast; linarith [h.2])

/-- The distinguisher runs the attacker and checks its answer. -/
theorem collisionResistant_of_indist {K X Y : Type} [Bits K] [Bits X] [DecidableEq X] [DecidableEq Y] {μ ν : Law K}
    {f : K → X → Y} {S t : ℕ} {ε : ℝ} (hidden : μ ≈[S + t, ε] ν)
    (check : HasCirc (fun p : K × X × X => if p.2.1 ≠ p.2.2 ∧ f p.1 p.2.1 = f p.1 p.2.2 then (1 : F2) else 0) t) :
    CollisionResistant ν f S (ε + μ.pr fun key => ¬ Injective (f key)) := by
  intro A hA
  have close := hidden _ ((check.comp ((IsProj.id.hasCirc (s := 0)).prodMk hA)).mono (by omega))
  have rare := μ.pr_mono (E := fun key => (A key).1 ≠ (A key).2 ∧ f key (A key).1 = f key (A key).2)
    (E' := fun key => ¬ Injective (f key)) fun _ collision injective => collision.1 (injective collision.2)
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at close
  linarith [(abs_le.1 close).1]

theorem IsLossyFunction.collisionResistant {F : ∀ n, TwoModes n} {r : ℕ → ℝ} (h : IsLossyFunction F r) :
    Polynomially fun n => CollisionResistant (F n).lossy (F n).eval := by
  have length := h.lossy_samplable.length
  obtain ⟨t, gates, check⟩ : PolySize fun n (p : Str (F n).keyLength × Str n × Str n) =>
      if p.2.1 ≠ p.2.2 ∧ (F n).eval p.1 p.2.1 = (F n).eval p.1 p.2.2 then (1 : F2) else 0 :=
    Efficient.polySize (by efficient [h.eval_efficient.call₂])
  exact polynomially_of_reduction h.hidden gates h.one_to_one <| .of_forall fun n _ _ hidden =>
    collisionResistant_of_indist hidden (check n)

end LossyFunctions
