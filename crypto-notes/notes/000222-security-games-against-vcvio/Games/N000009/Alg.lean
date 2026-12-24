import OneRound.Oracle
import Games.Dice
/-! Note 000009's oracle algorithms are the programs without coins; its `Pr` is the uniform law. -/
open Sylvanite OneRound
namespace Games.N000009
variable {X α β : Type} {Y : X → Type}

/-- An algorithm as a program that rolls no dice. -/
def up : Alg Y α → Dice X Y α
  | .ret a => .pure a
  | .ask x k => .query x fun y => up (k y)

theorem up_bind (A : Alg Y α) (f : α → Alg Y β) : up (A.bind f) = (up A).bind fun a => up (f a) := by
  induction A <;> simp_all [up, Alg.bind, Faest.Prog.bind]

theorem up_det (A : Alg Y α) : (dice (up A)).Det := by
  induction A with
  | ret a => exact .pure a
  | ask x k ih => exact .query _ _ ih

/-- Each program without coins is exactly one algorithm. -/
theorem det_iff (c : Comp X Y α) : c.Det ↔ ∃! A : Alg Y α, dice (up A) = c := by
  have inj : ∀ A B : Alg Y α, dice (up A) = dice (up B) → A = B := fun A => by
    induction A with
    | ret a => rintro (b | _) h <;> cases h; rfl
    | ask x k ih =>
      rintro (_ | ⟨x', k'⟩) h
      · cases h
      · simp only [up, dice, Comp.query.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact congrArg _ (funext fun y => ih y _ (congrFun (eq_of_heq h) y))
  refine ⟨fun h => ?_, fun ⟨A, h, _⟩ => h ▸ up_det A⟩
  suffices ∃ A : Alg Y α, dice (up A) = c from let ⟨A, e⟩ := this; ⟨A, e, fun B e' => inj _ _ (e'.trans e.symm)⟩
  induction h with
  | pure a => exact ⟨.ret a, rfl⟩
  | query x k _ ih => choose f hf using ih; exact ⟨.ask x f, congrArg (Comp.query x) (funext hf)⟩

/-- `run` is `eval`. -/
theorem run_eq (O : ∀ x, Y x) (A : Alg Y α) : (dice (up A)).eval O = PMF.pure (A.run O) := by
  induction A <;> simp_all [up, dice, Comp.eval, Alg.run]

/-- `Queries` is `QBound`. -/
theorem queries_iff (A : Alg Y α) (n : ℕ) : A.Queries n ↔ (dice (up A)).QBound n := by
  refine Iff.trans ?_ (dice_cost (fun _ => true) (up A) n)
  induction A generalizing n with
  | ret a => exact .rfl
  | ask x k ih => cases n <;> simp [Alg.Queries, up, Faest.Prog.AtMost, ih]

/-- `Pr` is the probability under Mathlib's uniform `PMF`. -/
theorem pr_eq {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) :
    OneRound.Pr p = (Sylvanite.Pr (PMF.uniformOfFintype Ω) p).toReal := by
  classical
  rw [Pr_eq_card, Sylvanite.Pr, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp [Fintype.card_subtype]

end Games.N000009
