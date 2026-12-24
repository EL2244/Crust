import Choiceless.Definitions
/-! A program may ignore some of the relations of its input. -/
namespace Choiceless
noncomputable section

variable {τ σ δ : Vocabulary}

/-- The same symbol, over a larger vocabulary. -/
def Static.lift : {j : ℕ} → Static τ j → Static (τ.sum σ) j
  | _, zero => zero
  | _, one => one
  | _, atoms => atoms
  | _, pair => pair
  | _, union => union
  | _, theUnique => theUnique
  | _, card => card
  | _, eq => eq
  | _, mem => mem
  | _, rel R => rel (.inl R)
  | _, not => not
  | _, and => and
  | _, or => or

def Term.lift : {n : ℕ} → Term τ δ n → Term (τ.sum σ) δ n
  | _, var v => var v
  | _, static F args => static F.lift fun i => (args i).lift
  | _, dynamic F args => dynamic F fun i => (args i).lift
  | _, comprehension body range guard => comprehension body.lift range.lift guard.lift

def Rule.lift : {n : ℕ} → Rule τ δ n → Rule (τ.sum σ) δ n
  | _, skip => skip
  | _, assign F args t => assign F (fun i => (args i).lift) t.lift
  | _, ifThenElse guard yes no => ifThenElse guard.lift yes.lift no.lift
  | _, forAll range body => forAll range.lift body.lift

def Program.lift (P : Program τ) : Program (τ.sum σ) :=
  have := P.finite
  { dynamic := P.dynamic, halt := P.halt, output := P.output, rule := P.rule.lift }

/-- The structure without the symbols of `σ`. -/
abbrev FinStructure.reduct (𝔄 : FinStructure (τ.sum σ)) : FinStructure τ :=
  { Elem := 𝔄.Elem, interpretation := (FirstOrder.Language.LHom.sumInl (L' := σ)).reduct 𝔄.Elem }

variable (𝔄 : FinStructure (τ.sum σ))

theorem Term.value_lift (S : State δ 𝔄.Elem) {n : ℕ} (t : Term τ δ n) (α : Fin n → HF 𝔄.Elem) :
    t.lift.value 𝔄 S α = t.value 𝔄.reduct S α := by
  induction t with
  | var v => rfl
  | static F args ih => simp only [lift, value, ih]; cases F <;> rfl
  | dynamic F args ih => simp only [lift, value, ih]
  | comprehension body range guard ihb ihr ihg => simp only [lift, value, ihb, ihr, ihg]

theorem Rule.updates_lift (S : State δ 𝔄.Elem) {n : ℕ} (R : Rule τ δ n) (α : Fin n → HF 𝔄.Elem) :
    R.lift.updates 𝔄 S α = R.updates 𝔄.reduct S α := by
  induction R <;> simp only [lift, updates, Term.value_lift, *]

theorem Program.accepts_lift (P : Program τ) : P.lift.Accepts 𝔄 ↔ P.Accepts 𝔄.reduct := by
  have same (i : ℕ) : P.lift.state 𝔄 i = P.state 𝔄.reduct i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [state, state, ih]; exact congrArg _ (P.rule.updates_lift 𝔄 _ _)
  simp only [Accepts, HaltsAt, InRun, IsTrue, same]
  rfl

end
end Choiceless
