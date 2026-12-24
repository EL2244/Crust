import FregeModP.SequentCalculus.Semantics
/-!
# Completeness at every depth

Cut on all variables. In each of the resulting cases the sequent fixes an assignment, and the rules evaluate a formula
that makes it true.
-/
namespace FregeModP.SequentCalculus
open ProofSystems WideFormula
variable {p d : ℕ} {V : Type} {A : WideFormula p V} {Γ Δ Γ' Δ' : List (WideFormula p V)} {s : Sequent p V}
  {premises : List (Sequent p V)}

def WideFormula.vars : WideFormula p V → List V
  | var v => [v]
  | .not A => A.vars
  | gate _ l => (l.map vars).flatten

def Shallow (d : ℕ) (s : Sequent p V) : Prop := ∀ A ∈ s.1 ++ s.2, A.depth ≤ d

/-- If the sequent has depth at most `d`, then it has a derivation of that depth. -/
def Provable (d : ℕ) (s : Sequent p V) : Prop :=
  Shallow d s → Derivable (fun premises s => Step premises s ∧ Shallow d s) s

theorem Provable.weaken (h : Provable d (Γ, Δ)) (left : Γ ⊆ Γ') (right : Δ ⊆ Δ') : Provable d (Γ', Δ') :=
  fun shallow => .infer ⟨.structural Γ Δ Γ' Δ' left right, shallow⟩ <| List.forall_mem_singleton.2 <|
    h fun A hA => shallow A (by grind)

/-- A rule, followed by weakening. The premises must be no deeper than the conclusion. -/
theorem Step.provable (step : Step premises (Γ, Δ))
    (h : Γ ⊆ Γ' ∧ Δ ⊆ Δ' ∧ ∀ t ∈ premises, Provable d t)
    (shallow : Shallow d (Γ, Δ) → ∀ t ∈ premises, Shallow d t := by
      simp [Shallow, or_imp, forall_and, depth] <;> grind) : Provable d (Γ', Δ') :=
  .weaken (fun hs => .infer ⟨step, hs⟩ fun t ht => h.2.2 t ht (shallow hs t ht)) h.1 h.2.1

/-- Suppose that a sequent has the variables of `A` that are true at `x` on its left, and the others on its right. It
is provable if `A` makes it true at `x`. -/
theorem provable_of_eval (x : V → Bool) (fixed : ∀ v ∈ A.vars, if x v then var v ∈ Γ else var v ∈ Δ)
    (holds : if A.eval x then A ∈ Δ else A ∈ Γ) : Provable d (Γ, Δ) := by
  induction A generalizing Γ Δ with rw [eval_eq_expected] at holds
  | var v => exact (Step.id (var v)).provable (by simp [vars, expected, eval] at *; grind)
  | not A ih =>
    rw [expected] at holds
    rw [vars] at fixed
    split at holds
    exacts [(Step.notR A Γ Δ).provable (by simp; grind), (Step.notL A Γ Δ).provable (by simp; grind)]
  | nil g =>
    obtain _ | _ | r := g <;> rw [expected] at holds
    · exact Step.orNil.provable (by simpa using holds)
    · exact Step.andNil.provable (by simpa using holds)
    · obtain rfl | ne := eq_or_ne r 0
      exacts [Step.modZero.provable (by simpa using holds), (Step.modNonzero r ne).provable (by simpa [ne] using holds)]
  | cons g A l ihA ihl =>
    have first := fun Γ' Δ' (left : Γ ⊆ Γ') (right : Δ ⊆ Δ') =>
      ihA (Γ := Γ') (Δ := Δ') fun v hv => by have := fixed v (by simp [vars, hv]); grind
    have rest := fun g Γ' Δ' (left : Γ ⊆ Γ') (right : Δ ⊆ Δ') =>
      ihl g (Γ := Γ') (Δ := Δ') fun v hv => by have := fixed v (by grind [vars]); grind
    clear ihA ihl fixed
    obtain _ | _ | r := g <;> split at holds <;> rw [expected] at *
    · exact (Step.orR A l Γ Δ).provable (by simp; grind)
    · exact (Step.orL A l Γ Δ).provable (by simp; grind)
    · exact (Step.andR A l Γ Δ).provable (by simp; grind)
    · exact (Step.andL A l Γ Δ).provable (by simp; grind)
    · exact (Step.modR r A l Γ Δ).provable (by simp; grind)
    · exact (Step.modL r A l Γ Δ).provable (by simp; grind)

/-- Every valid sequent is provable in the depth of its own formulas. -/
theorem Valid.provable (valid : Valid s) : Provable d s := by
  classical
  let all := (s.1 ++ s.2).flatMap vars
  suffices ∀ (uncut : List V) Γ Δ, s.1 ⊆ Γ → s.2 ⊆ Δ → (∀ v ∈ all, v ∈ uncut ∨ var v ∈ Γ ∨ var v ∈ Δ) →
      Provable d (Γ, Δ) from this all s.1 s.2 (by simp) (by simp) fun _ => .inl
  intro uncut
  induction uncut with intro Γ Δ left right covered
  | nil =>
    obtain ⟨⟨A, b⟩, mem, value⟩ := valid fun v => var v ∈ Γ
    rw [mem_clause] at mem
    have (v) (hv : v ∈ A.vars) := covered v (List.mem_flatMap.2 ⟨A, by grind, hv⟩)
    exact provable_of_eval (A := A) (fun v => var v ∈ Γ) (by grind) (by grind)
  | cons v uncut ih =>
    have ifTrue := ih (var v :: Γ) Δ (by grind) right (by grind)
    have ifFalse := ih Γ (var v :: Δ) left (by grind) (by grind)
    exact (Step.cut (var v) Γ Δ).provable (by simp [ifTrue, ifFalse])

end FregeModP.SequentCalculus
