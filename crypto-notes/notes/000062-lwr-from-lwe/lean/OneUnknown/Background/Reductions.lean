import OneUnknown.Background.Arithmetic
import OneUnknown.Background.Expectations

/-!
# Working with reductions

Reductions compose. Most of ours only transform the instance, and lose as much as the statistical distance between what
they make and what the solver expects.
-/

noncomputable section
namespace OneUnknown

variable {X Y X' Y' X'' Y'' : Type} {δ δ' : ℝ}

/-! ## Advantages -/

/-- The probability that `D` accepts `x`. -/
def accepts (D : Solver X Bool) (x : X) : ℝ := (D x).mass true

theorem accepts_nonneg (D : Solver X Bool) (x : X) : 0 ≤ accepts D x := Law.mass_nonneg _ _

theorem accepts_le_one (D : Solver X Bool) (x : X) : accepts D x ≤ 1 := Law.mass_le_one _ _

theorem ex_accepts_nonneg (μ : Law X) (D : Solver X Bool) : 0 ≤ μ.ex (accepts D) := (μ.bind D).mass_nonneg true

theorem ex_accepts_le_one (μ : Law X) (D : Solver X Bool) : μ.ex (accepts D) ≤ 1 := (μ.bind D).mass_le_one true

theorem distinguish_eq (real random : Law X) (D : Solver X Bool) :
    distinguish real random D = |real.ex (accepts D) - random.ex (accepts D)| := rfl

/-- Draw a secret `s` from `σ` and an instance from `μ s`. The decision problem is to tell the instance from uniform. -/
def decision [Finite X] [Nonempty X] (σ : Law Y) (μ : Y → Law X) : Problem X Bool := versusUniform (σ.bind μ)

/-- The search problem is to find the secret. -/
def search (σ : Law Y) (μ : Y → Law X) : Problem X Y := fun D => 𝔼 s ← σ, ((μ s).bind D).mass s

variable [Data X] [Data Y] [Data X'] [Data Y'] [Data X''] [Data Y'']
  {O : Problem X'' Y''} {P : Problem X' Y'} {Q : Problem X Y} {q c c' k k' N N' : ℕ} {bound bound' : ℝ → ℝ}

namespace Reduces

/-- A reduction with one program. -/
theorem intro (W : Solver X Y → Solver X' Y') (efficient : Program q W k c)
    (advantage : ∀ D ε, P (W D) ≤ ε → Q D ≤ bound ε) :
    Reduces P Q ⟨q, c, k, 1⟩ bound :=
  ⟨fun _ => W, fun _ => efficient, fun D ε h => advantage D ε (h 0)⟩

theorem mono (h : Reduces P Q ⟨q, c, k, N⟩ bound) (steps : c ≤ c') (le : ∀ ε, bound ε ≤ bound' ε) :
    Reduces P Q ⟨q, c', k, N⟩ bound' :=
  let ⟨W, efficient, advantage⟩ := h
  ⟨W, fun i => (efficient i).mono le_rfl steps, fun D ε h => (advantage D ε h).trans (le ε)⟩

/-- An advantage is never negative, so two bounds need only be compared at `ε ≥ 0`. -/
theorem mono_of_nonneg [NeZero N] {real random : Law X'} (h : Reduces (distinguish real random) Q ⟨q, c, k, N⟩ bound)
    (steps : c ≤ c') (le : ∀ ε, 0 ≤ ε → bound ε ≤ bound' ε) :
    Reduces (distinguish real random) Q ⟨q, c', k, N⟩ bound' :=
  let ⟨W, efficient, advantage⟩ := h
  ⟨W, fun i => (efficient i).mono le_rfl steps,
    fun D ε h => (advantage D ε h).trans (le ε ((abs_nonneg _).trans (h (0 : Fin N))))⟩

/-- Reductions compose, and so do their bounds. -/
theorem comp (first : Reduces O P ⟨q, c', k', N'⟩ bound') (second : Reduces P Q ⟨q, c, k, N⟩ bound) :
    Reduces O Q ⟨q, c' + k' * c, k' * k, N' * N⟩ fun ε => bound (bound' ε) := by
  obtain ⟨V, hV, first⟩ := first
  obtain ⟨W, hW, second⟩ := second
  refine ⟨fun i D => V (finProdFinEquiv.symm i).1 (W (finProdFinEquiv.symm i).2 D), fun i => (hV _).substitute (hW _),
    fun D ε h => second D _ fun j => first _ ε fun i => ?_⟩
  simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv (i, j))

/-- The usual case, in which the first reduction is one program with one call. -/
theorem trans (first : Reduces O P ⟨q, c', 1, 1⟩ bound') (second : Reduces P Q ⟨q, c, k, N⟩ bound) :
    Reduces O Q ⟨q, c' + c, k, N⟩ fun ε => bound (bound' ε) := by
  simpa only [one_mul] using first.comp second

/-- The case in which the second is. -/
theorem trans' (first : Reduces O P ⟨q, c', 1, N⟩ bound') (second : Reduces P Q ⟨q, c, 1, 1⟩ bound) :
    Reduces O Q ⟨q, c' + c, 1, N⟩ fun ε => bound (bound' ε) := by
  simpa only [one_mul, mul_one] using first.comp second

/-- A map that takes real instances nearly to real ones, and random instances nearly to random ones. -/
theorem of_close {real random : Law X'} {real' random' : Law X} (T : X' → Law X) (efficient : Runs q T c)
    (onReal : Close δ (real.bind T) real') (onRandom : Close δ' (random.bind T) random') :
    Reduces (distinguish real random) (distinguish real' random') ⟨q, c, 1, 1⟩ fun ε => ε + δ + δ' := by
  refine .intro (fun D x => (T x).bind D) (efficient.program.andThen .call) fun D ε h => ?_
  have h := abs_le.1 (show |((real.bind T).bind D).pr _ - ((random.bind T).bind D).pr _| ≤ ε from h)
  have onReal := abs_le.1 (onReal.bind_left D (· = true))
  have onRandom := abs_le.1 (onRandom.bind_left D (· = true))
  show |(real'.bind D).pr _ - (random'.bind D).pr _| ≤ _
  exact abs_le.2 ⟨by linarith [h.1, onReal.2, onRandom.1], by linarith [h.2, onReal.1, onRandom.2]⟩

/-- A map that takes real instances to real ones, and random instances to random ones. -/
theorem of_eq {real random : Law X'} {real' random' : Law X} (T : X' → Law X) (efficient : Runs q T c)
    (onReal : real.bind T = real') (onRandom : random.bind T = random') :
    Reduces (distinguish real random) (distinguish real' random') ⟨q, c, 1, 1⟩ fun ε => ε := by
  simpa only [add_zero] using of_close T efficient (.of_eq onReal le_rfl) (.of_eq onRandom le_rfl)

/-- The triangle inequality for advantages. -/
theorem triangle {μ₀ μ₁ μ₂ : Law X} (first : Reduces P (distinguish μ₀ μ₁) ⟨q, c, k, N⟩ bound)
    (second : Reduces P (distinguish μ₁ μ₂) ⟨q, c, k, N'⟩ bound') :
    Reduces P (distinguish μ₀ μ₂) ⟨q, c, k, N + N'⟩ fun ε => bound ε + bound' ε := by
  obtain ⟨V, hV, first⟩ := first
  obtain ⟨W, hW, second⟩ := second
  refine ⟨Fin.append V W, Fin.addCases (by simpa using hV) (by simpa using hW), fun D ε h => ?_⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (first D ε fun i => by simpa using h (Fin.castAdd N' i))
    (second D ε fun i => by simpa using h (Fin.natAdd N i)))

end Reduces

/-! ## Decision and search together -/

variable [Finite X] [Nonempty X] [Finite X'] [Nonempty X'] [Finite X''] [Nonempty X'']

/-- A reduction for decision and for search, with one call, `c` steps and the bound `ε + δ`. -/
structure ReducesBoth (σ' : Law Y') (μ' : Y' → Law X') (σ : Law Y) (μ : Y → Law X) (q c : ℕ) (δ : ℝ) : Prop where
  decision : Reduces (decision σ' μ') (decision σ μ) ⟨q, c, 1, 1⟩ fun ε => ε + δ
  search : Reduces (search σ' μ') (search σ μ) ⟨q, c, 1, 1⟩ fun ε => ε + δ

namespace ReducesBoth
variable {σ : Law Y} {μ : Y → Law X} {σ' : Law Y'} {μ' : Y' → Law X'} {σ'' : Law Y''} {μ'' : Y'' → Law X''}

theorem mono (h : ReducesBoth σ' μ' σ μ q c δ) (steps : c ≤ c') (le : δ ≤ δ') : ReducesBoth σ' μ' σ μ q c' δ' :=
  ⟨h.decision.mono steps fun _ => by linarith, h.search.mono steps fun _ => by linarith⟩

theorem trans (first : ReducesBoth σ'' μ'' σ' μ' q c' δ') (second : ReducesBoth σ' μ' σ μ q c δ) :
    ReducesBoth σ'' μ'' σ μ q (c' + c) (δ' + δ) :=
  ⟨by simpa only [add_assoc] using first.decision.trans second.decision,
    by simpa only [add_assoc] using first.search.trans second.search⟩

/-- A map that keeps the secret, and takes uniform instances to uniform ones. -/
theorem of_close {μ' : Y → Law X'} (T : X' → Law X) (efficient : Runs q T c)
    (onReal : ∀ s, Close δ ((μ' s).bind T) (μ s)) (onRandom : (unif X').bind T = unif X) :
    ReducesBoth σ μ' σ μ q c δ where
  decision := (Reduces.of_close (real := σ.bind μ') T efficient (.bind σ onReal) (.of_eq onRandom le_rfl)).mono le_rfl
    fun _ => (add_zero _).le
  search := .intro (fun D x => (T x).bind D) (efficient.program.andThen .call) fun D ε h =>
    calc 𝔼 s ← σ, ((μ s).bind D).mass s
      _ ≤ 𝔼 s ← σ, ((((μ' s).bind T).bind D).mass s + δ) := σ.ex_mono fun s => ((onReal s).bind_left D).symm.pr_le _
      _ ≤ ε + δ := by rw [Law.ex_add, Law.ex_const]; exact add_le_add h le_rfl

end ReducesBoth
end OneUnknown
