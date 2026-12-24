import ApproximateObfuscation.Construction
import Shared.Probability.Part

/-!
# From a circuit to seven services

The extractor calls a service by running the circuit with the right selector. The paper draws fresh padding for each call. We
draw it once, so that the circuit offers seven ordinary functions. By Markov's inequality this costs only a constant factor in
the error rate.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

variable {n : ℕ} {K : Type}

/-- The services that any function `g` offers, when the padding is taken from `pad`. -/
def Services.ofFunction (g : Query n → Answer n K) (pad : Arguments n) : Services n K where
  perm x := (g ((0, 0, 0), pad.1, (x, pad.2.1.2), pad.2.2)).1
  lab₁ v := (g ((0, 0, 1), v, pad.2)).1
  lab₂ v := (g ((0, 1, 0), v, pad.2)).1
  add u := (g ((0, 1, 1), pad.1, u, pad.2.2)).1
  hom v := (g ((1, 0, 0), v, pad.2)).2.1
  mask p := (g ((1, 0, 1), pad.1, pad.2.1, p)).2.2
  key p := (g ((1, 1, 0), pad.1, pad.2.1, p)).2.2

variable [AddCommGroup K]

/-- On a *uniform* argument, each service errs with probability at most `ε`. Nothing is known about any other argument. -/
structure Services.Accurate (C : Services n K) (s : Secrets n) (k : K) (ε : ℝ) : Prop where
  perm : distance C.perm s.π₅ ≤ ε
  lab₁ : distance C.lab₁ (fun v => s.π₁ (s.M.hash v)) ≤ ε
  lab₂ : distance C.lab₂ (fun v => s.π₂ (s.M.hash v)) ≤ ε
  add : distance C.add (fun u => s.π₃ (s.π₁.symm u.1 + s.π₂.symm u.2)) ≤ ε
  hom : distance C.hom (fun v => s.H (s.π₃ (s.M.hash v)) + s.val v.1) ≤ ε
  key : distance (fun p => C.key p + C.mask (s.matching p)) (fun _ => k) ≤ ε

theorem Services.Accurate.nonneg {C : Services n K} {s : Secrets n} {k : K} {ε : ℝ} (h : C.Accurate s k ε) : 0 ≤ ε :=
  (Law.pr_nonneg _ _).trans h.perm

variable (s : Secrets n) (k : K) (g : Query n → Answer n K) {ε : ℝ}

/-- Each service takes up an eighth of the inputs, so for most paddings it errs rarely. -/
theorem pr_padding_le (hε : 0 < ε) (selector : F2 × F2 × F2) {A : Type} [Finite A] [Nonempty A] {get : Arguments n → A}
    {set : Arguments n → A → Arguments n} (part : IsPart get set) {wrong : Arguments n → A → Prop}
    (errs : ∀ pad a, wrong pad a → letI x := (selector, set pad a); s.Errs k x (g x) (g (s.partner x))) :
    ((unif (Arguments n)).pr fun pad => ε < (unif A).pr (wrong pad)) ≤ 8 * s.errorRate k g / ε := by
  let E (x : Query n) : Prop := s.Errs k x (g x) (g (s.partner x))
  refine (Law.pr_gt_le _ (fun _ => Law.pr_nonneg _ _) hε).trans (div_le_div_of_nonneg_right ?_ hε.le)
  have share := (unif (F2 × F2 × F2)).mass_mul_le_ex (φ := fun i => (unif (Arguments n)).pr fun a => E (i, a))
    (fun _ => Law.pr_nonneg _ _) selector
  rw [← pr_unif_prod, mass_unif, show Fintype.card (F2 × F2 × F2) = 8 by simp] at share
  calc _ ≤ (unif (Arguments n)).ex fun pad => (unif A).pr fun a => E (selector, set pad a) :=
        Law.ex_mono _ fun pad => Law.pr_mono _ (errs pad)
    _ = (unif (Arguments n)).pr fun a => E (selector, a) :=
        (congrArg (·.pr fun a => E (selector, a)) (part.law_eq fun a => a)).symm
    _ ≤ 8 * (unif (Query n)).pr E := by push_cast at share; linarith

/-- A function with a low error rate offers accurate services, for most paddings. -/
theorem pr_not_accurate_le (hε : 0 < ε) :
    ((unif (Arguments n)).pr fun pad => ¬(Services.ofFunction g pad).Accurate s k ε) ≤ 48 * s.errorRate k g / ε := by
  have instruction : IsPart (fun a : Arguments n => a.1) fun pad v => (v, pad.2) := {}
  have string : IsPart (fun a : Arguments n => a.2.1.1) fun pad x => (pad.1, (x, pad.2.1.2), pad.2.2) := {}
  have labels : IsPart (fun a : Arguments n => a.2.1) fun pad u => (pad.1, u, pad.2.2) := {}
  have point : IsPart (fun a : Arguments n => a.2.2) fun pad p => (pad.1, pad.2.1, p) := {}
  let errors (C : Services n K) : Fin 6 → ℝ := ![distance C.perm s.π₅, distance C.lab₁ fun v => s.π₁ (s.M.hash v),
    distance C.lab₂ fun v => s.π₂ (s.M.hash v), distance C.add fun u => s.π₃ (s.π₁.symm u.1 + s.π₂.symm u.2),
    distance C.hom fun v => s.H (s.π₃ (s.M.hash v)) + s.val v.1, distance (fun p => C.key p + C.mask (s.matching p)) fun _ => k]
  have each : ∀ i, ((unif (Arguments n)).pr fun pad => ε < errors (.ofFunction g pad) i) ≤ 8 * s.errorRate k g / ε
    | 0 => pr_padding_le s k g hε (0, 0, 0) string fun _ _ h => ⟨by simp +decide, fun e => h (congrArg (·.1) e)⟩
    | 1 => pr_padding_le s k g hε (0, 0, 1) instruction fun _ _ h => ⟨by simp +decide, fun e => h (congrArg (·.1) e)⟩
    | 2 => pr_padding_le s k g hε (0, 1, 0) instruction fun _ _ h => ⟨by simp +decide, fun e => h (congrArg (·.1) e)⟩
    | 3 => pr_padding_le s k g hε (0, 1, 1) labels fun _ _ h => ⟨by simp +decide, fun e => h (congrArg (·.1) e)⟩
    | 4 => pr_padding_le s k g hε (1, 0, 0) instruction fun _ _ h => ⟨by simp +decide, fun e => h (congrArg (·.2.1) e)⟩
    | 5 => pr_padding_le s k g hε (1, 1, 0) point fun _ _ h => h
  refine ((Law.pr_mono _ fun pad h => ?_).trans (Law.pr_exists_le_card_mul_const _ each)).trans_eq (by simp; ring)
  by_contra! fine
  exact h ⟨fine 0, fine 1, fine 2, fine 3, fine 4, fine 5⟩

end ApproximateObfuscation
