import WorstCaseCodes.Cost.Calls
import WorstCaseCodes.Cost.Sums

/-!
# Trials and partial detectors take polynomial time

This is the claim about time in Lemma 3.10. A partial detector is run from its recipe alone. It calls the solver but no other
detector, so its running time is one polynomial, whatever the state in which it was found.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Matrix

variable {h : ℕ} {α : Type} {e : α → Tree}

/-! ## Estimates and votes -/

section
variable {Q A : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (A a)] {O : ∀ a, Q a → Law (A a)} (hO : Callable e Q A)
  {μ ν : α → Law F2} {M : α → ℕ}
include hO

@[ptime] theorem pcalls_add (hμ : PCalls e μ O) (hν : PCalls e ν O) : PCalls e (fun a => μ a + ν a) O := by
  simp only [add_def]
  polytime

@[ptime] theorem pcalls_score (hM : PTime e M) (hμ : PCalls e μ O) : PCalls e (fun a => score (M a) (μ a)) O := by polytime

@[ptime] theorem pcalls_majority {votes : ∀ a, Fin (M a) → Law F2} (hM : PTime e M)
    (hvotes : PCalls (ext e fun a => Fin (M a)) (fun p => votes p.1 p.2) fun p => O p.1) :
    PCalls e (fun a => majority (votes a)) O :=
  (PCalls.pi hO (.fin hM) (.const F2) hvotes).map (by polytime)

end

/-! ## Calling the solver -/

@[ptime] theorem callable_solver {k m : α → ℕ} (hk : PTime e k) (hm : PTime e m) :
    Callable e (fun a => Equations (k a) (m a)) fun a => Str (k a) :=
  ⟨⟨fun _ => (0, 0), by polytime⟩, ⟨fun _ => 0, by polytime⟩, by polytime⟩

variable {P : α → Params h} (hP : PTime e P) {solver : ∀ a, Solver (P a).k (P a).m}

namespace Params
include hP

@[ptime] theorem pcalls_solve {equations : ∀ a, Fin (P a).m → Law (P a).Row}
    (hequations : PSample (ext e fun a => Fin (P a).m) fun p => equations p.1 p.2) :
    PCalls e (fun a => (P a).solve (solver a) (equations a)) solver :=
  .after (by polytime) (.pi (by polytime) hequations) <| .after (by polytime) (by polytime) <|
    .map (.ask (by polytime) (by polytime)) (by polytime)

@[ptime] theorem pcalls_trial {x : ∀ a, Str (P a).n} {trust : ∀ a, (P a).Trust} {ζ : ∀ a, (P a).Extra} (hx : PTime e x)
    (htrust : PTime e trust) (hζ : PTime e ζ) : PCalls e (fun a => (P a).trial (solver a) (x a) (trust a) (ζ a)) solver := by
  polytime

end Params

/-! ## Partial detectors -/

namespace Recipe

/-- A recipe is written as the tuple of its fields. -/
def fields {P : Params h} (R : Recipe P) := (R.e, R.trust, R.skipped, R.weak, R.ζ, R.j, R.i, R.p, R.q)

instance {P : Params h} : Coded (Recipe P) :=
  .comap fields fun ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ same => by cases same; rfl

include hP

/-- All recipes have polynomial length. -/
@[ptime] theorem bounded : Bounded e fun a => Recipe (P a) := .of_codes (by polytime) (fun _ => fields) fun _ _ => rfl

variable {R : ∀ a, Recipe (P a)} (hR : PTime e R) {z : ∀ a, (P a).Row} {u : ∀ a, Str (P a).k} {p q : α → ℕ}
include hR

@[ptime] theorem pcalls_test (hz : PTime e z) : PCalls e (fun a => (R a).test (solver a) (z a)) solver := by polytime

@[ptime] theorem pcalls_probe (hz : PTime e z) : PCalls e (fun a => (R a).probe (solver a) (z a)) solver := by
  polytime [PCalls.after]

@[ptime] theorem psample_inside : PSample e fun a => (R a).inside := by polytime

@[ptime] theorem psample_outside : PSample e fun a => (R a).outside := by polytime

@[ptime] theorem psample_remainder : PSample e fun a => (R a).remainder := by polytime

@[ptime] theorem pcalls_reading {z : ∀ a, Str (P a).n} (hp : PTime e p) (hq : PTime e q) (hu : PTime e u) (hz : PTime e z) :
    PCalls e (fun a => (R a).reading (solver a) (p a) (q a) (u a) (z a)) solver := by polytime [PCalls.after]

@[ptime] theorem pcalls_agreement (hp : PTime e p) (hq : PTime e q) :
    PCalls e (fun a => (R a).agreement (solver a) (p a) (q a)) solver := by polytime [PCalls.after]

@[ptime] theorem pcalls_detect (hu : PTime e u) : PCalls e (fun a => (R a).detect (solver a) (u a)) solver := by
  polytime [PCalls.after]

@[ptime] theorem pcalls_check : PCalls e (fun a => (R a).check (solver a)) solver := by
  have power : PTime e fun a => ((P a).N : ℤ) ^ ((R a).level.val + 1) := by
    have := ptime_pow_level (l := fun a => (R a).level) (Params.ptime_N hP) (by polytime)
    simp only [pow_succ, ← Nat.cast_pow]
    polytime
  polytime

end Recipe
end WorstCaseCodes
