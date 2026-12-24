import PlantedXor.Definitions
import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime.Calculus.Blocks
import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Approximate

/-!
# The setting of the proof

The paper keeps track of every size in bits. Here every size is a constant power of one large number `q = 2 ^ u`, so the
paper's index bits come in *digits* of `u` bits. Logarithmic factors and the number of summands then cost one digit each,
and the conditions on the parameters become inequalities between a few natural numbers.

Everything depends on a parameter `a : α`, which fixes `q` and the instances of planted XOR that may be used. All
algorithms receive `a`, and one Turing machine serves for all `a`.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

/-- For each constant `w`, the parameter names a planted XOR problem with strings of `q ^ w` bits. There are at most
`q ^ (D * w)` strings, so that `D` plays the part of `1 / δ`, and at most `q` summands. -/
class Setting (D : outParam ℕ) (α : Type) where
  /-- How the parameter is presented to an algorithm. -/
  code : α → Tree
  /-- The number of bits in a digit. -/
  u : α → ℕ
  strings : ℕ → α → ℕ
  summands : ℕ → α → ℕ
  /-- The problem is assumed to be hard only for `w` up to this bound. -/
  longest : ℕ
  two_le : 2 ≤ D
  u_pos : ∀ a, 0 < u a
  strings_le : ∀ w a, strings w a ≤ (2 ^ u a) ^ (D * w)
  summands_le : ∀ w a, summands w a ≤ 2 ^ u a
  summands_le_strings : ∀ w a, summands w a ≤ strings w a
  ptime_two_pow : PTime code fun a => 2 ^ u a
  ptime_strings : ∀ w, PTime code fun a => strings w a
  ptime_summands : ∀ w, PTime code fun a => summands w a

export Setting (code u strings summands longest u_pos summands_le_strings)
attribute [ptime] Setting.ptime_strings Setting.ptime_summands

variable {D : ℕ} {α : Type} [Setting D α]

/-- The number of values of a digit. -/
def q (a : α) : ℕ := 2 ^ u a

/-- `∀ᶠ a in large α, …` says that something holds as soon as `q` is large enough. -/
def large (α : Type) [Setting D α] : Filter α := comap u atTop

theorem two_le_q (a : α) : 2 ≤ q a := Nat.pow_le_pow_right two_pos (u_pos a)
theorem q_pos (a : α) : 0 < q a := Nat.two_pow_pos _
theorem u_lt_q (a : α) : u a < q a := Nat.lt_two_pow_self
theorem q_pow_le (a : α) {m n : ℕ} (h : m ≤ n) : q a ^ m ≤ q a ^ n := Nat.pow_le_pow_right (q_pos a) h
theorem strings_le (w : ℕ) (a : α) : strings w a ≤ q a ^ (D * w) := Setting.strings_le w a
theorem summands_le (w : ℕ) (a : α) : summands w a ≤ q a := Setting.summands_le w a

theorem eventually_large {P : α → Prop} : (∀ᶠ a in large α, P a) ↔ ∃ c, ∀ a, c ≤ u a → P a := by
  rw [large, eventually_comap, eventually_atTop]
  exact exists_congr fun c => ⟨fun h a le => h _ le a rfl, fun h _ le a eq => h a (eq ▸ le)⟩

theorem eventually_le_u (c : ℕ) : ∀ᶠ a in large α, c ≤ u a := eventually_large.2 ⟨c, fun _ h => h⟩

theorem eventually_le_q (c : ℕ) : ∀ᶠ a in large α, c ≤ q a :=
  (eventually_le_u c).mono fun a h => h.trans (u_lt_q a).le

@[ptime] theorem ptime_q : PTime (code : α → Tree) fun a => q a := Setting.ptime_two_pow

@[ptime] theorem ptime_u : PTime (code : α → Tree) fun a => u a :=
  (PTime.log (.const 2) ptime_q).congr fun _ => (Nat.log_pow one_lt_two _).symm

/-! ## Admissible lengths -/

/-- The assumption may be used with strings of `q ^ w` bits. -/
abbrev Admissible (α : Type) [Setting D α] (w : ℕ) : Prop := 0 < w ∧ w ≤ longest α

/-- Strings with up to `m / 4 D + 19` digits are admissible. No longer ones are needed to treat a matrix with `m` digits. -/
def Handles (α : Type) [Setting D α] (m : ℕ) : Prop := m + 76 * D ≤ 4 * (D * longest α)

theorem Handles.mono {m m' : ℕ} (h : Handles α m) (le : m' ≤ m) : Handles α m' := (Nat.add_le_add_right le _).trans h

theorem Handles.le_longest {m : ℕ} (h : Handles α m) (w : ℕ) (le : 8 * D * w ≤ m) : 2 * w + 19 ≤ longest α := by
  have two : 2 ≤ D := Setting.two_le α
  unfold Handles at h
  exact Nat.le_of_mul_le_mul_left (c := 4 * D) (by linarith) (by omega)

/-! ## Efficient maps -/

section
variable {W X Y Z V : α → Type} [∀ a, Coded (W a)] [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)]
  [∀ a, Coded (V a)]

/-- `f a x` is computed from `a` and `x` in polynomial time. -/
abbrev Fast (f : ∀ a, X a → V a) : Prop := PTime (ext code X) fun p => f p.1 p.2

@[inherit_doc Fast] abbrev Fast₂ (f : ∀ a, X a → Y a → V a) : Prop :=
  PTime (ext code fun a => X a × Y a) fun p => f p.1 p.2.1 p.2.2

@[inherit_doc Fast] abbrev Fast₃ (f : ∀ a, X a → Y a → Z a → V a) : Prop :=
  PTime (ext code fun a => X a × Y a × Z a) fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2

@[inherit_doc Fast] abbrev Fast₄ (f : ∀ a, W a → X a → Y a → Z a → V a) : Prop :=
  PTime (ext code fun a => (W a × X a) × Y a × Z a) fun p => f p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2

/-- Given `a` and `x`, one can draw from `f a x` in polynomial time, to any precision. -/
abbrev Sampled (f : ∀ a, X a → Law (V a)) : Prop := PApprox (ext code X) fun p => f p.1 p.2

@[inherit_doc Sampled] abbrev Sampled₂ (f : ∀ a, X a → Y a → Law (V a)) : Prop :=
  PApprox (ext code fun a => X a × Y a) fun p => f p.1 p.2.1 p.2.2

@[inherit_doc Sampled] abbrev Sampled₃ (f : ∀ a, X a → Y a → Z a → Law (V a)) : Prop :=
  PApprox (ext code fun a => X a × Y a × Z a) fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2

end

open Lean Meta Elab Tactic in
/-- Unfolds the abbreviations `Fast` and `Sampled`, in the goal and in the hypotheses. -/
elab "unfold_fast" : tactic => liftMetaTactic1 fun goal => goal.withContext do
  let names := [``Fast, ``Fast₂, ``Fast₃, ``Fast₄, ``Sampled, ``Sampled₂, ``Sampled₃]
  let unfold? (t : Expr) : MetaM (Option Expr) := do
    let t := (← instantiateMVars t).cleanupAnnotations
    if names.any t.isAppOf then unfoldDefinition? t else return none
  let mut goal := goal
  for d in ← getLCtx do
    if let some t ← unfold? d.type then goal ← goal.replaceLocalDeclDefEq d.fvarId (← Core.betaReduce t)
  if let some t ← unfold? (← goal.getType) then goal ← goal.replaceTargetDefEq (← Core.betaReduce t)
  return goal

/-- Proves that a map is efficient by following the formula that defines it. The terms in brackets are further facts. -/
syntax "fast" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| fast) => `(tactic| (unfold_fast; polytime))
  | `(tactic| fast [$ts,*]) => `(tactic| (unfold_fast; polytime [$ts,*]))

/-! ## Index sets -/

/-- The index set `A` has at most `m` digits, and its elements can be listed in polynomial time. -/
structure Sized (A : α → Type) [∀ a, Coded (A a)] [∀ a, Finite (A a)] (m : ℕ) : Prop where
  listed : Listed code A
  card_le : ∀ᶠ a in large α, Nat.card (A a) ≤ q a ^ m

namespace Sized
variable {A B : α → Type} [∀ a, Coded (A a)] [∀ a, Finite (A a)] [∀ a, Coded (B a)] [∀ a, Finite (B a)] {m n : ℕ}

theorem mono (h : Sized A m) (le : m ≤ n) : Sized A n := ⟨h.listed, h.card_le.mono fun a h => h.trans (q_pow_le a le)⟩

theorem fin {k : α → ℕ} (hk : PTime code k) (le : ∀ᶠ a in large α, k a ≤ q a ^ m) : Sized (fun a => Fin (k a)) m :=
  ⟨.fin hk, le.mono fun _ h => (Nat.card_fin _).trans_le h⟩

theorem digits (m : ℕ) : Sized (fun a : α => Fin (q a ^ m)) m := fin (by ptime) (.of_forall fun _ => le_rfl)

/-- A constant factor costs one digit. -/
theorem const_mul (C m : ℕ) : Sized (fun a : α => Fin (C * q a ^ m)) (m + 1) :=
  fin (by ptime) <| (eventually_le_q C).mono fun _ h => (Nat.mul_le_mul_right _ h).trans_eq Nat.pow_succ'.symm

theorem const (T : Type) [Coded T] [Finite T] : Sized (fun _ : α => T) 1 :=
  ⟨.const T, (eventually_le_q (Nat.card T)).mono fun _ h => by rwa [pow_one]⟩

theorem prod (hA : Sized A m) (hB : Sized B n) : Sized (fun a => A a × B a) (m + n) := by
  refine ⟨hA.listed.prod hB.listed, ?_⟩
  filter_upwards [hA.card_le, hB.card_le] with a h h'
  rw [Nat.card_prod, pow_add]
  exact Nat.mul_le_mul h h'

theorem sum (hA : Sized A m) (hB : Sized B m) : Sized (fun a => A a ⊕ B a) (m + 1) := by
  refine ⟨hA.listed.sum hB.listed, ?_⟩
  filter_upwards [hA.card_le, hB.card_le] with a h h'
  rw [Nat.card_sum, pow_succ]
  have := Nat.mul_le_mul_left (q a ^ m) (two_le_q a)
  omega

/-- An index set with at most `m` digits can be identified with a set of numbers below `q ^ m`. -/
theorem exists_injective (h : Sized A m) :
    ∃ φ : ∀ a, A a → Fin (q a ^ m), Fast φ ∧ ∀ᶠ a in large α, Function.Injective (φ a) := by
  obtain ⟨φ, hφ, inj⟩ := h.listed.exists_injective_of_le (digits m).listed
    (k := fun a => ⟨0, Nat.pow_pos (q_pos a)⟩) (PTime.finMk (.const 0))
  exact ⟨φ, hφ.unlam, h.card_le.mono fun a le => inj a (le.trans_eq (Nat.card_fin _).symm)⟩

end Sized
end PlantedXor
