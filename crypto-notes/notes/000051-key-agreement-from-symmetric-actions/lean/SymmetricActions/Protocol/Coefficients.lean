import SymmetricActions.Protocol.Square
import SymmetricActions.Calculus.Derivation

/-! # Every step has coefficients

A step of a derivation is valid in every round. We apply this to the most general round, whose quantities are the linear
forms in the shares before it, and the linear forms in their products after it. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} {V : Type} [Fintype V] [Coded V] [DecidableEq V]

namespace Variables
variable (vars : Variables n V) (E : List (List V))

/-- The variable `x`, as a linear form on the solutions. -/
def variableForm (x : V) : V → F2 := fun j => project E (Pi.single j 1) x

/-- The term `t`, as a linear form on the sharings of the square. -/
def termForm (t : Term n V) : Term n V → F2 := fun i => vars.generator E i t

theorem termForm_comm (x y : V) : vars.termForm E ((x, y), none) = vars.termForm E ((y, x), none) :=
  funext fun i => ((vars.solves_square_iff E _).1 (vars.isSharing_generator E i).solves).1 x y

theorem sum_variableForm_smul (x y : V) :
    ∑ j, variableForm E x j • vars.termForm E ((j, y), none) = vars.termForm E ((x, y), none) := by
  funext i
  have column := ((vars.solves_square_iff E _).1 (vars.isSharing_generator E i).solves).2 y
  rw [Finset.sum_apply]
  exact (additive_eq_sum (f := fun r => project E r x) (by simp [project_add]) _).symm.trans (congrFun column.project_eq x)

/-- The product of two linear forms in the shares. -/
def product : (V → F2) →+ (V → F2) →+ (Term n V → F2) :=
  .mk' (fun f => .mk' (fun g => ∑ y, g y • ∑ x, f x • vars.termForm E ((x, y), none))
    fun g g' => by simp [add_smul, Finset.sum_add_distrib])
    fun f f' => AddMonoidHom.ext fun g => by simp [add_smul, smul_add, Finset.sum_add_distrib]

theorem product_apply (f g : V → F2) : vars.product E f g = ∑ y, g y • ∑ x, f x • vars.termForm E ((x, y), none) := rfl

theorem product_comm (f g : V → F2) : vars.product E f g = vars.product E g f := by
  simp only [product_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [termForm_comm, mul_comm]

theorem product_variableForm (x y : V) :
    vars.product E (variableForm E x) (variableForm E y) = vars.termForm E ((x, y), none) := by
  simp only [product_apply, sum_variableForm_smul]
  simp only [vars.termForm_comm E x, sum_variableForm_smul]

/-- What is held under `ρ` before the round. -/
def before (ρ : Claim n) : Submodule F2 (V → F2) := .span F2 (variableForm E '' {x | vars.claim x = ρ})

theorem before_induction {ρ : Claim n} {P : (V → F2) → Prop} (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (base : ∀ x, vars.claim x = ρ → P (variableForm E x)) : ∀ f ∈ vars.before E ρ, P f := by
  intro f mem
  induction mem using Submodule.span_induction with
  | mem f h => obtain ⟨x, hx, rfl⟩ := h; exact base x hx
  | zero => exact zero
  | add f g _ _ hf hg => exact add f g hf hg
  | smul a f _ hf => obtain rfl | rfl := F2.eq_zero_or_one a <;> simpa

/-- What is held under `τ` after the round: the forms that agree with a sum of terms from which `τ` follows. -/
def after (τ : Claim n) : Submodule F2 (Term n V → F2) where
  carrier := {f | ∃ M : Term n V → F2, (∀ t, ¬vars.Follows τ t → M t = 0) ∧
    ∀ s d, (vars.square E).IsSharing s d → ∑ t, M t * d t = ∑ t, f t * d t}
  zero_mem' := ⟨0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun ⟨M, no, eq⟩ ⟨M', no', eq'⟩ => ⟨M + M', fun t h => by simp [no t h, no' t h],
    fun s d h => by simp [add_mul, Finset.sum_add_distrib, eq s d h, eq' s d h]⟩
  smul_mem' := fun a _ ⟨M, no, eq⟩ => ⟨a • M, fun t h => by simp [no t h],
    fun s d h => by simp [mul_assoc, ← Finset.mul_sum, eq s d h]⟩

variable {vars E} in
theorem Follows.termForm_mem {τ : Claim n} {t : Term n V} (h : vars.Follows τ t) : vars.termForm E t ∈ vars.after E τ :=
  ⟨Pi.single t 1, fun t' no => Pi.single_eq_of_ne (fun eq : t' = t => no (eq ▸ h)) _,
    fun _ d hd => .trans (by simp [Pi.single_apply]) (vars.eq_sum_generator E hd (f := (· t)) fun _ _ => rfl)⟩

/-- The most general round that starts from the formula `E`. -/
def round : Round (vars.before E) (vars.after E) where
  mul := vars.product E
  comm := vars.product_comm E
  scale ρ τ sub := vars.before_induction E (by simp) (fun f f' h h' g => by simpa using add_mem (h g) (h' g)) fun x hx g => by
    simp only [product_apply, sum_variableForm_smul]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Follows.termForm_mem (.inr (.inl (hx.symm ▸ sub :))))
  identity τ h f := Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Follows.termForm_mem (.inl fun l => h l.1 l.2))
  quotient ρ ρ' τ h f mem mem' := by
    refine vars.before_induction E (P := fun g => vars.product E g f ∈ _) (by simp)
      (fun _ _ h h' => by simpa using add_mem h h') (fun x hx => ?_) f mem
    refine vars.before_induction E (P := fun g => vars.product E _ g ∈ _) (by simp)
      (fun _ _ h h' => by simpa using add_mem h h') (fun y hy => ?_) f mem'
    subst hx hy
    rw [product_variableForm]
    exact Follows.termForm_mem (.inr (.inr ⟨rfl, fun l => h l.1 l.2⟩))
  extend ρ v := by
    refine vars.before_induction E ⟨0, by simp, fun _ => zero_mem _⟩ ?_ ?_
    · rintro f g ⟨t, sum, mem⟩ ⟨t', sum', mem'⟩
      refine ⟨t + t', ?_, fun p => add_mem (mem p) (mem' p)⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib, sum, sum', map_add, AddMonoidHom.add_apply, vars.product_comm E g f]
      exact funext fun i => (by decide : ∀ a b c : F2, a + b = a + c + (c + b)) _ _ _
    · rintro x rfl
      refine ⟨fun p => vars.termForm E ((x, x), some (v, p)), funext fun i => ?_,
        fun p => Follows.termForm_mem (.inr (.inl (Finset.Subset.refl _)))⟩
      rw [product_variableForm, Finset.sum_apply]
      exact (vars.isSharing_generator E i).splits (x, x) v

end Variables

/-! ## Formulas whose variables are in a given set -/

/-- The variables in `S`, and the secret. -/
abbrev Named (S : Finset (Var n)) : Type := {v // v ∈ insert Var.secret S}

def named (S : Finset (Var n)) (v : Var n) : Named S :=
  if h : v ∈ insert Var.secret S then ⟨v, h⟩ else ⟨.secret, Finset.mem_insert_self ..⟩

/-- A variable that is not a share is held under the empty claim, which hides it from everybody. -/
def variablesOf (S : Finset (Var n)) : Variables n (Named S) := ⟨fun v => v.1.2.getD ∅, ⟨.secret, Finset.mem_insert_self ..⟩⟩

def equationsOf (S : Finset (Var n)) (A : Formula n) : List (List (Named S)) := A.map fun q => q.map (named S)

theorem solves_equationsOf {M : Type} [AddCommGroup M] {S : Finset (Var n)} {A : Formula n} (sub : ∀ q ∈ A, ∀ v ∈ q, v ∈ S)
    (c : Var n → M) : (Solves (equationsOf S A) fun v => c v.1) ↔ A.IsSharing c := by
  simp only [Solves, equationsOf, List.forall_mem_map, total_map]
  refine forall₂_congr fun q hq => ?_
  rw [total, List.map_congr_left (g := c) fun v hv => by simp [named, sub q hq v hv]]

/-- **A step is a linear map of the terms.** -/
theorem exists_justifies {S : Finset (Var n)} {A B : Formula n} (step : Step A B) (subA : ∀ q ∈ A, ∀ v ∈ q, v ∈ S)
    (subB : ∀ q ∈ B, ∀ v ∈ q, v ∈ S) : ∃ M, (variablesOf S).Justifies (equationsOf S A) (equationsOf S B) M := by
  let vars := variablesOf S
  let E := equationsOf S A
  have start : A.Carries (vars.before E) (Variables.variableForm E vars.secret) := by
    refine ⟨fun v => if h : v ∈ insert Var.secret S then Variables.variableForm E ⟨v, h⟩ else 0,
      (solves_equationsOf subA _).1 fun q hq => funext fun j => ?_, dite_eq_left _, fun t ρ => ?_⟩
    · simp only [total_apply, dite_eq_left (Subtype.property _)]
      exact solves_project E _ q hq
    · dsimp only
      split_ifs with h
      exacts [Submodule.subset_span ⟨⟨_, h⟩, rfl, rfl⟩, zero_mem _]
  obtain ⟨c, solves, secret, held⟩ := step _ _ _ _ (vars.round E) _ start
  have mem : ∀ z : Named S, c z.1 ∈ vars.after E (vars.claim z)
    | ⟨(t, some ρ), _⟩ => held t ρ
    | ⟨(t, none), _⟩ => ⟨_, fun _ no => absurd (.inl (by simp [vars, variablesOf])) no, fun _ _ _ => rfl⟩
  choose M follows eq using mem
  refine ⟨fun k => M k.1 k.2, follows, fun s d hd => ?_⟩
  rw [show combine (fun k => M k.1 k.2) d = fun z => ∑ t, c z.1 t * d t from funext fun z => eq z s d hd]
  refine ⟨fun q hq => ?_, ?_⟩
  · simp only [total_sum, total_mul, ← total_apply q fun z => c z.1, (solves_equationsOf subB c).2 solves q hq]
    simp
  · change ∑ t, c .secret t * d t = s
    rw [secret.trans (vars.product_variableForm E _ _), ← hd.secret]
    simpa [Variables.square, Variables.termForm] using
      (vars.eq_sum_generator E hd (f := (· ((vars.secret, vars.secret), none))) fun _ _ => rfl).symm

end SymmetricActions.Cards
