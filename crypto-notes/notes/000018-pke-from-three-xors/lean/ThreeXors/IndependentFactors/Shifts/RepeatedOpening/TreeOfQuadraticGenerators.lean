import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorFromComponents
import ThreeXors.IndependentFactors.Share.SumsOverClasses
import Foundations.Circuit.Degree

/-! # A tree of quadratic generators

The hybrid argument of Lemma 23.10(d). The tables that go into a quadratic generator are uniform, so each can be
replaced by the output of another generator, and so on to any depth. If the leaves are uniform, then the value at the
root looks uniform, at the cost of one hybrid for each inner vertex (`Holds.tower_indist`). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Finset Classical

/-- A quadratic generator at each vertex of a tree. A vertex is a path from the root, and it has one child for each
component `Co` of its generator. All the generators have the same shape and differ only in their windows. -/
structure QTree (X Pr Co : Type) : Type where
  /-- A component belongs to the first summand of the generator (`none`) or to one factor of one of its products. -/
  word : Co → Option (Pr × Fin 2)
  /-- The windows of the components of the generator at a vertex. -/
  win : List Co → Co → Finset X

variable {X Pr Co : Type}

namespace QTree
variable (T : QTree X Pr Co)

/-- The generator at the vertex `β`. -/
def node (β : List Co) : Quadratic X Pr Co := ⟨T.word, T.win β⟩

/-- The subtree below the child `γ` of the root. -/
def sub (γ : Co) : QTree X Pr Co := ⟨T.word, fun β => T.win (γ :: β)⟩

variable [DecidableEq X]

/-- The union of the windows along the path to a vertex. The table at the vertex has to be blind to all of them. -/
def ta : QTree X Pr Co → List Co → Finset X
  | _, [] => ∅
  | T, γ :: β => T.win [] γ ∪ (T.sub γ).ta β

@[simp] theorem ta_nil : T.ta [] = ∅ := rfl
@[simp] theorem ta_cons (γ β) : T.ta (γ :: β) = T.win [] γ ∪ (T.sub γ).ta β := rfl

/-- One more step adds the window of that component in the generator of the parent. -/
theorem ta_append_singleton (β : List Co) (γ : Co) : T.ta (β ++ [γ]) = T.ta β ∪ T.win β γ := by
  induction β generalizing T with
  | nil => simp
  | cons γ' β ih => simp [ih, union_assoc, sub]

end QTree

namespace Quadratic
variable [Fintype Pr] [Fintype Co] (word : Co → Option (Pr × Fin 2))

section Ring
variable {R R' : Type} [CommRing R] [CommRing R']

/-- The value at the root of a tree of depth `e`, computed from the values at its leaves. The values can lie in any
ring, and will be tables or polynomials. -/
noncomputable def tower : (e : ℕ) → ((Fin e → Co) → R) → R
  | 0, t => t Fin.elim0
  | e + 1, t => value word fun γ => tower e fun α => t (Fin.cons γ α)

/-- The value at the root is a polynomial in the leaves, so it commutes with ring homomorphisms. -/
theorem map_tower (f : R →+* R') (e : ℕ) (t : (Fin e → Co) → R) :
    f (tower word e t) = tower word e fun α => f (t α) := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [tower, map_value, ih]

/-- The table at the root is computed point by point. -/
theorem tower_apply {Y : Type} (e : ℕ) (t : (Fin e → Co) → Y → R) (y : Y) :
    tower word e t y = tower word e fun α => t α y := map_tower word (Pi.evalRingHom _ y) e t

end Ring

variable {word} in
/-- If all the leaves are blind to a set, then so is the root. -/
theorem tower_mem_Bl {D : Finset X} {e : ℕ} {t : (Fin e → Co) → Table X} (h : ∀ α, t α ∈ Bl D) :
    tower word e t ∈ Bl D := fun x x' e => by simp only [tower_apply, h _ x x' e]

variable [Fintype X]

/-- The output of a quadratic generator is 1-local in each component. -/
theorem isShift_value (w : Co → Table X) (γ : Co) : IsShift fun τ => value word (Function.update w γ τ) :=
  .pi fun x => by
    simpa only [value_apply, Function.apply_update (fun _ (t : Table X) => t x)] using
      (IsShift.of_F2 fun b => value word (Function.update (fun γ => w γ x) γ b)).comp
        (IsShift.apply (δ := fun _ => F2) x)

end Quadratic

namespace QTree
open Quadratic
variable [Fintype Pr] [Fintype Co] [Fintype X] [DecidableEq X] {T : QTree X Pr Co} {e s s₀ : ℕ} {ε δ : ℝ}

/-- The generator at every vertex of depth less than `e` is secure. -/
def Holds (T : QTree X Pr Co) (e s : ℕ) (ε : ℝ) : Prop := ∀ β : List Co, β.length < e → (T.node β).HoldsOn ∅ s ε

/-- With uniform leaves, the root looks uniform. By induction the children of the root look uniform, so they can be
replaced one at a time, and then the generator at the root applies. -/
theorem Holds.tower_indist (h : T.Holds e s ε) (D : Finset X) :
    (law fun t : ∀ α : Fin e → Co, Bl (D ∪ T.ta (.ofFn α)) => tower T.word e fun α => (t α : Table X))
      ≈[s, (∑ j ∈ range e, Fintype.card Co ^ j : ℕ) * ε] law fun t : Bl D => (t : Table X) := by
  rw [law_windows]
  induction e generalizing T D with
  | zero =>
    refine (Indist.of_eq ?_).mono le_rfl (by simp)
    rw [← law_comp_zeroOn, ← law_comp (law_apply (K := fun _ : Fin 0 → Co => Table X) Fin.elim0)]
    simp [tower]
  | succ e ih =>
    -- Replace the children of the root by uniform tables, one at a time.
    have below := Indist.pi_shift
      (fun γ => ih (T := T.sub γ) (fun β hβ => h (γ :: β) (Nat.succ_lt_succ hβ)) (D ∪ T.win [] γ))
      (isShift_value T.word)
    -- The generator at the root now has uniform components.
    refine ((Indist.of_eq ?_).trans (below.trans ((h [] e.succ_pos).of_empty D))).mono le_rfl (le_of_eq ?_)
    · rw [← law_equiv (((Fin.consEquiv fun _ => Co).symm.arrowCongr (.refl _)).trans (Equiv.curry ..))]
      exact law_congr fun t => by simp [tower, union_assoc, sub, Fin.consEquiv]
    · simp [sum_range_succ', pow_succ', ← mul_sum, add_mul, mul_assoc]

/-- A bound on the number of inner vertices of a tree of depth `e` in which each has `c` children. -/
theorem sum_pow_le (c e : ℕ) : ∑ j ∈ range e, c ^ j ≤ (c + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have : c ^ e ≤ (c + 1) ^ e := Nat.pow_le_pow_left c.le_succ e
    simp only [sum_range_succ', pow_succ', ← mul_sum, pow_zero]
    nlinarith [Nat.one_le_pow e (c + 1) c.succ_pos]

end QTree

end Pke.IndependentFactors
