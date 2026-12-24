import Foundations.Bits.Degree
import LearningDnf.Background.Basic

/-! # Two spaces of functions of the hidden point

The public data of the new generator are, for each column, the whole truth table of a function of a point X. This table is
absurdly long, but a small circuit reads few of its entries. What matters is that the function lies in a space of small
dimension: it is a polynomial of low degree plus a sum of lookups, each at a short affine view of X. -/

noncomputable section
namespace LearningDnf.ManyKeys
open Pke Finset

/-- One function of the point for each column. -/
abbrev Tables (Col Var : Type) : Type := Col → (Var → F2) → F2

variable {Col Var View : Type} [Fintype Var] [Fintype View] {μ d k : ℕ}

/-- The polynomials of degree at most d. -/
def low (Col Var : Type) [Fintype Var] (d : ℕ) : Submodule F2 (Tables Col Var) where
  carrier := {Q | ∀ α, DegLE (Q α) d}
  zero_mem' _ := DegLE.const 0
  add_mem' h h' α := (h α).add (h' α)
  smul_mem' c _ h α := Submodule.smul_mem _ c (h α)

/-- A polynomial that vanishes at c is a combination of the X k + c k. -/
theorem exists_combination {g : (Var → F2) → F2} (h : DegLE g d) (c : Var → F2) :
    ∃ r : Var → (Var → F2) → F2, (∀ k, DegLE (r k) d) ∧ ∀ X, g X = g c + ∑ k, r k X * (X k + c k) := by
  classical
  -- Move from c to X one coordinate at a time.
  suffices ∀ S : Finset Var, ∃ r : Var → (Var → F2) → F2, (∀ k, DegLE (r k) d) ∧
      ∀ X, (g fun k => if k ∈ S then X k else c k) = g c + ∑ k ∈ S, r k X * (X k + c k) by simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun _ => DegLE.const 0, fun X => by simp⟩
  | insert a S new ih =>
    obtain ⟨r, degree, eq⟩ := ih
    let at' (b : F2) (X : Var → F2) := g fun k => if k = a then b else if k ∈ S then X k else c k
    have degree' (b : F2) : DegLE (at' b) d := h.comp_affine (IsProj.isAffine (by fun_prop))
    refine ⟨Function.update r a fun X => at' 0 X + at' 1 X, fun k => ?_, fun X => ?_⟩
    · by_cases e : k = a
      · rw [e, Function.update_self]; exact (degree' 0).add (degree' 1)
      · rw [Function.update_of_ne e]; exact degree k
    have before : at' (c a) X = g fun k => if k ∈ S then X k else c k :=
      congrArg g (funext fun k => by by_cases e : k = a <;> simp [e, new])
    have after : (g fun k => if k ∈ insert a S then X k else c k) = at' (X a) X :=
      congrArg g (funext fun k => by by_cases e : k = a <;> simp [e])
    have line : at' (X a) X = at' (c a) X + (at' 0 X + at' 1 X) * (X a + c a) := by
      rw [F2.apply_eq (at' · X) (X a), F2.apply_eq (at' · X) (c a)]
      exact (by decide : ∀ p q x y : F2, p + (p + q) * x = p + (p + q) * y + (p + q) * (x + y)) _ _ _ _
    rw [after, line, before, eq, sum_insert new, Function.update_self, add_assoc, add_comm (∑ k ∈ S, _)]
    exact congrArg _ (congrArg _ (sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk new)]))

/-- The bits of c from position k on. -/
def tail (k : ℕ) (c : V μ) : V μ := fun i => if i.1 < k then 0 else c i

/-- Sums over the views of a polynomial of degree d in the view, whose coefficients are looked up at the tail of the view.
For k = 0 these are all sums of lookups, and for k = μ they are polynomials. -/
def lookups (view : Col → View → (Var → F2) → V μ) (d k : ℕ) : Submodule F2 (Tables Col Var) where
  carrier := {Q | ∃ G : Col → View → V μ → V μ → F2, (∀ α v u, DegLE (G α v u) d) ∧
    ∀ α X, Q α X = ∑ v, G α v (tail k (view α v X)) (view α v X)}
  zero_mem' := ⟨fun _ _ _ _ => 0, fun _ _ _ => DegLE.const 0, fun _ _ => by simp⟩
  add_mem' := fun ⟨G, degree, eq⟩ ⟨G', degree', eq'⟩ => ⟨G + G', fun α v u => (degree α v u).add (degree' α v u),
    fun α X => by simp only [Pi.add_apply, eq, eq', sum_add_distrib]⟩
  smul_mem' := fun c _ ⟨G, degree, eq⟩ => ⟨c • G, fun α v u => Submodule.smul_mem _ c (degree α v u),
    fun α X => by simp only [Pi.smul_apply, eq, smul_sum]⟩

variable {view : Col → View → (Var → F2) → V μ} {Q : Tables Col Var}

omit [Fintype Var] in
theorem exists_of_mem_lookups (h : Q ∈ lookups view d k) :
    ∃ R : Col → View → V μ → F2, ∀ α X, Q α X = ∑ v, R α v (view α v X) :=
  let ⟨G, _, eq⟩ := h
  ⟨fun α v c => G α v (tail k c) c, eq⟩

omit [Fintype Var] in
theorem mem_lookups_zero (R : Col → View → V μ → F2) (eq : ∀ α X, Q α X = ∑ v, R α v (view α v X)) : Q ∈ lookups view d 0 :=
  ⟨fun α v u _ => R α v u, fun _ _ _ => DegLE.const _, eq⟩

omit [Fintype Var] in
theorem lookups_le_zero {d' : ℕ} : lookups view d k ≤ lookups view d' 0 := fun _ h =>
  let ⟨R, eq⟩ := exists_of_mem_lookups h
  mem_lookups_zero R eq

omit [Fintype Var] in
/-- Removing one bit from the pointer costs one degree. -/
theorem lookups_le_succ (k : Fin μ) : lookups view d k ≤ lookups view (d + 1) (k + 1) := by
  rintro Q ⟨G, degree, eq⟩
  refine ⟨fun α v u c => G α v (Function.update u k (c k)) c, fun α v u => ?_, fun α X => (eq α X).trans ?_⟩
  · exact ((DegLE.apply k).select (f := fun b => G α v (Function.update u k b)) fun _ => degree α v _).mono (by omega)
  · refine sum_congr rfl fun v _ => congrArg (G α v · _) (funext fun i => ?_)
    by_cases e : i = k
    · simp [tail, e]
    · have : i.1 ≠ k.1 := fun h => e (Fin.ext h)
      rw [Function.update_of_ne e]
      exact if_congr (by omega) rfl rfl

theorem lookups_le_low (affine : ∀ α v, IsAffine (view α v)) : lookups view d μ ≤ low Col Var d := by
  rintro Q ⟨G, degree, eq⟩ α
  have empty (c : V μ) : tail μ c = 0 := funext fun i => ite_eq_left i.2
  exact (DegLE.sum univ fun v _ => (degree α v 0).comp_affine (affine α v)).congr fun X => by simp only [eq, empty]

end LearningDnf.ManyKeys
