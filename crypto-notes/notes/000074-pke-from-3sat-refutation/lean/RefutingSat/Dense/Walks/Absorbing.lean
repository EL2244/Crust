import RefutingSat.Dense.Walks.Equations
import Shared.Probability.Part

/-!
# A walk compresses an equation (Section 4.3)

Start from a uniform state and absorb the letters of an equation one by one. The intermediate states cancel, and we are
left with an equation in the first and the last state. It is short however long the given equation was, and each of its
variables is uniform. This one operation serves for the long walks of Section 10.2 and the walks of Section 10.3, and it
also takes the place of the paper's unfoldings.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity

variable {V I : Type} (H : System V I)

/-- A step is as likely as its reverse. -/
def Reversible : Prop := ∀ a S S', (H.step a S).pr (·.1 = S') = (H.step a S').pr (·.1 = S)

/-- The last state of a walk with the given letters, and the sum of the right sides of its steps. -/
def absorb : List V → (I → V) → Law ((I → V) × F2)
  | [], S => Law.pure (S, 0)
  | a :: w, S => (H.step a S).bind fun s => (absorb w s.1).map fun t => (t.1, s.2 + t.2)

/-- The last state alone. -/
def run (w : List V) (S : I → V) : Law (I → V) := (absorb H w S).map Prod.fst

theorem ex_run_nil (S : I → V) (f : (I → V) → ℝ) : (run H [] S).ex f = f S := rfl

theorem ex_run_cons (a : V) (w : List V) (S : I → V) (f : (I → V) → ℝ) :
    (run H (a :: w) S).ex f = (H.step a S).ex fun s => (run H w s.1).ex f := rfl

theorem ex_run_append (w w' : List V) (S : I → V) (f : (I → V) → ℝ) :
    (run H (w ++ w') S).ex f = (run H w S).ex fun T => (run H w' T).ex f := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append, ex_run_cons, ih]

theorem absorb_homogeneous (w : List V) (S : I → V) : absorb H.homogeneous w S = (run H w S).map (·, 0) := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih => simp only [absorb, ih]; rfl

variable [Fintype V] [Nonempty V] [Fintype I]

/-- The endpoints of a walk that absorbs the letters of `e`, and the sum that they are then known to have. -/
def compress (e : Equation V) : Law ((I ⊕ I → V) × F2) :=
  (unif (I → V)).bind fun S => (absorb H e.1 S).map fun t => (Sum.elim S t.1, e.2 + t.2)

/-- The same, read as a new equation. -/
def shorten (e : Equation V) : Law (Equation V) := (compress H e).map fun c => (Finset.univ.toList.map c.1, c.2)

omit [Fintype V] [Nonempty V] in
theorem total_endpoints {M : Type} [AddCommMonoid M] (g : V → M) (c : I ⊕ I → V) :
    total g (Finset.univ.toList.map c) = ∑ i, g (c i) := by
  rw [total, List.map_map, Finset.sum_map_toList]
  rfl

theorem stepError_nonneg (x : V → F2) (a : V) : 0 ≤ H.stepError x a := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _

theorem stepError_le_one (x : V → F2) (a : V) : H.stepError x a ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one _ _

namespace Reversible
variable {H} (h : Reversible H)
include h

omit [Fintype V] [Nonempty V] [Fintype I] in
theorem homogeneous : Reversible H.homogeneous := h

theorem ex_step (a : V) (φ : (I → V) → (I → V) → ℝ) :
    ((unif _).ex fun S => (H.step a S).ex fun s => φ S s.1) =
      (unif _).ex fun T => (H.step a T).ex fun s => φ s.1 T := by
  classical
  have sum (S) (ψ : (I → V) → ℝ) : ((H.step a S).ex fun s => ψ s.1) = ∑ T, (H.step a S).pr (·.1 = T) * ψ T :=
    ((H.step a S).map Prod.fst).ex_eq_sum ψ
  rw [ex_unif, ex_unif, Finset.sum_congr rfl fun S _ => sum S (φ S), Finset.sum_congr rfl fun T _ => sum T (φ · T),
    Finset.sum_comm]
  exact congrArg (· / _) (Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by rw [h a])

/-- A walk from a uniform state, read backwards, is a walk with the letters reversed. -/
theorem ex_run (w : List V) (φ : (I → V) → (I → V) → ℝ) :
    ((unif _).ex fun S => (run H w S).ex (φ S)) = (unif _).ex fun T => (run H w.reverse T).ex (φ · T) := by
  induction w generalizing φ with
  | nil => rfl
  | cons a w ih =>
    simp only [List.reverse_cons, ex_run_append, ex_run_cons, ex_run_nil]
    rw [h.ex_step a fun S U => (run H w U).ex (φ S), ← ih fun U T => (H.step a U).ex fun s => φ s.1 T]
    exact Law.ex_congr _ fun U => Law.ex_comm _ _ _

/-- Each state of a walk is uniform. -/
theorem stationary (w : List V) (f : (I → V) → ℝ) : ((unif _).ex fun S => (run H w S).ex f) = (unif _).ex f := by
  simp only [h.ex_run w fun _ => f, Law.ex_const]

/-- The sum of a walk is wrong only if one of its steps is. -/
theorem absorb_wrong (x : V → F2) (w : List V) :
    ((unif (I → V)).ex fun S => (absorb H w S).pr fun t => total x w + ∑ i, x (S i) + ∑ i, x (t.1 i) ≠ t.2) ≤
      total (H.stepError x) w := by
  induction w with
  | nil => simp [absorb, Law.pr_pure, F2.module_add_self]
  | cons a w ih =>
    rw [← h.stationary [a]] at ih
    refine le_trans ?_ (add_le_add (le_refl (H.stepError x a)) ih)
    rw [System.stepError, ← Law.ex_add]
    refine Law.ex_mono _ fun S => ?_
    rw [absorb, Law.pr_bind, ex_run_cons, (H.step a S).pr_eq, ← Law.ex_add]
    refine Law.ex_mono _ fun s => ?_
    rw [ex_run_nil, Law.pr_map]
    split_ifs with first
    · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (Law.pr_nonneg _ _))
    · have cancel : ∀ a w S U T y y' : F2, ¬a + S + U ≠ y → a + w + S + T ≠ y + y' → w + U + T ≠ y' := by decide
      rw [zero_add]
      exact Law.pr_mono _ fun t => cancel _ _ _ _ _ _ _ first

/-- The compressed equation is as true as the given one, unless a step is wrong. -/
theorem compress_wrong (x : V → F2) (e : Equation V) :
    ((compress H e).pr fun c => ∑ i, x (c.1 i) + c.2 ≠ residue x e) ≤ total (H.stepError x) e.1 := by
  have cancel : ∀ w S T y y' : F2, S + T + (y + y') ≠ w + y ↔ w + S + T ≠ y' := by decide
  simpa only [compress, Law.pr_bind, Law.pr_map, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, residue, cancel]
    using h.absorb_wrong x e.1

theorem bind_compress_wrong (x : V → F2) (μ : Law (Equation V)) (b : F2) :
    ((μ.bind (compress H)).pr fun c => ∑ i, x (c.1 i) + c.2 ≠ b) ≤ μ.pr (residue x · ≠ b) + load (H.stepError x) μ := by
  rw [Law.pr_bind, μ.pr_eq, load, ← Law.ex_add]
  refine μ.ex_mono fun e => ?_
  split_ifs with given
  · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (total_nonneg (stepError_nonneg H x) _))
  · rw [zero_add, ← not_not.1 given]
    exact h.compress_wrong x e

theorem ex_endpoint (e : Equation V) (i : I ⊕ I) (g : V → ℝ) :
    ((compress H e).ex fun c => g (c.1 i)) = (unif V).ex g := by
  have slot (i : I) : ((unif (I → V)).ex fun S => g (S i)) = (unif V).ex g :=
    ex_unif_comp (law_apply (K := fun _ => V) i) g
  rcases i with i | i
  · simpa only [compress, Law.ex_bind, Law.ex_map, Sum.elim_inl, Law.ex_const] using slot i
  · exact (h.stationary e.1 fun S => g (S i)).trans (slot i)

theorem wrong_shorten (x : V → F2) (μ : Law (Equation V)) :
    wrong x (μ.bind (shorten H)) ≤ wrong x μ + load (H.stepError x) μ := by
  refine le_trans (le_of_eq ?_) (h.bind_compress_wrong x μ 0)
  simp only [wrong, Law.pr_bind, shorten, Law.pr_map, residue, total_endpoints]

theorem load_shorten (g : V → ℝ) (μ : Law (Equation V)) :
    load g (μ.bind (shorten H)) = (2 * Fintype.card I : ℕ) * (unif V).ex g := by
  simp only [load, Law.ex_bind, shorten, Law.ex_map, total_endpoints, Law.ex_sum, h.ex_endpoint, Law.ex_const]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, two_mul, nsmul_eq_mul]

end Reversible

end RefutingSat.Dense.Walks
