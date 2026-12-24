import Model
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.OfFn
/- Runs, and polynomials with coefficients in a vector space. -/
open Finset
namespace Masks

variable {K : Type} [Field K] {F A : Type} [AddCommGroup F] [Module K F] [AddCommGroup A] [Module K A]
  {Ctx Var : Type} {N t : ℕ}

theorem eval_add (f f' : Fin t → F) (y : K) : eval (f + f') y = eval f y + eval f' y := by
  simp [eval, sum_add_distrib]

theorem eval_sub (f f' : Fin t → F) (y : K) : eval (f - f') y = eval f y - eval f' y := by
  simp [eval, smul_sub]

/-- A polynomial of degree below `t`, times a vector. -/
theorem eval_coeff (p : Polynomial K) (hp : p.degree < t) (a : F) (y : K) :
    eval (fun d : Fin t => p.coeff d • a) y = p.eval y • a := by
  rw [Polynomial.eval_eq_sum_degreeLTEquiv (Polynomial.mem_degreeLT.mpr hp), sum_smul]
  exact sum_congr rfl fun d _ => by rw [smul_smul, mul_comm]; rfl

/-- A polynomial of degree below `t` with given values at `0` and at fewer than `t` nonzero points. -/
theorem exists_poly {x : Fin N → K} (inj : Function.Injective x) (ne : ∀ i, x i ≠ 0)
    (C : Finset (Fin N)) (hC : #C < t) (r0 : K) (r : Fin N → K) :
    ∃ p : Polynomial K, p.degree < t ∧ p.eval 0 = r0 ∧ ∀ i ∈ C, p.eval (x i) = r i := by
  classical
  let v : Option (Fin N) → K := fun o => o.elim 0 x
  have hv : Function.Injective v := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (ne j)
    · exact absurd h (ne i)
    · rw [inj h]
  refine ⟨Lagrange.interpolate (insertNone C) v (fun o => o.elim r0 r), ?_, ?_, fun i hi => ?_⟩
  · refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ hv.injOn) ?_
    rw [card_insertNone]; exact_mod_cast hC
  · exact Lagrange.eval_interpolate_at_node (i := none) _ hv.injOn (by simp)
  · exact Lagrange.eval_interpolate_at_node (i := some i) _ hv.injOn (by simpa using hi)

namespace Scheme
variable (S : Scheme K F A Ctx Var N)

/-- What one event says of a sharing and a table of masks. -/
def Fits (f : Fin t → F) (w : Ctx → Var → K) : Event K F A Ctx Var N → Prop
  | .ask m i y => S.answer f w m i = y
  | .corrupt i s => S.state f w i = s

theorem fits_run (f : Fin t → F) (w) (adv) : ∀ e ∈ S.run f w adv, S.Fits f w e := by
  induction adv with
  | stop => simp [run]
  | ask m i next ih => intro e he; rcases List.mem_cons.mp he with rfl | he; exacts [rfl, ih _ e he]
  | corrupt i next ih => intro e he; rcases List.mem_cons.mp he with rfl | he; exacts [rfl, ih _ e he]

theorem run_congr (f f' : Fin t → F) (w w') (adv) (h : ∀ e ∈ S.run f w adv, S.Fits f' w' e) :
    S.run f' w' adv = S.run f w adv := by
  induction adv with
  | stop => rfl
  | ask m i next ih =>
    have e : S.answer f' w' m i = S.answer f w m i := h _ List.mem_cons_self
    simp only [run, e]
    rw [ih _ fun e he => h e (List.mem_cons_of_mem _ he)]
  | corrupt i next ih =>
    have e : S.state f' w' i = S.state f w i := h _ List.mem_cons_self
    simp only [run, e]
    rw [ih _ fun e he => h e (List.mem_cons_of_mem _ he)]

/-- The change `(g, s)` to the sharing and the masks is invisible in `τ`. -/
def Unseen (τ : List (Event K F A Ctx Var N)) (g : Fin t → F) (s : Ctx → Var → K) : Prop :=
  (∀ m, ∀ i ∈ asked τ m, S.answer g s m i = 0) ∧
  ∀ i ∈ corrupted τ, eval g (S.x i) = 0 ∧ ∀ m v, i ∈ S.holders v → s m v = 0

theorem answer_add (f g : Fin t → F) (w s m i) :
    S.answer (f + g) (w + s) m i = S.answer f w m i + S.answer g s m i := by
  simp only [answer, eval_add, map_add, Pi.add_apply]; abel

theorem run_shift {τ} {g : Fin t → F} {s} (h : S.Unseen τ g s) (f w adv) :
    S.run (f + g) (w + s) adv = τ ↔ S.run f w adv = τ := by
  have key : ∀ e ∈ τ, (S.Fits (f + g) (w + s) e ↔ S.Fits f w e) := by
    rintro (⟨m, i, y⟩ | ⟨i, st⟩) he
    · simp only [Fits, answer_add, h.1 m i (by simp only [asked, mem_filter, mem_univ, true_and]; exact ⟨y, he⟩),
        add_zero]
    · obtain ⟨a, b⟩ := h.2 i (by simp only [corrupted, mem_filter, mem_univ, true_and]; exact ⟨st, he⟩)
      have : S.state (f + g) (w + s) i = S.state f w i := by
        simp only [state, eval_add, a, add_zero, Prod.mk.injEq, true_and]
        funext m v
        split_ifs with hv
        · simp [b m v hv]
        · rfl
      simp only [Fits, this]
  constructor <;> intro e
  · rw [S.run_congr _ f _ w adv fun x hx => (key x (e ▸ hx)).mp (S.fits_run _ _ _ x hx), e]
  · rw [S.run_congr _ (f + g) _ (w + s) adv fun x hx => (key x (e ▸ hx)).mpr (S.fits_run _ _ _ x hx), e]

/-- Every admissible change to the sharing can be absorbed by the masks. -/
def Absorbs (t : ℕ) : Prop :=
  ∀ τ (g : Fin t → F), #(corrupted τ) < t → (∀ i ∈ corrupted τ, eval g (S.x i) = 0) →
    (Quorum t τ → eval g (0 : K) = 0) → ∃ s, S.Unseen τ g s

theorem Absorbs.only {S : Scheme K F A Ctx Var N} (h : S.Absorbs (t + 1)) : S.Only (t + 1) t := by
  intro adv τ f f' hC _ h0 hc
  obtain ⟨s, hs⟩ := h τ (f' - f) (by omega) (fun i hi => by rw [eval_sub, hc i hi, sub_self])
    (fun _ => by rw [eval_sub, h0, sub_self])
  refine Nat.card_congr ((Equiv.addRight s).subtypeEquiv fun w => ?_)
  rw [← S.run_shift hs f w adv, add_sub_cancel]; rfl

theorem Absorbs.hide {S : Scheme K F A Ctx Var N} (h : S.Absorbs (t + 1)) : S.Hide (t + 1) t := by
  intro adv τ a a' hC hq
  obtain ⟨p, p1, p2, p3⟩ := exists_poly S.x_inj S.x_ne (corrupted τ) (Nat.lt_succ_of_le hC) 1 0
  obtain ⟨s, hs⟩ := h τ (fun d => p.coeff d • (a' - a)) (by omega)
    (fun i hi => by rw [eval_coeff p p1, p3 i hi]; simp) (fun q => absurd q hq)
  refine Nat.card_congr ((Equiv.addRight (fun d : Fin (t + 1) => p.coeff d • (a' - a), s)).subtypeEquiv fun y => ?_)
  rw [← S.run_shift hs y.1 y.2 adv]
  refine and_congr ?_ Iff.rfl
  change _ ↔ eval (y.1 + fun d : Fin (t + 1) => p.coeff d • (a' - a)) (0 : K) = a'
  rw [eval_add, eval_coeff p p1, p2, one_smul]
  exact ⟨fun e => by rw [e]; abel, fun e => add_right_cancel (b := a' - a) (by rw [e]; abel)⟩
end Scheme

end Masks
