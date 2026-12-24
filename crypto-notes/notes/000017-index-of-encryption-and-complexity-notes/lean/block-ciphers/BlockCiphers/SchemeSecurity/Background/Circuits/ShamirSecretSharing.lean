import Mathlib
import Foundations.Circuit.Boolean
import Foundations.Extra

/-! In Shamir's threshold sharing, the secret and the shares are values of a polynomial of degree less than τ.
Interpolation recovers the secret from τ shares (`recover_eq`) with a circuit of polynomial size
(`hasCirc_recover`). The secret can be changed by any amount while fewer than τ given shares stay fixed
(`exists_vanishing`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm.Shamir

open Finset Polynomial

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X] (ξ : Option X ↪ K) {τ : ℕ}

instance [Finite K] : Finite (degreeLT K τ) := .of_equiv _ (degreeLTEquiv K τ).symm.toEquiv

/-- The polynomial p evaluated at the point indexed by o. -/
noncomputable def value (p : degreeLT K τ) (o : Option X) : K := p.1.eval (ξ o)

/-- The secret obtained by interpolation from those shares v a for which m a = 1. -/
noncomputable def recover (m : X → F2) (v : X → K) : K :=
  (Lagrange.interpolate {a | m a = 1} (fun a => ξ (some a)) v).eval (ξ none)

omit [Fintype X] [DecidableEq X] in
theorem value_add (p q : degreeLT K τ) (o : Option X) : value ξ (p + q) o = value ξ p o + value ξ q o := eval_add

theorem recover_eq {m : X → F2} (hm : #{a | m a = 1} = τ) (p : degreeLT K τ) {v : X → K}
    (hv : ∀ a, m a = 1 → v a = value ξ p (some a)) : recover ξ m v = value ξ p none := by
  subst hm
  exact congrArg (eval (ξ none)) (Lagrange.eq_interpolate_of_eval_eq v
    (fun a _ b _ e => Option.some.inj (ξ.injective e)) (mem_degreeLT.1 p.2)
    fun a ha => (hv a (mem_filter.1 ha).2).symm).symm

omit [Fintype X] in
/-- The secret can be changed by any amount while a set of shares smaller than the threshold stays fixed. -/
theorem exists_vanishing {S : Finset X} (hS : #S < τ) (k : K) :
    ∃ q : degreeLT K τ, value ξ q none = k ∧ ∀ a ∈ S, value ξ q (some a) = 0 := by
  have node (o) (ho : o ∈ S.insertNone) :=
    Lagrange.eval_interpolate_at_node (fun o => o.elim k fun _ => 0) ξ.injective.injOn ho
  refine ⟨⟨_, mem_degreeLT.2 ((Lagrange.degree_interpolate_lt _ ξ.injective.injOn).trans_le ?_)⟩,
    node none (by simp), fun a ha => node (some a) (by simpa)⟩
  rw [card_insertNone]
  exact_mod_cast hS

variable [Bits K] [LinearBits K]

/-- A circuit for a computed value multiplied by a product of constants selected by input bits. -/
theorem hasCirc_prod_mul {α ι : Type} [Bits α] (T : Finset ι) (φ : ι → F2 → K) {z : ι → α → F2}
    (hz : ∀ i, IsProj (z i)) {f : α → K} {s : ℕ} (hf : HasCirc f s) :
    HasCirc (fun x => (∏ i ∈ T, φ i (z i x)) * f x) (s + #T * (len K * (2 * len K + 5))) := by
  induction T using Finset.cons_induction with
  | empty => simpa using hf
  | cons i T hi ih =>
    have mul (c : K) : HasCirc (fun p : α × K => c * p.2) (len K * (len K + 1)) :=
      (IsAffine.of_additive (mul_add c)).hasCirc.comp_proj IsProj.id.snd
    have step := HasCirc.ite (((hz i).comp IsProj.id.fst).hasCirc (s := 0)) (mul (φ i 1)) (mul (φ i 0))
    refine ((ih.share step).congr fun x => ?_).mono (by rw [card_cons]; exact le_of_eq (by ring))
    rcases F2.eq_zero_or_one (z i x) with h | h <;> simp [h, hi, mul_assoc]

theorem hasCirc_recover : HasCirc (fun p : (X → F2) × (X → K) => recover ξ p.1 p.2)
    (Fintype.card X * (Fintype.card X * (len K * (2 * len K + 5)) + len K)) := by
  let w (a a' : X) : K := (Lagrange.basisDivisor (ξ (some a)) (ξ (some a'))).eval (ξ none)
  have term (a : X) := hasCirc_prod_mul univ (fun a' b => if b = 1 then if a' = a then 1 else w a a' else
    if a' = a then 0 else 1) (z := fun a' (p : (X → F2) × (X → K)) => p.1 a') (fun _ => by fun_prop)
    (IsProj.hasCirc (f := fun p => p.2 a) (s := 0) (by fun_prop))
  refine ((HasCirc.sum univ fun a _ => term a).congr fun p => ?_).mono (by simp)
  simp only [recover, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis, eval_prod]
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [mul_comm, ← filter_ne', filter_filter, prod_filter]
    refine congrArg (· * p.2 a) (prod_congr rfl fun a' _ => ?_)
    by_cases h : a' = a <;> simp [h, ha, w]
  · rw [prod_eq_zero (mem_univ a) (by simp [ha]), zero_mul]

end Pke.Kdm.Shamir
