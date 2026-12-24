import AnyHardCode.Calculus.Products
import AnyHardCode.LargeField.Averaging.Chains

/-! # Carrying a chain along a matrix

We are given a chain on `V` and a matrix that spreads each vertex `v` over some vertices `u` of `U`. We want the chain on `U`
in which both ends of each edge have been spread. That would be a product of three shares, so we go in two steps, which are
Steps (5) and (7) in the proof of Lemma 8.1. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Finset Gate

variable {F : Type} [Field F] [Fintype F] [Coded F] {U V : Type} [Fintype U] [Coded U] [DecidableEq U] [Fintype V]
  [Coded V] [DecidableEq V]

/-- A chain for `Φ` whose edges lead from `U` to `V`, so that it has no boundary in `V`. -/
@[efficient] def spokes (Φ : Gate F U) (V : Type) [Fintype V] [Coded V] : Gate F (U × V) :=
  dual Φ (fun f e => f e.1) (fun _ _ _ _ _ _ => rfl) ⊓
    dual (ofEquations (fun t (_ : V → F) (_ : Unit) => t) fun _ _ _ _ _ _ => rfl) (fun f e => f e.2) fun _ _ _ _ _ _ => rfl

omit [DecidableEq U] [DecidableEq V] in
theorem shares_spokes {Φ : Gate F U} {s : F} {c : U × V → F} : (spokes Φ V).Shares s c ↔
    (∀ t f, Φ.Shares t f → ∑ e, c e * f e.1 = s * t) ∧ ∀ f : V → F, ∑ e, c e * f e.2 = 0 := by
  simp only [spokes, shares_inf, shares_dual, shares_ofEquations]
  exact and_congr_right' ⟨fun h f => by simpa using h 0 f, fun h t f zero => by rw [h, zero (), mul_zero]⟩

variable (Φ : Gate F U) (Ψ : Gate F V)

/-- **Step (5).** Each edge `(v, v')` joins the difference of the columns `v` and `v'` to its end `v'`. -/
@[efficient] def toSpokes (R : V × V → Line F) (L : U × V → Line F) :
    gate (chains Ψ) R ⋏ gate (averages Φ Ψ fun _ => 1) L ⊢
      gate (spokes Φ V) fun e => ⋁ w : V × Bool, R (w.1, e.2) ⋏ L (e.1, cond w.2 w.1 e.2) :=
  quadratic (τ := (V × V) × U × Bool) _ _ _ (fun t => t.1) (fun t => (t.2.1, cond t.2.2 t.1.1 t.1.2)) (fun t => (t.2.1, t.1.2))
    (fun t => cond t.2.2 1 (-1))
    (fun t => disjunct (fun w : V × Bool => R (w.1, t.1.2) ⋏ L (t.2.1, cond w.2 w.1 t.1.2)) (t.1.1, t.2.2))
    fun s c s' M chain matrix => by
      obtain ⟨maps, columns⟩ := shares_averages.1 matrix
      have total (w : U × V → F) :
          ∑ t : (V × V) × U × Bool, cond t.2.2 1 (-1) * (c t.1 * M (t.2.1, cond t.2.2 t.1.1 t.1.2)) * w (t.2.1, t.1.2) =
            ∑ e, c e * (∑ u, M (u, e.1) * w (u, e.2) - ∑ u, M (u, e.2) * w (u, e.2)) := by
        refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun e _ => ?_)
        rw [Fintype.sum_prod_type, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun u _ => by simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]; ring
      refine shares_spokes.2 ⟨fun t f shares => ?_, fun f => ?_⟩
      · exact (sum_terms _ _ _).trans
          ((total fun e => f e.1).trans ((shares_chains.1 chain _ _ (maps t f shares)).trans (mul_assoc ..).symm))
      · exact (sum_terms _ _ _).trans ((total fun e => f e.2).trans (by simp [← sum_mul, columns]))

/-- **Step (7).** The edges that end at `v` are continued along column `v`. -/
@[efficient] def ofSpokes {K L : U × V → Line F} {R : U × U → Line F} (d : ∀ u u' v, K (u, v) ⋏ L (u', v) ⊢ R (u, u')) :
    gate (spokes Φ V) K ⋏ gate (averages Φ Ψ fun _ => 1) L ⊢ gate (chains Φ) R :=
  quadratic (τ := (U × V) × U) _ _ _ (fun t => t.1) (fun t => (t.2, t.1.2)) (fun t => (t.1.1, t.2)) (fun _ => 1)
    (fun t => d t.1.1 t.2 t.1.2) fun s c s' M chain matrix => shares_chains.2 fun t f shares => by
      obtain ⟨maps, columns⟩ := shares_averages.1 matrix
      obtain ⟨value, closed⟩ := shares_spokes.1 chain
      have spread (e : U × V) :
          ∑ u, 1 * (c e * M (u, e.2)) * (f e.1 - f u) = s' * (c e * f e.1) - c e * ∑ u, M (u, e.2) * f u := by
        rw [← one_mul s', ← columns e.2, sum_mul, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      refine (sum_terms _ _ _).trans ((Fintype.sum_prod_type _).trans ((sum_congr rfl fun e _ => spread e).trans ?_))
      rw [sum_sub_distrib, ← mul_sum, value t f shares, closed fun v => ∑ u, M (u, v) * f u]
      ring

end AnyHardCode.LargeField
