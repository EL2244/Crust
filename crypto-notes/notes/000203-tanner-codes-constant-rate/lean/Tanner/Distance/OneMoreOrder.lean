import Tanner.Distance.Columns
import Tanner.Distance.ManyExpansions
import Shared.LinearAlgebra.Subspaces

/-!
# Step 2: the cost of one more order

To raise the order of vanishing along a vertex from `j` to `j + 1`, we must kill a polynomial of degree at most
`D + b j`. The vanishing along the neighbours already gives this polynomial many roots, and only the rest of its degree
has to be met by new linear conditions.
-/

namespace Tanner.Stepanov
open Finset Hypergraph MvPowerSeries Module

variable {F Ω : Type} [Field F] {H : Hypergraph F 2 Ω} {b : Fin 2 → Fin 2 → ℕ} {D : ℕ}
  {V : Submodule F (Ω → MvPowerSeries (Fin 2) F)}

variable (H V) in
/-- The members of `V` that vanish to order `j w` along each vertex `w`. Along a vertex of part `i`, the order counts
the powers of the variable other than `xᵢ`. -/
def vanishing (j : Fin 2 × Set Ω → ℕ) : Submodule F V where
  carrier := {ψ | ∀ i ω k, ∀ l < j (H.vertex i ω), coeff (exponents i k l) (ψ.1 ω) = 0}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' h h' i ω k l hl := by simp [h i ω k l hl, h' i ω k l hl]
  smul_mem' c _ h i ω k l hl := by simp [h i ω k l hl]

variable [Fintype F] (hV : V ≤ expansions H b D) (hH : H.IsAdditive)
include hV hH

/-- A polynomial with more roots than its degree is zero. Here the neighbours supply all but `c` of the roots. -/
theorem next_order_vanishes {j : Fin 2 × Set Ω → ℕ} {ψ : V} (hψ : ψ ∈ vanishing H V j) {i : Fin 2} {ω : Ω} {l c : ℕ}
    (enough : D + b i i.rev * l < ∑ t, j (H.vertex i.rev (H.line i ω t)) + c)
    (conditions : ∀ k < c, coeff (exponents i (j (H.vertex i.rev ω) + k) l) (ψ.1 ω) = 0) (t : F) (k : ℕ) :
    coeff (exponents i k l) (ψ.1 (H.line i ω t)) = 0 := by
  classical
  obtain ⟨f, degree, hf⟩ := exists_column (mem_expansions.1 (hV ψ.2)) i ω l
  suffices f = 0 by simp [← hf, this]
  by_contra ne
  have roots : ∑ t, (j (H.vertex i.rev (H.line i ω t)) + if t = 0 then c else 0) ≤ f.natDegree := by
    refine Polynomial.sum_le_natDegree_of_hasseDeriv_eq_zero ne fun t _ k hk => ?_
    rw [← Polynomial.taylor_coeff, hf]
    rcases lt_or_ge k (j (H.vertex i.rev (H.line i ω t))) with old | new
    · exact exponents_rev i k l ▸ hψ i.rev _ l k old
    · obtain rfl : t = 0 := by_contra fun h => by rw [ite_eq_right h] at hk; omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le new
      rw [hH.zero]
      exact conditions k (by simpa using hk)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at roots
  omega

/-- **Step 2.** Raising the order along one vertex from `l` to `l + 1` takes at most `D + b l + 1` linear conditions,
less the sum of the orders along its neighbours. The subtraction stops at zero. -/
theorem finrank_vanishing_le [FiniteDimensional F V] [DecidableEq (Set Ω)] (j : Fin 2 × Set Ω → ℕ) (i : Fin 2) (ω : Ω) :
    finrank F (vanishing H V j) ≤
      finrank F (vanishing H V (Function.update j (H.vertex i ω) (j (H.vertex i ω) + 1))) +
        (D + b i i.rev * j (H.vertex i ω) + 1 - ∑ t, j (H.vertex i.rev (H.line i ω t))) := by
  generalize hc : D + b i i.rev * j (H.vertex i ω) + 1 - _ = c
  let conditions : V →ₗ[F] Fin c → F := .pi fun k =>
    coeff (exponents i (j (H.vertex i.rev ω) + k) (j (H.vertex i ω))) ∘ₗ .proj ω ∘ₗ V.subtype
  have raises : vanishing H V j ⊓ LinearMap.ker conditions ≤
      vanishing H V (Function.update j (H.vertex i ω) (j (H.vertex i ω) + 1)) := by
    rintro ψ ⟨old, new⟩ i' ω' k l hl
    rcases lt_or_ge l (j (H.vertex i' ω')) with lt | ge
    · exact old i' ω' k l lt
    have same : H.vertex i' ω' = H.vertex i ω := by_contra fun ne => by rw [Function.update_of_ne ne] at hl; omega
    obtain rfl : l = j (H.vertex i ω) := by rw [same] at hl ge; rw [Function.update_self] at hl; omega
    obtain ⟨rfl, t, rfl⟩ := hH.vertex_eq_iff.1 same.symm
    exact next_order_vanishes hV hH old (c := c) (by omega) (fun k hk => congrFun (LinearMap.mem_ker.1 new) ⟨k, hk⟩) t k
  rw [← Submodule.finrank_map_add_finrank_inf_ker conditions, add_comm]
  exact add_le_add (Submodule.finrank_mono raises) ((Submodule.finrank_le _).trans (by simp))

/-- In a connected graph, only zero vanishes to a high enough order along even one vertex. -/
theorem exists_vanishing_eq_bot [Finite Ω] [FiniteDimensional F V] (connected : H.Connected) :
    ∃ J, ∀ j i ω, J ≤ j (H.vertex i ω) → vanishing H V j = ⊥ := by
  have : Finite V := Module.finite_of_finite F
  have high : ∀ᶠ J in Filter.atTop, ∀ (ψ : V) i ω, (∀ k, ∀ l < J, coeff (exponents i k l) (ψ.1 ω) = 0) → ψ.1 ω = 0 := by
    refine Filter.eventually_all.2 fun ψ => Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun ω => ?_
    by_cases zero : ∀ m, coeff m (ψ.1 ω) = 0
    · exact .of_forall fun _ _ => MvPowerSeries.ext zero
    obtain ⟨m, ne⟩ := not_forall.1 zero
    obtain ⟨k, l, rfl⟩ := exists_exponents i m
    exact (Filter.eventually_gt_atTop l).mono fun J hJ h => absurd (h k l hJ) ne
  obtain ⟨J, high⟩ := high.exists
  refine ⟨J, fun j i ω hJ => (Submodule.eq_bot_iff _).2 fun ψ hψ => Subtype.ext (funext ?_)⟩
  exact connected.induction (P := fun ω => ψ.1 ω = 0) (high ψ i ω fun k l hl => hψ i ω k l (hl.trans_le hJ))
    (eq_zero_line (mem_expansions.1 (hV ψ.2)) hH)

end Tanner.Stepanov
