import Mathlib

/-! Reed–Solomon codes: where two words agree, and interpolation. -/

noncomputable section

namespace Pke

open Finset

/-- The polynomial with coefficient vector `c`, evaluated at `x`. -/
def rsEval {R : Type} [CommSemiring R] {d : ℕ} (c : Fin d → R) (x : R) : R := ∑ a, c a * x ^ (a : ℕ)

private theorem eval_ofFn {R : Type} [CommSemiring R] [DecidableEq R] {d : ℕ} (c : Fin d → R) (x : R) :
    (Polynomial.ofFn d c).eval x = rsEval c x := by
  simp [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, rsEval]

/-- Two different polynomials of degree less than `d` take the same value at fewer than `d` points. -/
theorem card_rsEval_eq_lt {R : Type} [CommRing R] [IsDomain R] [Fintype R] [DecidableEq R] {d : ℕ}
    {c c' : Fin d → R} (h : c ≠ c') : #{x | rsEval c x = rsEval c' x} < d := by
  by_contra! hd
  refine h (Polynomial.injective_ofFn d
    (Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq {x | rsEval c x = rsEval c' x} ?_ fun x hx => ?_))
  · rw [← map_sub]
    exact (Polynomial.ofFn_degree_lt _).trans_le (by exact_mod_cast hd)
  · rw [eval_ofFn, eval_ofFn]
    exact (mem_filter.1 hx).2

/-- A collision bound for a Reed–Solomon code whose messages, places and symbols are encoded injectively. -/
theorem card_hash_lt {R S Q V : Type} [CommRing R] [IsDomain R] [Fintype R] [Fintype Q] [DecidableEq V] {Δ : ℕ}
    (e : S ↪ (Fin Δ → R)) (x : Q ↪ R) (y : R ↪ V) {s s' : S} (h : s ≠ s') :
    #{q | y (rsEval (e s) (x q)) = y (rsEval (e s') (x q))} < Δ := by
  classical
  refine lt_of_le_of_lt ?_ (card_rsEval_eq_lt (e.injective.ne h))
  rw [← card_map x]
  refine card_le_card fun z hz => ?_
  obtain ⟨q, hq, rfl⟩ := mem_map.1 hz
  exact mem_filter.2 ⟨mem_univ _, y.injective (mem_filter.1 hq).2⟩

end Pke
