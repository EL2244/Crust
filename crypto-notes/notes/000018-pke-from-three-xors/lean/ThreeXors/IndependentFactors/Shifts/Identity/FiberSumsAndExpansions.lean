import ThreeXors.IndependentFactors.Shifts.Reduction.DataOfErrorTerms

/-! # Tools for the identity

A weighted sum of sums over fibers is a single sum (`sum_mul_sum_fiber`, equation (27.1) of the paper). Expanding a
vertex in its descendants does not change its value (`ev_ex` and `ev_toLeaves`, Lemma 27.1(b)). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- A weighted sum of sums over fibers is a single sum, provided that no fiber with a nonzero sum is left out. -/
theorem sum_mul_sum_fiber {B I R : Type} [DecidableEq B] [Semiring R] {T : Finset B} (s : Finset I) (β : I → B)
    (W : B → R) (a : I → R) (h : ∀ b ∉ T, ∑ i ∈ s with β i = b, a i = 0) :
    ∑ b ∈ T, W b * ∑ i ∈ s with β i = b, a i = ∑ i ∈ s, W (β i) * a i := by
  rw [sum_subset (subset_union_left (s₂ := s.image β)) fun b _ hb => by rw [h b hb, mul_zero],
    ← sum_fiberwise_of_maps_to (g := β) fun i hi => mem_union_right T (mem_image_of_mem β hi)]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

/-- Tables that agree at the common zeros of a family become equal when multiplied by the indicator of these zeros. -/
theorem zeros_mul_congr {X ι : Type} [Fintype ι] {κ : ι → Table X} {y y' : Table X}
    (e : ∀ x, (∀ i, κ i x = 0) → y x = y' x) : BiasedNoise.zeros κ * y = BiasedNoise.zeros κ * y' := by
  funext x
  by_cases hx : ∀ i, κ i x = 0
  · rw [Pi.mul_apply, Pi.mul_apply, e x hx]
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    have : BiasedNoise.zeros κ x = 0 := (Finset.prod_apply ..).trans
      (prod_eq_zero (mem_univ i) (by rw [Pi.add_apply, F2.eq_one_of_ne_zero hi]; rfl))
    rw [Pi.mul_apply, Pi.mul_apply, this, zero_mul, zero_mul]

namespace Ledger
variable (S : Ledger) (k : S.FKey)

theorem ev_C (T : S.Tb) : S.ev k (C T) = T := eval_C _

/-- Expanding a vertex does not change its value, as long as the expansion stays within the depth of the keys. -/
theorem ev_ex (ν : Node S.toSetting) {d : ℕ} (h : d = 0 ∨ ν.2.length + d ≤ S.depth) :
    S.ev k (S.ex ν d) = S.ev k (S.sym ν) := by
  unfold ex sym
  split_ifs
  · exact (S.F.eval_expand fun β hβ => S.F.opens_value k (by simp only [List.length_append]; omega)).trans
      (eval_X _).symm
  · rfl

/-- A valid planted root is a base root. -/
theorem isBase_of_planted {n y a K e} (h : S.Before n (.rek y a K e)) : S.IsBase (.rek y a K e) := by
  induction n with
  | zero => exact h
  | succ n ih => exact h.elim ih False.elim

end Ledger

namespace Engine
variable (S : Engine) (k : S.FKey)

/-- Expanding down to the leaves does not change the value of a polynomial. -/
theorem ev_toLeaves (f : S.P) : S.ev k (S.toLeaves f) = S.ev k f := by
  refine S.F.eval_expandAll (A := Set.univ) (by simp) fun ν _ β hβ => S.F.opens_value k ?_
  have : (S.F.cl ν).2.length = ν.2.length := List.length_map _
  simp only [List.length_append]
  split at hβ <;> simp only [Setting.depth, Setting.d₀] at hβ ⊢ <;> omega

/-- Planted roots with the bit 1 exist only at the inputs. -/
theorem keys_one {u : S.Us} (h : u.1.chain ≠ .inp) (ty a y) : S.keys u ty 1 a y = 0 :=
  sum_eq_zero fun _ _ => dite_eq_right fun r => (S.isBase_of_planted r).2.2.2.elim one_ne_zero h

end Engine

end Pke.IndependentFactors.Shift
