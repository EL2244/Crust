import Proof.Sum
import Theorems.Rfc9380.Weierstrass
import Mathlib.Tactic.ComputeDegree

/-! # Collisions of the simplified SWU map of RFC 9380 -/
namespace HashToGroup.Proof
open Finset Polynomial
open Standards.Rfc9380 hiding g
open scoped Classical

variable {p m : ℕ} [NeZero p] [Standards.GF.OddPrime p] {F : Type} [Field F] [Fintype F] [DecidableEq F] [Basis F p m]
  [Basis.Lawful F] {sqrt : F → F} {A B Z : F}

private theorem card_roots_le {f : F[X]} (h0 : f.eval 0 ≠ 0) : #{z : F | f.eval z = 0} ≤ f.natDegree := by
  have hf : f ≠ 0 := fun e => h0 (by simp [e])
  exact (card_le_card (t := f.roots.toFinset) fun z hz => by simpa [hf] using hz).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' f))

/-- Off the exceptional inputs, T = Z u^2 solves one of two quadratic equations given by the abscissa. -/
theorem swu_abscissa (c : SSWU A B Z) {u : F} (hu : Z ^ 2 * u ^ 4 + Z * u ^ 2 ≠ 0) :
    let x := (map_to_curve_simple_swu sqrt A B Z u).1
    let T := Z * u ^ 2
    (x * A * (T ^ 2 + T) + B * (T ^ 2 + T + 1)) * (x * A * (T + 1) + B * (T ^ 2 + T + 1)) = 0 := by
  have hA := c.preconditions.1
  simp only [map_to_curve_simple_swu, inv0_eq, inv_eq_zero, if_neg hu]
  obtain ⟨w, hw, e⟩ : ∃ w, w * (Z ^ 2 * u ^ 4 + Z * u ^ 2) = 1 ∧ (Z ^ 2 * u ^ 4 + Z * u ^ 2)⁻¹ = w :=
    ⟨_, inv_mul_cancel₀ hu, rfl⟩
  obtain ⟨d, hd, e'⟩ : ∃ d, d * A = -B ∧ -B / A = d := ⟨_, div_mul_cancel₀ _ hA, rfl⟩
  rw [e, e', mul_eq_zero]
  split_ifs
  all_goals first
    | exact .inl (by linear_combination (1 + w) * ((Z * u ^ 2) ^ 2 + Z * u ^ 2) * hd - B * hw)
    | exact .inr (by linear_combination (1 + w) * ((Z * u ^ 2) ^ 2 + Z * u ^ 2) * hd - B * hw)

/-- On a curve without points of order two, fibres have at most four inputs, but for three exceptional inputs. -/
theorem collisions_swu_le (c : SSWU A B Z) (s : IsSqrt sqrt) (hg : ∀ x, Standards.Rfc9380.g A B x ≠ 0) :
    collisions (map_to_curve_simple_swu sqrt A B Z) ≤ 4 * Fintype.card F + 21 := by
  have hB := c.preconditions.2
  have hZ : Z ≠ 0 := fun e => c.criterion1 (is_square_iff.2 (e ▸ .zero))
  have hX : #{u : F | Z ^ 2 * u ^ 4 + Z * u ^ 2 = 0} ≤ 3 := by
    have h2 : #{u : F | (C Z * X ^ 2 + 1).eval u = 0} ≤ 2 :=
      (card_roots_le (by simp)).trans (by compute_degree)
    refine le_trans (card_le_card fun u hu => ?_) ((card_insert_le 0 _).trans (Nat.succ_le_succ h2))
    have : Z * u ^ 2 * (Z * u ^ 2 + 1) = 0 := by linear_combination (mem_filter.1 hu).2
    simpa [hZ] using this
  refine (collisions_le_of_exception (m := 4) {u : F | Z ^ 2 * u ^ 4 + Z * u ^ 2 = 0} fun P S hS => ?_).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hX (Nat.add_le_add_left hX 4)) _)
  let f : F[X] := (C (P.1 * A) * (X ^ 2 + X) + C B * (X ^ 2 + X + 1)) * (C (P.1 * A) * (X + 1) + C B * (X ^ 2 + X + 1))
  have hf : f ≠ 0 := mul_ne_zero (fun e => hB (by simpa using congrArg (eval 0) e))
    fun e => hB (by simpa using congrArg (eval (-1)) e)
  refine le_trans (card_le_card_of_injOn (t := f.roots.toFinset) (fun u => Z * u ^ 2) (fun u hu => ?_) ?_)
    ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans (by simp only [f]; compute_degree)))
  · obtain ⟨h, rfl⟩ := hS u hu
    rw [mem_coe, Multiset.mem_toFinset, mem_roots hf]
    simpa [f] using swu_abscissa (sqrt := sqrt) c (by simpa using h)
  · intro u hu u' hu' e
    have sg {u : F} (h : map_to_curve_simple_swu sqrt A B Z u = P) : sgn0 P.2 = sgn0 u :=
      h ▸ sswu_sgn0 u fun e => by
        have on := sswu_onCurve c s u
        generalize map_to_curve_simple_swu sqrt A B Z u = Q at e on
        exact hg Q.1 (on.symm.trans (by rw [e]; ring))
    exact eq_of_sq_eq (mul_left_cancel₀ hZ e) ((sg (hS u hu).2).symm.trans (sg (hS u' hu').2))

end HashToGroup.Proof
