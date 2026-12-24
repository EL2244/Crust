import CircularFlows.Definitions
import Shared.Algebra.Graphs.Planar.Examples

/-! # Tests of the definitions in the corollary on planar graphs

Its hypotheses hold for graphs that are not bipartite, namely long odd cycles. Without the hypothesis on odd girth, its
conclusion fails. -/

namespace CircularFlows
open SimpleGraph

variable {n : ℕ} [NeZero n]

theorem eq_add_one_of_adj {u v : Fin n} (adj : (cycleGraph n).Adj u v) : v = u + 1 ∨ u = v + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos n)
  rw [cycleGraph_eq_circulantGraph] at adj
  exact adj.2.symm.imp eq_add_of_sub_eq' eq_add_of_sub_eq'

section
open Fin.CommRing

/-- A walk around a cycle moves by a sum of terms ±1. -/
theorem exists_displacement {u v : Fin n} (p : (cycleGraph n).Walk u v) :
    ∃ d : ℤ, v = u + (d : Fin n) ∧ d.natAbs ≤ p.length ∧ d.natAbs % 2 = p.length % 2 := by
  induction p with
  | nil => exact ⟨0, by simp, le_rfl, rfl⟩
  | cons adj p ih =>
    obtain ⟨d, eq, short, parity⟩ := ih
    rw [Walk.length_cons]
    obtain step | step := eq_add_one_of_adj adj
    · exact ⟨d + 1, by push_cast; linear_combination eq + step, by omega, by omega⟩
    · exact ⟨d - 1, by push_cast; linear_combination eq - step, by omega, by omega⟩

/-- A closed walk of odd length goes all the way around a cycle. -/
theorem le_length_of_odd {v : Fin n} (p : (cycleGraph n).Walk v v) (odd : Odd p.length) : n ≤ p.length := by
  obtain ⟨d, eq, short, parity⟩ := exists_displacement p
  have dvd : (n : ℤ) ∣ d := (CharP.intCast_eq_zero_iff (Fin n) n d).1 (by linear_combination -eq)
  rw [Nat.odd_iff] at odd
  exact (Nat.le_of_dvd (by omega) (Int.natAbs_dvd_natAbs.2 dvd)).trans short

end

/-- A cycle is planar: put its vertices on a parabola, and draw the edges as chords. -/
theorem cycleGraph_isPlanar : (cycleGraph n).IsPlanar := by
  -- An edge joins consecutive vertices, or the first and the last.
  have edge {a b : Fin n} (lt : a.val < b.val) (adj : (cycleGraph n).Adj a b) :
      b.val = a.val + 1 ∨ a.val = 0 ∧ b.val + 1 = n := by
    have next (c : Fin n) : (c + 1).val = c.val + 1 ∨ (c + 1).val = 0 ∧ c.val + 1 = n := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      exact (Nat.lt_or_eq_of_le c.isLt).imp Nat.mod_eq_of_lt fun (h : c.val + 1 = n) => ⟨by rw [h, Nat.mod_self], h⟩
    have ha := next a
    have hb := next b
    obtain rfl | rfl := eq_add_one_of_adj adj <;> omega
  let p (a : Fin n) : ℝ × ℝ := (a.val, a.val ^ 2)
  have chord {a b : Fin n} (lt : a.val < b.val) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {z}
      (eq : p a + t • (p b - p a) = z) : a.val < z.1 ∧ z.1 < b.val ∧ z.2 - z.1 ^ 2 = (z.1 - a.val) * (b.val - z.1) := by
    have gap : (0 : ℝ) < b.val - a.val := sub_pos.2 (Nat.cast_lt.2 lt)
    simp only [← eq, p, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact ⟨by linarith [mul_pos ht.1 gap], by linarith [mul_pos (sub_pos.2 ht.2) gap], by ring⟩
  refine isPlanar_of_segments p (fun a b eq => Fin.ext (Nat.cast_injective (congrArg Prod.fst eq)))
    (fun a b lt _ v t ht eq => ?_) fun a b lt adj c d lt' adj' s hs t ht eq => ?_
  · obtain ⟨left, right, height⟩ := chord lt ht eq
    exact (mul_pos (sub_pos.2 left) (sub_pos.2 right)).ne' (height.symm.trans (sub_self _))
  · -- Two edges over the same point are nested, and then the longer one is higher.
    obtain ⟨left, right, height⟩ := chord lt hs eq
    obtain ⟨left', right', height'⟩ := chord lt' ht rfl
    generalize p c + t • (p d - p c) = z at *
    have nested {a b c d : ℕ} (hca : c ≤ a) (hbd : b ≤ d) (left : a < z.1) (right : z.1 < b)
        (same : (z.1 - a) * (b - z.1) = (z.1 - c) * (d - z.1)) : a = c ∧ b = d := by
      have hca : (c : ℝ) ≤ a := Nat.cast_le.2 hca
      have hbd : (b : ℝ) ≤ d := Nat.cast_le.2 hbd
      constructor <;> refine Nat.cast_injective (R := ℝ) (le_antisymm ?_ ?_) <;>
        nlinarith only [hca, hbd, left, right, same]
    have := Nat.cast_lt.1 (left.trans right')
    have := Nat.cast_lt.1 (left'.trans right)
    have := edge lt adj
    have := edge lt' adj'
    have := fun h h' => nested h h' left right (height.symm.trans height')
    have := fun h h' => nested h h' left' right' (height'.symm.trans height)
    omega

/-- The cycle of length `n` is planar and has odd girth at least `n`. -/
theorem cycle_meets_hypotheses : (cycleGraph n).IsPlanar ∧ OddGirthAtLeast (cycleGraph n) n :=
  ⟨cycleGraph_isPlanar, fun _ p _ => le_length_of_odd p⟩

/-- A homomorphism to the cycle of length `n` requires odd girth at least `n`. -/
theorem oddGirth_of_homomorphism {V : Type} {G : SimpleGraph V} (f : G →g cycleGraph n) : OddGirthAtLeast G n :=
  fun _ p _ => p.length_map f ▸ le_length_of_odd (p.map f)

/-- The complete graph on four vertices is planar, and has no homomorphism to a cycle, since three colors suffice for a cycle. -/
theorem planar_without_homomorphism {k : ℕ} (pos : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin 4)).IsPlanar ∧ IsEmpty ((⊤ : SimpleGraph (Fin 4)) →g cycleGraph (2 * k + 1)) :=
  ⟨isPlanar_top_fin_four, ⟨fun f =>
    let color := (cycleGraph.tricoloring _ (by omega)).comp f
    absurd (Fintype.card_le_of_injective color color.injective_of_top_hom) (by decide)⟩⟩

end CircularFlows
