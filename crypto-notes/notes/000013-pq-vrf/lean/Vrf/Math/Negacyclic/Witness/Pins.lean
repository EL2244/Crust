import Vrf.Math.Negacyclic.Main
import Vrf.Math.Negacyclic.Witness.Controls
/-! # Instances at which the bounds are sharp, and values of the definitions -/
noncomputable section
namespace Vrf.Math.Negacyclic
open Common Digest Vrf.Math.Ring Finset
open scoped ENNReal

/-- X - 2 modulo 17 in degree 4 meets the premise on the norm at κ = 1 and not at κ = 0. It has a nonzero annihilator, and
windows of width 3 are onto while the whole element is not. -/
theorem short_sharp : let x : Unit → Poly 4 ℤ := fun _ => X - 2
    x () ≠ 0 ∧ (∑ j, x () j ^ 2) ^ 4 < 17 ^ (2 * (1 + 1)) ∧ ¬ (∑ j, x () j ^ 2) ^ 4 < 17 ^ (2 * (0 + 1)) ∧
    (∃ y ≠ 0, cast (ZMod 17) (x ()) * y = 0) ∧ Onto 3 (red 17 x) ∧ ¬ Onto 4 (red 17 x) := by
  refine ⟨by decide, by decide, by decide, ⟨.of ![8, 4, 2, 1], by decide, by decide⟩,
    Main.short 4 17 1 3 Unit _ () (by norm_num) (by decide) (by decide) le_rfl, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h 0 1
  have := congrArg (ev (d := 4) (RingHom.id (ZMod 17)) 2 (by decide)) (funext fun j => ha j (Fin.is_lt _) : (_ : Poly 4 (ZMod 17)) = 1)
  rw [Fintype.sum_unique, map_mul, map_one] at this
  exact absurd (this.symm.trans (mul_eq_zero_of_right _ (by decide))) (by decide)
theorem not_dvd_pow {d n : ℕ} [Pow2 d] (hn : n < d) : ¬ (1 + X) ^ (n + 1) ∣ cast (ZMod 2) ((1 + X) ^ n : Poly d ℤ) := fun h => by
  have := dvd_poly hn h
  have e : cast (ZMod 2) ((1 + X) ^ n : Poly d ℤ) = ofPoly ((1 + Polynomial.X) ^ n) := by simp
  have m : (1 + Polynomial.X : Polynomial (ZMod 2)).Monic := by rw [add_comm]; exact Polynomial.monic_X_add_C 1
  have g (k : ℕ) : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ k).natDegree = k := by
    rw [m.natDegree_pow, natDegree_one_add_X, mul_one]
  rw [e, poly_ofPoly ((Polynomial.natDegree_lt_iff_degree_lt (m.pow n).ne_zero).1 (by rwa [g]))] at this
  exact absurd (Polynomial.natDegree_le_of_dvd this (m.pow n).ne_zero) (by rw [g, g]; omega)
/-- Short elements that vanish at a root of X^256 + 1 modulo q1 and q3. -/
def low1 : Poly 256 ℤ := .of fun k => [5541, -5414, 7513].getD k 0
def low3 : Poly 256 ℤ := .of fun k => [-935, 9598, -2070].getD k 0
theorem not_onto {S T ι : Type} [CommRing S] [CommRing T] [Fintype ι] (φ : S →+* T) (ζ : T) (h : ζ ^ 256 = -1) (n : (0 : T) ≠ 1)
    {x : ι → Poly 256 S} (e : ∀ l, ev φ ζ h (x l) = 0) : ¬ Onto 256 x := fun o => by
  obtain ⟨a, ha⟩ := o 0 1
  exact n <| by simpa [e] using congrArg (ev φ ζ h) (funext fun j => ha j (Fin.is_lt _) : (_ : Poly 256 S) = 1)
/-- At both primes and d = 256, a short entry that is no unit makes the widths 113 and 114 onto, and not the whole row. Modulo 2^15
the entry (1 + X)^252 makes the width 4 onto and not the whole row, and the entry 3 makes the whole row onto. -/
theorem onto_holds : (Onto 113 (red q1 fun _ : Fin 9 => low1) ∧ ¬ Onto 256 (red q1 fun _ : Fin 9 => low1)) ∧
    (Onto 114 (red q3 fun _ : Fin 9 => low3) ∧ ¬ Onto 256 (red q3 fun _ : Fin 9 => low3)) ∧
    (let x := red (2 ^ 15) fun _ : Fin 9 => ((1 + X) ^ 252 : Poly 256 ℤ); Onto 4 x ∧ ¬ Onto 256 x) ∧
    Onto 256 (red (2 ^ 15) fun _ : Fin 9 => ((3 : ℤ) : Poly 256 ℤ)) :=
  ⟨⟨Main.widths.1.1 _ _ 0 (by decide +kernel) (by decide +kernel) _ le_rfl,
      not_onto (.id _) 265431755914116 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
    ⟨Main.widths.2.1 _ _ 0 (by decide +kernel) (by decide +kernel) _ le_rfl,
      not_onto (.id _) 2027059695197123 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
    ⟨Main.scalars 256 15 4 _ _ fun h => not_dvd_pow (n := 252) (by norm_num) (h 0),
      not_onto (ZMod.castHom (show 2 ∣ 2 ^ 15 by norm_num) (ZMod 2)) 1 (by decide +kernel) (by decide) fun _ => by
        rw [red, ev_map, map_pow, map_add, map_one, ev_X]; decide +kernel⟩,
    Main.scalar 256 _ _ _ _ 0 3 rfl ⟨10923, -1, by norm_num⟩⟩
/-- Each row has its own window, and a place cannot come twice. -/
theorem window_rows : Window 1 (![(0, 0), (1, 128)] : Fin 2 → Fin 2 × Fin 256) ∧
    ¬ Window 256 (![(0, 5), (0, 5)] : Fin 2 → Fin 2 × Fin 256) :=
  ⟨⟨by decide, by decide +kernel⟩, fun h => absurd (h.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)⟩
/-- Picked coefficients in degree 2 modulo 10, from two rows and two columns. -/
theorem pick_value : pick (S := ZMod 10) ![.of ![1, 2], (.of ![0, 1] : Poly 2 _)] ![((1 : Fin 2), 0), (0, 1)] ![0, 5]
    ![![.of ![1, 1], .of ![4, 0]], ![.of ![3, 1], .of ![0, 2]]] = ![9, 2] := by decide
/-- At q = 41 and Δ = 10 the two sets have 2Δ - 1 = 19 and (q + 1)/2 = 21 elements, so both bounds are met with equality. -/
theorem floors_sharp : (∀ y : ZMod 41, y ∈ sameFloor 41 10 ↔ |y.valMinAbs| ≤ 9) ∧
    (∀ y : ZMod 41, y ∈ sameFloor4 41 10 ↔ |y.valMinAbs| ≤ 10) ∧ 41 ≡ 1 [MOD 4 * 10] := by
  unfold sameFloor sameFloor4; simp only [Set.mem_ofPred_eq]; decide +kernel
/-- At category 1, for the entry that is no unit, the residues A·x and 0 have equal floors at 64 places of one row with chance at most 2^-1407, and
floors equal modulo 4 with chance at most 0.51^64. -/
theorem agree_at : let x := red q1 fun _ : Fin 9 => low1
    let φ := pick x (fun i : Fin 64 => ((), (250 + i.castLE (by omega) : Fin 256))) 0
    (unif _).toOuterMeasure {A | ∀ t, (φ A t).val / 2 ^ 25 = 0} ≤ 2⁻¹ ^ 1407 ∧
      (unif _).toOuterMeasure {A | ∀ t, (φ A t).val / 2 ^ 25 % 4 = 0} ≤ (51 / 100) ^ 64 := by
  intro x φ
  have := Main.agree 256 q1 (2 ^ 25) _ _ _ 64 x _ 0 φ 0 (by norm_num)
    (Main.widths.1.1 _ _ 0 (by decide +kernel) (by decide +kernel) _ (by norm_num)) window_controls.1 fun A => sub_zero _
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.zero_div, Nat.zero_mod, Fintype.card_fin] at this
  exact ⟨this.1.trans (div_pow_lt (a := 2) (by decide +kernel) (by decide +kernel)).le,
    this.2 Main.primes.2.2.1 (by norm_num)⟩
/-- The edge of the exception at m = 4: (1 + X)^253 is deep and (1 + X)^252 is not. -/
theorem deep_edge : Deep 4 (fun _ : Unit => ((1 + X) ^ 253 : Poly 256 ℤ)) ∧ ¬ Deep 4 fun _ : Unit => ((1 + X) ^ 252 : Poly 256 ℤ) :=
  ⟨fun _ => by simp, fun h => not_dvd_pow (n := 252) (by norm_num) (h ())⟩
/-- Uniform ternary coefficients are -1, 0, 1 with chance 1/3 each and meet the premise on parities at r = 2/3. The
exception has chance at least 3^(-256n), that of the zero vector. -/
theorem ternary_pin : (∀ z ∈ ({-1, 0, 1} : Set ℤ), interval (-1) 2 z = 3⁻¹) ∧
    (∀ b : ZMod 2, (interval (-1) 2).toOuterMeasure {z | (z : ZMod 2) = b} ≤ 2 / 3) ∧ ∀ n m, (3⁻¹ ^ 256) ^ n ≤ deep n m := by
  have h : ∀ z ∈ ({-1, 0, 1} : Set ℤ), interval (-1) 2 z = 3⁻¹ := fun z hz => by
    rw [interval, PMF.monad_map_eq_map, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    rcases hz with rfl | rfl | rfl <;> simp
  refine ⟨h, parity_le, fun n m => ?_⟩
  refine le_trans (le_of_eq ?_) ((PMF.toOuterMeasure_apply_singleton _ 0).ge.trans (PMF.toOuterMeasure_mono _ ?_))
  · change _ = ∏ _ : Fin n, ∏ _ : Fin 256, interval (-1) 2 0
    simp [h 0 (by simp)]
  · rintro _ ⟨rfl, -⟩ l; simp
/-- The vector (2 + 2X) is nonzero modulo 4 and zero modulo 2, and 2·t is not 0 modulo 2^15 at t = 1. -/
theorem oneScalar_met : let x : Unit → Poly 256 ℤ := fun _ => 2 + 2 * X
    red (2 ^ (1 + 1)) x ≠ 0 ∧ red (2 ^ (0 + 1)) x = 0 ∧ (2 ^ 1 * 1 : ZMod 32768) ≠ 0 :=
  ⟨fun h => absurd (cast_zmod_eq_zero.1 (congrFun h ()) 0) (by decide +kernel),
    funext fun _ => cast_zmod_eq_zero.2 (natCast_dvd.1 ⟨1 + X, by norm_num [mul_add]⟩), by decide +kernel⟩
end Vrf.Math.Negacyclic
