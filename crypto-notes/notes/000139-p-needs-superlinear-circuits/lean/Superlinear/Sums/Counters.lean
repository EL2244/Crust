import Superlinear.Sums.Easy

/-! # Adding up a number from every site (Lemma 8.3(f))

Each site computes a number of its own, and then reads those of the other sites, which are few. So a total over the
whole network may be used to distinguish cases (operation O11 of the paper) or as an exponent (Lemma 10.9). -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {t : Budget} {A : Translations G Δ}
  {g g' s n : ℕ} {P : Δ → Prop} {F : Δ → ℝ} {q : Δ → ℕ}

/-! ## The total of an array of counters -/

/-- The total of an array of counters of `n` bits, modulo `2 ^ n`. -/
def counterTotal (Z : G → Word n) : Word n := bin n (∑ a, num (Z a))

theorem counterTotal_circ : HasCirc (counterTotal (G := G) (n := n)) (Fintype.card G * (5 * n)) :=
  (Circ.bin_sum (s := 0) fun a _ => by gates).mono (le_of_eq (by lengths))

/-- All sites find the same total. -/
theorem counterTotal_shift (Z : G → Word n) (b : G) : (counterTotal fun a => Z (a + b)) = counterTotal Z :=
  congrArg (bin n) (Equiv.sum_comp (Equiv.addRight b) fun a => num (Z a))

/-- If the total fits into a counter, nothing overflows. -/
theorem num_counterTotal {q : G → ℕ} (fits : ∑ a, q a < 2 ^ n) :
    num (counterTotal fun a => bin n (q a)) = ∑ a, q a := by
  have each (a : G) : num (bin n (q a)) = q a :=
    num_bin ((single_le_sum (f := q) (by simp) (mem_univ a)).trans_lt fits)
  simp only [counterTotal, each, num_bin fits]

/-- **Lemma 8.3(f).** Every site computes a number `q` with `s` gates, and `u` gates test a property `R` of a counter.
If the total fits into a counter, an array count tests whether it has this property. In the paper, the property is a
linear inequality. -/
theorem IsArrayCount.test_total (A : Translations G Δ) {R : ℕ → Prop} {u : ℕ}
    (circuit : HasCirc (fun δ => bin n (q δ)) s) (fits : ∀ δ, ∑ a, q (A.act a δ) < 2 ^ n)
    (hR : HasCirc (fun x : Word n => R (num x)) u) :
    IsArrayCount A (fun δ => 𝟙[R (∑ a, q (A.act a δ))]) (u + Fintype.card G * (5 * n) + s + 3 * n + 2) := by
  have given := IsArrayCount.test (A.withArray (Word n)) (hR.comp (counterTotal_circ.comp (Circ.snd Circ.id)))
  refine ((given.subst circuit).congr fun δ => ?_).mono (by lengths; omega)
  simp only [prod_act, arrays_act, counterTotal_shift fun a => bin n (q (A.act a δ)), num_counterTotal (fits δ),
    forall_const]

/-! ## Two more rules for easy functions

In both, `q` is the number that a site contributes. Computing it at all sites takes at most `g'` units, and the total
fits into a counter. The numbers 81 and 60 pay for adding, comparing and subtracting counters. -/

namespace Easy

/-- One unit pays for a counter of `t.w` bits at each site, and even for each pair of sites. -/
theorem counter_costs (few : t.Allows G) : Fintype.card G ≤ t.w * Fintype.card G ∧ t.w * Fintype.card G ≤ t.unit ∧
    t.w * Fintype.card G * Fintype.card G ≤ t.unit :=
  ⟨Nat.le_mul_of_pos_left _ t.w_pos, (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans few, few⟩

/-- Two cases, according to whether the total is at most the threshold `θ` or above it. -/
theorem cases (few : t.Allows G) (circuit : HasCirc (fun δ => bin (2 * t.w) (q δ)) s)
    (cost : s * Fintype.card G ≤ g' * t.unit) (fits : ∀ δ, ∑ a, q (A.act a δ) < 2 ^ (2 * t.w)) (θ : ℕ)
    (below : Easy t A g (fun δ => P δ ∧ ∑ a, q (A.act a δ) ≤ θ) F)
    (above : Easy t A g (fun δ => P δ ∧ θ < ∑ a, q (A.act a δ)) F) : Easy t A (2 * g + 2 * g' + 81) P F := by
  obtain ⟨_, _, _⟩ := counter_costs few
  -- Each case is multiplied by the test that it applies.
  have side (R : ℕ → Prop) (hR : HasCirc (fun x : Word (2 * t.w) => R (num x)) (12 * t.w + 1))
      (h : Easy t A g (fun δ => P δ ∧ R (∑ a, q (A.act a δ))) F) :
      Easy t A (g + (g' + 40)) P fun δ => 𝟙[R (∑ a, q (A.act a δ))] * F δ :=
    (h.mul (.test_total A circuit fits hR) (g' := g' + 40) (by linarith)).weaken le_rfl fun δ hδ =>
      ⟨fun holds => ⟨hδ, by simpa using holds⟩, rfl⟩
  have first := side (· ≤ θ) (by gates) below
  have second := side (¬· ≤ θ) (by gates) (by simpa using above)
  refine (first.add second).weaken (by omega) fun δ hδ => ⟨hδ, ?_⟩
  simp only [← add_mul, ind_add_ind_not, one_mul]

/-- Multiplying an integer by `2 ^ e` moves its scale `τ` down by `e`. If the scale would become negative, the value is
an integer, and the scale 0 will do. This is why halving is asked for only modulo 1. -/
theorem nearModOne_lower_scale (z : ℤ) (e τ : ℕ) : NearModOne 0 (2 ^ e * z / 2 ^ τ) (z / 2 ^ (τ - e)) := by
  rcases Nat.le_total e τ with le | le <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  · exact .of_eq (by rw [Nat.add_sub_cancel_left, pow_add]; field_simp)
  · convert NearModOne.intCast (2 ^ d * z) z using 1
    · push_cast
      field
    · simp

/-- An easy function with integer values may be multiplied by 2 to the power of the total, however large this is. -/
theorem mul_two_pow (few : t.Allows G) (circuit : HasCirc (fun δ => bin (2 * t.w) (q δ)) s)
    (cost : s * Fintype.card G ≤ g' * t.unit) (fits : ∀ δ, ∑ a, q (A.act a δ) < 2 ^ (2 * t.w))
    (integer : ∀ δ, ∃ z : ℤ, F δ = z) (h : Easy t A g P F) :
    Easy t A (g + g' + 60) P fun δ => 2 ^ (∑ a, q (A.act a δ)) * F δ := by
  obtain ⟨_, _, _⟩ := counter_costs few
  -- If the counters are given, every site subtracts their total from the scale.
  have subtract : HasCirc (fun p : (Δ × (G → Word (2 * t.w))) × Word (2 * t.w) =>
      (p.1.1, bin (2 * t.w) (num p.2 - num (counterTotal p.1.2)))) (Fintype.card G * (5 * (2 * t.w)) + 40 * t.w) := by
    gates [Circ.subtractor (2 * t.w), counterTotal_circ (G := G) (n := 2 * t.w)]
  have given : Easy t (A.withArray (Word (2 * t.w))) (g + 50) (fun p => P p.1)
      fun p => 2 ^ num (counterTotal p.2) * F p.1 := by
    refine h.transform _ subtract (by linarith) (fun b p => ?_) fun p hp room => ?_
    · simp only [prod_act, arrays_act, counterTotal_shift p.1.2]
    obtain ⟨z, value⟩ := integer p.1.1
    rw [Nat.add_mul] at room
    simp only [num_bin (by omega : num p.2 - num (counterTotal p.1.2) < 2 ^ (2 * t.w)), value]
    exact ⟨⟨hp, by omega⟩, nearModOne_lower_scale ..⟩
  -- The counters are guessed and checked.
  have checked := given.mul (IsArrayCount.check A circuit) (g' := g' + 8) (by lengths; linarith)
  refine (checked.sum (g' := 2) (by lengths; linarith)).weaken (by omega) fun δ hδ => ⟨fun _ _ => hδ, ?_⟩
  simp only [sum_ind_eq, num_counterTotal (fits δ)]

end Easy
end Superlinear
