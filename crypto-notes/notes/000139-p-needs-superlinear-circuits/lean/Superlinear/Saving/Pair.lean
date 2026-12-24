import Superlinear.Saving.Gadgets

/-! # Rewriting one pair of wires (Lemma 11.3)

The first term of the crossing identity has a thin inward gadget, and the second has a thin outward gadget. Either term
can also be cut the wrong way, with all the bits of the old wires. After the outward merge this costs only rounding, and
after the inward merge it costs a constant factor. So if we average over the two merges, with nearly all the weight on
the outward one, then both terms have less energy than the old wires.

The identity is of use only if the two loads are nearly equal. If they are not, the outward gadget saves energy just by
making them equal. -/

noncomputable section
namespace Superlinear
open Finset

/-- The weight of the outward merge, the paper's `α = 204 H²`. Two loads count as nearly equal if they differ by at most
one part in `H = 10240`. -/
def outwardWeight : ℕ := 204 * 10240 ^ 2

/-- The weight of the inward merge, the paper's `α'`. -/
def inwardWeight : ℕ := 20

/-- The sum of the two weights, the paper's `A`. -/
def totalWeight : ℕ := outwardWeight + inwardWeight

/-- The weighted energy that a pair with loads up to `y` may gain by rounding. It is of lower order than `y²`. -/
def roundingEnergy (y : ℕ) : ℕ := 10 ^ 13 * (y + 1)

/-- The height of the gadgets for a pair with loads up to `y`. -/
def gadgetHeight (y : ℕ) : ℕ := 2000 * (y + 1) ^ 2

/-- A function of the four ends of a pair with the loads `p`, both at most `y`, that has a gadget for either merge. On
average over the merges, these gadgets save one part in `totalWeight` of the energy of the pair, apart from rounding. -/
structure SavingTerm (y : ℕ) (p : Bool → ℕ) where
  value : (Terminal → ℕ) → ℝ
  gadget : ∀ o, Gadget o
  computes : ∀ o, (gadget o).Computes p (gadgetHeight y) value
  load_le : ∀ o k, (gadget o).load k ≤ 2 * y + 512
  /-- Inequality (11.3). -/
  saves : outwardWeight * (gadget .outward).energy + inwardWeight * (gadget .inward).energy ≤
    (totalWeight - 1) * ∑ k, p k ^ 2 + roundingEnergy y

namespace SavingTerm
variable {y s t m d r : ℕ} {p : Bool → ℕ}

/-! ## The energy of the gadgets -/

/-- Inequality (11.4), with `s` itself for the paper's `s₀`. Under this condition, a term that sends `s` bits from left
to right and `t` bits from top to bottom saves enough. -/
def Enough (y : ℕ) (p : Bool → ℕ) (s t : ℕ) : Prop :=
  102 * 10240 ^ 2 * s ^ 2 + 20 * (t ^ 2 + p true ^ 2) ≤
    (204 * 10240 ^ 2 + 19) * (p false ^ 2 + p true ^ 2) + 10 ^ 12 * (y + 1)

theorem of_gadgets {Ψ : (Terminal → ℕ) → ℝ} (loads : ∀ k, p k ≤ y) (enough : Enough y p s t)
    (outward : ∃ g : Gadget .outward, g.Computes p (gadgetHeight y) Ψ ∧ g.load = fun _ => (s + 1) / 2)
    (inward : ∃ g : Gadget .inward, g.Computes p (gadgetHeight y) Ψ ∧ g.load = fun k => if k then p true else t)
    (few : s ≤ 2 * y + 2 ∧ t ≤ 2 * y + 512) : ∃ term : SavingTerm y p, term.value = Ψ := by
  obtain ⟨out, out_computes, out_load⟩ := outward
  obtain ⟨inn, inn_computes, inn_load⟩ := inward
  refine ⟨⟨Ψ, fun | .inward => inn | .outward => out, fun | .inward => inn_computes | .outward => out_computes,
    ?loads, ?saves⟩, rfl⟩
  case loads =>
    have := loads true
    rintro (_ | _) k <;> simp only [inn_load, out_load]
    · split_ifs <;> omega
    · omega
  case saves =>
    rw [show totalWeight - 1 = 204 * 10240 ^ 2 + 19 by decide]
    simp only [Gadget.energy, out_load, inn_load, Fintype.sum_bool, outwardWeight, inwardWeight, roundingEnergy,
      ite_true, Bool.false_eq_true, ite_false]
    have halves := Nat.pow_le_pow_left (Nat.mul_div_le (s + 1) 2) 2
    generalize (s + 1) / 2 = half at halves ⊢
    unfold Enough at enough
    linarith [Nat.zero_le y, few.1]

/-- The two loads are `m` and `m + d`, in either order. -/
def HasLoads (p : Bool → ℕ) (m d : ℕ) : Prop := p false = m ∧ p true = m + d ∨ p false = m + d ∧ p true = m

theorem exists_hasLoads (p : Bool → ℕ) : ∃ m d, HasLoads p m d :=
  ⟨min (p false) (p true), max (p false) (p true) - min (p false) (p true), by unfold HasLoads; omega⟩

/-- For unequal loads it is enough to send all the bits both ways. -/
theorem HasLoads.enough_of_unequal (loads : HasLoads p m d) (unequal : m + d ≤ 10240 * d) :
    Enough y p (p false + p true) (p false + p true) := by
  rcases loads with ⟨first, second⟩ | ⟨first, second⟩ <;> rw [Enough, first, second] <;>
    linarith [Nat.pow_le_pow_left unequal 2, (m * d).zero_le, (m ^ 2).zero_le, (d ^ 2).zero_le, y.zero_le]

/-- For nearly equal loads it is enough to send as few bits from top to bottom as the first term does. -/
theorem HasLoads.enough_of_first (loads : HasLoads p m d) (close : 10240 * d ≤ m + d)
    (few : 10 * r ≤ 9 * (m + d) + 512) (small : m + d ≤ y) : Enough y p (p false + p true) r := by
  rcases loads with ⟨first, second⟩ | ⟨first, second⟩ <;> rw [Enough, first, second] <;>
    linarith [Nat.pow_le_pow_left few 2, Nat.mul_le_mul_left m close, Nat.mul_le_mul_left d close, (m * d).zero_le,
      (m ^ 2).zero_le, (d ^ 2).zero_le, y.zero_le]

/-- It is also enough to send as few bits from left to right as the second term does. -/
theorem HasLoads.enough_of_second (loads : HasLoads p m d) (close : 10240 * d ≤ m + d)
    (few : 256 * r ≤ 511 * (m + d) + 512) (small : m + d ≤ y) : Enough y p r (p false + p true) := by
  rcases loads with ⟨first, second⟩ | ⟨first, second⟩ <;> rw [Enough, first, second] <;>
    linarith [Nat.pow_le_pow_left few 2, Nat.mul_le_mul_left m close, Nat.mul_le_mul_left d close, (m * d).zero_le,
      (m ^ 2).zero_le, (d ^ 2).zero_le, y.zero_le]

/-! ## The two cases -/

/-- Up to the factor `2 ^ y`, the two terms add up to the old pair of wires. -/
def AddUpToPair (first second : SavingTerm y p) : Prop :=
  ∀ x, FitsPair p x → first.value x + second.value x = 2 ^ y * 𝟙[∀ k, x (nearEnd k) = x (farEnd k)]

/-- **Unequal loads.** One term is the pair itself, and the other is zero. -/
theorem of_unequal (small : ∀ k, p k ≤ y) (loads : HasLoads p m d) (unequal : m + d ≤ 10240 * d) :
    ∃ first second : SavingTerm y p, AddUpToPair first second := by
  have height (on : Prop) (a a' b b' : ℕ) : HasHeight (gadgetHeight y) (2 ^ y * 𝟙[on ∧ a = b ∧ a' = b']) := by
    have := Nat.le_self_pow two_ne_zero (y + 1)
    exact ((HasHeight.two_pow y).mul (.ind (h := 0) _)).mono (by unfold gadgetHeight; omega)
  have term (on : Prop) := of_gadgets small (loads.enough_of_unequal unequal) (plain_outward_gadget p (height on))
    (plain_inward_gadget p (height on)) (by have := And.intro (small false) (small true); omega)
  obtain ⟨⟨first, first_value⟩, second, second_value⟩ := And.intro (term True) (term False)
  exact ⟨first, second, fun x _ => by simp [first_value, second_value]⟩

/-- **Nearly equal loads.** The terms are those of the crossing identity, for the larger of the two loads. -/
theorem of_nearly_equal (small : ∀ k, p k ≤ y) (loads : HasLoads p m d) (close : 10240 * d ≤ m + d) :
    ∃ first second : SavingTerm y p, AddUpToPair first second := by
  obtain ⟨r, r', vertical, horizontal, few, few', sendsDown, sendsAcross, identity⟩ := crossing_wires (m + d)
  obtain ⟨larger, first_le, second_le⟩ : m + d ≤ y ∧ p false ≤ m + d ∧ p true ≤ m + d := by
    have := And.intro (small false) (small true)
    unfold HasLoads at loads
    omega
  -- Both terms are scaled by `2 ^ (y - (m + d))`, so that all pairs have the same factor. The heights allow this.
  have square := Nat.le_self_pow two_ne_zero (y + 1)
  have scaled : y - (m + d) + 512 * (m + d + 1) ^ 2 ≤ 513 * (y + 1) ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.add_le_add_right larger 1) 2
    omega
  have height : gadgetHeight y = 2000 * (y + 1) ^ 2 := rfl
  -- The first term has a thin inward gadget.
  obtain ⟨first, first_value⟩ := of_gadgets small (loads.enough_of_first close few larger)
    (plain_outward_gadget p fun a a' b b' => ((sendsDown.scale _ scaled).height (a, a') (b, b')).mono (by omega))
    ((sendsDown.scale (y - (m + d)) (by omega)).inward_gadget fun _ _ => rfl) (by omega)
  -- The second term has a thin outward gadget.
  obtain ⟨second, second_value⟩ := of_gadgets small (loads.enough_of_second close few' larger)
    ((sendsAcross.scale (y - (m + d)) (by omega)).outward_gadget fun _ _ => rfl)
    (plain_inward_gadget p fun a a' b b' => ((sendsAcross.scale _ scaled).height (a, b') (a', b)).mono (by omega))
    (by omega)
  refine ⟨first, second, fun x fits => ?_⟩
  have fits (i : Terminal) : x i < 2 ^ (m + d) :=
    (fits i).trans_le (Nat.pow_le_pow_right two_pos (by cases i.1 <;> assumption))
  simp only [first_value, second_value, Bool.forall_bool, ofLeftAndRight]
  rw [← mul_add, identity _ (fits _) _ (fits _) _ (fits _) _ (fits _), ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel larger]

end SavingTerm

open SavingTerm in
/-- **Lemma 11.3.** Up to the factor `2 ^ y`, a pair of wires with the loads `p` is the sum of two terms that both save
energy. -/
theorem rewrite_pair {y : ℕ} {p : Bool → ℕ} (small : ∀ k, p k ≤ y) : ∃ term : Bool → SavingTerm y p,
    ∀ x, FitsPair p x → ∑ ξ, (term ξ).value x = 2 ^ y * 𝟙[∀ k, x (nearEnd k) = x (farEnd k)] := by
  obtain ⟨m, d, loads⟩ := exists_hasLoads p
  obtain ⟨first, second, total⟩ :=
    (Nat.le_total (m + d) (10240 * d)).elim (of_unequal small loads) (of_nearly_equal small loads)
  exact ⟨fun ξ => cond ξ first second, fun x fits => (Fintype.sum_bool _).trans (total x fits)⟩

end Superlinear
