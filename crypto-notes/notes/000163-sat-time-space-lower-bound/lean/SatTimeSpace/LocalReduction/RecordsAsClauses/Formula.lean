import SatTimeSpace.Background.PolynomialTime.Decoding
import SatTimeSpace.LocalReduction.RecordsAsClauses.Rules
/-!
# The clauses of the units and of the network, in one numbering
-/
namespace SatTimeSpace.Formula

section

/-- A clause of the network, on the variables of the words. -/
def attachClause (W : ℕ) (c : Clause) : Clause :=
  ((c.1.1, attach W c.1.2), (c.2.1.1, attach W c.2.1.2), (c.2.2.1, attach W c.2.2.2))

/-- The unit to which clause `t` belongs. -/
def unit (w t : ℕ) : ℕ := t / 2 / (w + 1) / 4096

/-- Odd numbers are clauses of the network, even numbers clauses of one of M units. -/
def clause (c : Clause) (M w t : ℕ) (R : List (List Equation)) : Clause :=
  if t % 2 = 1 then attachClause (5 * w) c
  else if unit w t < M then
    unitClause w (unit w t) (t / 2 / (w + 1) / 64 % 64) (t / 2 / (w + 1) / 2 % 32)
      (decide (t / 2 / (w + 1) % 2 = 1)) (t / 2 % (w + 1)) R
  else ((true, 0), (false, 0), (true, 0))

variable {m w n l : ℕ} {net : ℕ → Clause} {R : ℕ → List (List Equation)}

theorem mod_le (t w : ℕ) : t % (w + 1) ≤ w := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos w))

/-- The variables are in range. -/
theorem below (hR : ∀ u < 2 ^ m, WellFormed w (R u)) (hB : 2 ^ m * (8192 * (w + 1)) ≤ 2 ^ n)
    (hl : l + 1 ≤ n) (hn : ∀ t, (net t).Below l) (t : ℕ) :
    (clause (net (t / 2)) (2 ^ m) w t (R (unit w t))).Below n := by
  have hp : 2 ^ l * 2 ≤ 2 ^ n := Nat.pow_le_pow_right (n := 2) (by decide) hl
  have hr : ∀ z < 2 ^ l, attach (5 * w) z < 2 ^ n := fun z hz => by
    have := attach_le (5 * w) z
    omega
  unfold clause
  split
  · exact ⟨hr _ (hn _).1, hr _ (hn _).2.1, hr _ (hn _).2.2⟩
  · split
    next hu => exact unitClause_below (hR _ hu) hB hu _ _ (Nat.mod_lt _ (by decide)) (mod_le _ w)
    next => exact ⟨Nat.two_pow_pos n, Nat.two_pow_pos n, Nat.two_pow_pos n⟩

/-- **A satisfying assignment holds a solution.** -/
theorem sound (hR : ∀ u < 2 ^ m, WellFormed w (R u)) (hB : 2 ^ m * (8192 * (w + 1)) ≤ 2 ^ n)
    (hl : l + 1 ≤ n) (network : ∀ v, (∀ t < 2 ^ l, (net t).Holds v) → Lookup (m + 2) (5 * w) v)
    (satisfiable : Satisfiable (fun t => clause (net (t / 2)) (2 ^ m) w t (R (unit w t))) n) :
    HasSolution m w R := by
  obtain ⟨v, holds⟩ := satisfiable
  dsimp only at holds
  obtain ⟨val, words⟩ : ∃ val, HoldsWords w val v :=
    ⟨fun u j => Nat.ofBits fun k : Fin w => v (bitVar w u j k), fun _ _ => Nat.ofBits_lt_two_pow _,
      fun u j k _ hk => by rw [Nat.testBit_ofBits_lt _ _ hk]⟩
  have lookup : Lookup (m + 2) (5 * w) fun z => v (attach (5 * w) z) := network _ fun t ht => by
    have : 2 ^ l * 2 ≤ 2 ^ n := Nat.pow_le_pow_right (n := 2) (by decide) hl
    have odd := holds (2 * t + 1) (by omega)
    rwa [clause, ite_eq_left (by omega), show (2 * t + 1) / 2 = t by omega] at odd
  refine ⟨val, words.1, fun u hu => ⟨unitClause_sound words (hR u hu) u fun r e b k hr he hk => ?_,
    (lookup_iff words m).1 lookup u hu⟩⟩
  -- Every clause of every unit has an even number below 2^n.
  obtain ⟨i, rfl, rfl, rfl, rfl⟩ :
      ∃ i, i / 4096 = u ∧ i / 64 % 64 = r ∧ i / 2 % 32 = e ∧ decide (i % 2 = 1) = b :=
    ⟨u * 4096 + r * 64 + e * 2 + b.toNat, by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> omega⟩
  have even := holds (2 * (i * (w + 1) + k)) <| by
    have all : (i + 1) * (w + 1) ≤ 4096 * 2 ^ m * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul _ 1, Nat.mul_assoc 4096] at all
    rw [Nat.mul_left_comm] at hB
    omega
  rwa [clause, unit, ite_eq_right (by omega), Nat.mul_div_cancel_left _ two_pos,
    mul_add_div_of_lt (by omega), Nat.mul_add_mod_of_lt (by omega), ite_eq_left hu] at even

open Classical in
/-- The assignment that belongs to a solution. -/
noncomputable def assignment (w : ℕ) (val : ℕ → ℕ → ℕ) (R : ℕ → List (List Equation))
    (v : ℕ → Bool) (z : ℕ) : Bool :=
  if z % 4 = 2 then v z
  else if z % 4 = 1 then (val (z / 4 / w / 40) (z / 4 / w % 40)).testBit (z / 4 % w)
  else if z % 4 = 0 then decide (RuleHolds val (z / 4 / 64) (R (z / 4 / 64)) (z / 4 % 64))
  else decide (LaterHolds val (z / 4 / 64) (R (z / 4 / 64)) (z / 4 % 64))

theorem assignment_holdsWords {val : ℕ → ℕ → ℕ} (h : ∀ u j, val u j < 2 ^ w) (v : ℕ → Bool) :
    HoldsWords w val (assignment w val R v) := by
  refine ⟨h, fun u j k hj hk => ?_⟩
  simp [assignment, bitVar, Nat.mul_add_div, mul_add_div_of_lt, Nat.mod_eq_of_lt, hj, hk]

theorem assignment_rules {val : ℕ → ℕ → ℕ} (v : ℕ → Bool) (u r : ℕ) (hr : r < 64) :
    (assignment w val R v (ruleVar u r) = true ↔ RuleHolds val u (R u) r) ∧
      (assignment w val R v (laterVar u r) = true ↔ LaterHolds val u (R u) r) := by
  have rule : ruleVar u r % 4 = 0 ∧ ruleVar u r / 4 / 64 = u ∧ ruleVar u r / 4 % 64 = r := by
    unfold ruleVar; omega
  have later : laterVar u r % 4 = 3 ∧ laterVar u r / 4 / 64 = u ∧ laterVar u r / 4 % 64 = r := by
    unfold laterVar; omega
  simp [assignment, rule, later]

/-- **A solution gives a satisfying assignment.** -/
theorem complete (hR : ∀ u < 2 ^ m, WellFormed w (R u))
    (network : ∀ v, Lookup (m + 2) (5 * w) v →
      ∃ v' : ℕ → Bool, (∀ i, i % 4 ≠ 2 → v' i = v i) ∧ ∀ t, (net t).Holds v')
    (solvable : HasSolution m w R) :
    ∃ v, ∀ t, (clause (net (t / 2)) (2 ^ m) w t (R (unit w t))).Holds v := by
  obtain ⟨val, short, solves⟩ := solvable
  obtain ⟨v, outer, routed⟩ := network _ <|
    (lookup_iff (assignment_holdsWords (R := R) short fun _ => false) m).2 fun u hu => (solves u hu).2
  have attached (z) : assignment w val R v (attach (5 * w) z) = v z := by
    by_cases inner : z % 4 = 2
    · rw [attach_inner inner, assignment, ite_eq_left inner]
    · simp only [outer z inner, assignment, ite_eq_right (attach_outer inner)]
  refine ⟨assignment w val R v, fun t => ?_⟩
  unfold clause
  split
  · simpa only [Clause.Holds, attachClause, attached] using routed (t / 2)
  split
  next hu =>
    exact unitClause_complete (assignment_holdsWords short v) (hR _ hu) _
      (fun r hr => (assignment_rules v _ r hr).1) (fun r hr => (assignment_rules v _ r hr).2)
      (solves _ hu).1 _ _ (Nat.mod_lt _ (by decide)) (mod_le _ w)
  next =>
    dsimp only [Clause.Holds]
    cases assignment w val R v 0 <;> simp

end

/-! ## A clause is computed from its number -/

variable {α : Type} [Enc α] {M w u j k r e t : α → ℕ} {b : α → Bool} {R : α → List (List Equation)}

@[pt] theorem bitVar_pt (hw : PolyTime w) (hu : PolyTime u) (hj : PolyTime j) (hk : PolyTime k) :
    PolyTime fun x => bitVar (w x) (u x) (j x) (k x) := by
  unfold bitVar; pt

@[pt] theorem attach_pt (hw : PolyTime w) (hj : PolyTime j) :
    PolyTime fun x => attach (w x) (j x) := by
  unfold attach; pt

@[pt] theorem literals_pt {q : α → Equation} (hw : PolyTime w) (hu : PolyTime u) (hq : PolyTime q)
    (hb : PolyTime b) (hk : PolyTime k) :
    PolyTime fun x => literals (w x) (u x) (q x) (b x) (k x) := by
  unfold literals; pt

@[pt] theorem unitClause_pt (hw : PolyTime w) (hu : PolyTime u) (hr : PolyTime r) (he : PolyTime e)
    (hb : PolyTime b) (hk : PolyTime k) (hR : PolyTime R) :
    PolyTime fun x => unitClause (w x) (u x) (r x) (e x) (b x) (k x) (R x) := by
  unfold unitClause equationAt ruleVar laterVar; pt

@[pt] theorem unit_pt (hw : PolyTime w) (ht : PolyTime t) : PolyTime fun x => unit (w x) (t x) := by
  unfold unit; pt

@[pt] theorem clause_pt {c : α → Clause} (hc : PolyTime c) (hM : PolyTime M) (hw : PolyTime w)
    (ht : PolyTime t) (hR : PolyTime R) :
    PolyTime fun x => clause (c x) (M x) (w x) (t x) (R x) := by
  unfold clause attachClause; pt

end SatTimeSpace.Formula
