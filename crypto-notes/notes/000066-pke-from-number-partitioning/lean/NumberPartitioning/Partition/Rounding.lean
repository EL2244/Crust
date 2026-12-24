import NumberPartitioning.Partition.SignedSums
import NumberPartitioning.Solver.Basic

/-!
# Giving real numbers to the solver

The numbers are scaled by `q` and rounded down. The residues are then nearly uniform, and a relation among them is a signed
sum of the numbers that is very close to an integer. On the grid, an integer is a multiple of `G`.
-/

noncomputable section
namespace NumberPartitioning
open Finset
variable {ι : Type} [Fintype ι] {G q η : ℕ} [NeZero G] [NeZero q]

/-- The residues `⌊q a⌋` of the numbers `a = A / G`. -/
def rounded (q : ℕ) (A : ι → ZMod G) (i : ι) : ZMod q := ((A i).val * q / G : ℕ)

/-- The integer to which the signed sum for a relation is close. -/
def nearestInteger (q : ℕ) (x : ι → Coeff 1) (A : ι → ZMod G) : ℤ := (∑ i, (x i).val * ((A i).val * q / G : ℕ)) / q

section
variable {A : ι → ZMod G} {x : ι → Coeff 1} (relation : IsRelation (rounded q A) x)
include relation

omit [NeZero G] [NeZero q] in
theorem nearestInteger_mul : nearestInteger q x A * q = ∑ i, (x i).val * ((A i).val * q / G : ℕ) :=
  Int.ediv_mul_cancel <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 <| by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact relation.2

theorem nearestInteger_mem : nearestInteger q x A ∈ Icc (-Fintype.card ι : ℤ) (Fintype.card ι) := by
  have bound := natAbs_sum_signs_le x (y := fun i => ((A i).val * q / G : ℕ)) (b := q)
    fun i => Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (A i).val_lt.le)
  rw [← nearestInteger_mul relation, Int.natAbs_mul, Int.natAbs_natCast] at bound
  have := Nat.le_of_mul_le_mul_right bound (NeZero.pos q)
  rw [mem_Icc]
  omega

/-- The signed sum of `M` numbers is within `M / q` of that integer. -/
theorem near_nearestInteger (tolerance : Fintype.card ι * G ≤ η * q) :
    (signedSum x A - nearestInteger q x A * G).natAbs ≤ η := by
  have bound := natAbs_sum_signs_le x (y := fun i => ((A i).val * q % G : ℕ)) (b := G) fun i =>
    (Nat.mod_lt _ (NeZero.pos G)).le
  have remainders : ∑ i, (x i).val * ((A i).val * q % G : ℕ) = (signedSum x A - nearestInteger q x A * G) * q := by
    rw [sub_mul, mul_right_comm, nearestInteger_mul relation, signedSum, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have division := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod ((A i).val * q) G)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at division
    linear_combination (x i).val * division
  rw [remainders, Int.natAbs_mul, Int.natAbs_natCast] at bound
  exact Nat.le_of_mul_le_mul_right (bound.trans tolerance) (NeZero.pos q)

end

/-! ## The residues are nearly uniform -/

/-- Every residue comes from at least `⌊G / q⌋` points of the grid. -/
theorem le_card_rounded_eq (r : ZMod q) : G / q ≤ #{A : ZMod G | ((A.val * q / G : ℕ) : ZMod q) = r} := by
  obtain ⟨first, lower, upper⟩ : ∃ first, r.val * G ≤ first * q ∧ first * q < r.val * G + q := by
    have := Nat.div_add_mod' (r.val * G + q - 1) q
    have := Nat.mod_lt (r.val * G + q - 1) (NeZero.pos q)
    exact ⟨(r.val * G + q - 1) / q, by omega, by omega⟩
  have between (k : ℕ) (hk : k ∈ range (G / q)) : r.val * G ≤ (first + k) * q ∧ (first + k) * q < (r.val + 1) * G := by
    have := (Nat.le_div_iff_mul_le (NeZero.pos q)).1 (mem_range.1 hk)
    simp only [Nat.succ_mul, add_mul] at this ⊢
    omega
  have value (k : ℕ) (hk : k ∈ range (G / q)) : ((first + k : ℕ) : ZMod G).val = first + k := by
    have := (between k hk).2.trans_le ((Nat.mul_le_mul_right G r.val_lt).trans (mul_comm q G).le)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_mul_lt_mul_right this)]
  refine (card_range _).ge.trans
    (card_le_card_of_injOn (fun k => ((first + k : ℕ) : ZMod G)) (fun k hk => ?_) fun k hk l hl same => ?_)
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [value k hk, Nat.div_eq_of_lt_le (between k hk).1 (between k hk).2, ZMod.natCast_zmod_val]
  · exact Nat.add_left_cancel ((value k hk).symm.trans ((congrArg ZMod.val same).trans (value l hl)))

theorem close_rounded : Close (Fintype.card ι * (q / G)) (unif (ι → ZMod q)) (law (rounded (G := G) q)) := by
  classical
  have q_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have G_pos : (0 : ℝ) < G := Nat.cast_pos.2 (NeZero.pos G)
  let one : Law (ZMod q) := law fun A : ZMod G => ((A.val * q / G : ℕ) : ZMod q)
  have mass (r : ZMod q) : (unif (ZMod q)).mass r ≤ one.mass r + 1 / G := by
    rw [mass_unif, Law.mass_def, pr_law, pr_unif, ZMod.card, ZMod.card, ← add_div, div_le_div_iff₀ q_pos G_pos, one_mul]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).1 (Nat.lt_succ_of_le (le_card_rounded_eq (G := G) r))).le
  have close : Close (q / G) (unif (ZMod q)) one := close_of_pr_le fun E => by
    rw [Law.pr_eq_sum, Law.pr_eq_sum]
    refine (sum_le_sum fun r _ => mass r).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_univ _).trans (ZMod.card q).le)) G_pos.le)
  have all := close.iid ι
  rwa [← unif_fun, Law.iid, ← law_pi_eq_pi] at all

/-- So the solver does almost as well on them as on uniform residues. -/
theorem successRate_le_rounded (S : Solver q ι 1) : successRate S ≤
    ((experiment fun A : ι → ZMod G => S (rounded q A)).pr fun v => IsRelation (rounded q v.1) v.2) +
      Fintype.card ι * (q / G) :=
  ((close_rounded (G := G)).bind_left fun a => (S a).map (Prod.mk a)).pr_le fun v => IsRelation v.1 v.2

end NumberPartitioning
