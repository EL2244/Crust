import ShiftConjugacy.NamedClass
import ShiftConjugacy.Corollaries
import ShiftConjugacy.Obstruction.KimRoush
/-!
# Examples

The two examples of Section 3.1 both miss the period 2. In one an exchange of fixed points clears its residue, and in
that of Kim and Roush the residue is stuck. The kernel does the finite checks. At the end are tests of the
definitions.
-/
namespace ShiftConjugacy
open Matrix Finset

namespace Examples

/-! ## Finite checks -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℕ} {o : ℕ → ℕ}

/-- Some path of `k` edges leads from `i` to `j`. -/
def joined (A : Matrix ι ι ℕ) (j : ι) : ℕ → ι → Bool
  | 0, i => i = j
  | k + 1, i => ∃ w, 0 < A i w ∧ joined A j k w

theorem primitive_of_joined (k : ℕ) (h : ∀ i j, joined A j (k + 1) i) : Primitive A := by
  suffices ∀ k i j, joined A j k i → 0 < (A ^ k) i j from
    primitive_iff.2 ⟨k + 1, by omega, fun i j => this _ i j (h i j)⟩
  intro k i j h
  induction k generalizing i with
  | zero => rw [of_decide_eq_true h, pow_zero, one_apply_eq]; exact one_pos
  | succ k ih =>
    obtain ⟨w, edge, h⟩ := of_decide_eq_true h
    rw [pow_succ', Matrix.mul_apply]
    exact (Nat.mul_pos edge (ih w h)).trans_le
      (single_le_sum (f := fun w => A i w * (A ^ k) w j) (by simp) (mem_univ w))

/-- The traces of A and A² give the numbers of orbits of lengths 1 and 2. -/
theorem short_orbits_of_traces (a b : ℕ) (h : (toInt A ^ 1).trace = a ∧ (toInt A ^ 2).trace = a + 2 * b) :
    orbitCount A 1 = a ∧ orbitCount A 2 = b := by
  rw [trace_pow (nonneg_toInt A) one_pos, trace_pow (nonneg_toInt A) two_pos] at h
  simp [Nat.prime_two.divisors, orbits] at h
  omega

/-! ## The obstruction group when no period beyond 2 is missing -/

/-- Only an exchange of fixed points changes the residue modulo 2. -/
theorem halfTurns_two (k : ℕ) : halfTurns k 2 = if k = 1 then 1 else 0 := by
  have : (∃ i, 2 = 2 ^ (i + 1) * k) ↔ k = 1 :=
    ⟨fun ⟨i, h⟩ => Nat.eq_one_of_mul_eq_one_left (m := 2 ^ i) (by rw [pow_succ', mul_assoc] at h; omega),
      fun h => ⟨0, by omega⟩⟩
  simp [halfTurns, this]

/-- A class is given by its residue modulo 2. -/
theorem ob_eq_of_two (long : ∀ k, 2 < k → 0 < o k) (c : Ob o) : c = 0 ∨ c = Ob.mk o (halfTurns 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, Ob.mk o r = c := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact ⟨fun m => if h : 0 < m ∧ o m = 0 then r ⟨m, h⟩ else 0,
      congrArg QuotientAddGroup.mk (funext fun m => dite_eq_left m.2)⟩
  have congr {s : ∀ m, ZMod m} (h : r 2 = s 2) : Ob.mk o r = Ob.mk o s := Ob.mk_congr fun m pos missing => by
    obtain rfl | rfl : m = 1 ∨ m = 2 := by have := long m; omega
    exacts [Subsingleton.elim (α := Fin 1) .., h]
  have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact (bit (r 2)).imp (congr (s := 0)) fun h => congr (h.trans (halfTurns_two 1).symm)

/-- With two fixed points to exchange, the group is trivial. -/
theorem card_ob_eq_one (long : ∀ k, 2 < k → 0 < o k) (fixed : 2 ≤ o 1) : Nat.card (Ob o) = 1 :=
  Nat.card_eq_one_iff_exists.2 ⟨0, fun c => (ob_eq_of_two long c).elim id (·.trans (Ob.mk_halfTurns fixed))⟩

/-- With no orbit of length 1 or 2, nothing changes the residue modulo 2. -/
theorem ob_ne_zero (short : o 1 = 0 ∧ o 2 = 0) {r : ∀ m, ZMod m} (odd : r 2 = 1) : Ob.mk o r ≠ 0 := fun zero => by
  obtain ⟨lengths, available, sum⟩ := Ob.mk_eq_zero.1 zero
  have even : r 2 = 0 := (sum 2 two_pos short.2).trans <| List.sum_eq_zero <| List.forall_mem_map.2 fun k hk => by
    rw [halfTurns_two, ite_eq_right (by rintro rfl; have := available 1 hk; omega)]
  exact absurd (odd.symm.trans even) (by decide)

/-- So then the group has two elements. -/
theorem card_ob_eq_two (long : ∀ k, 2 < k → 0 < o k) (short : o 1 = 0 ∧ o 2 = 0) : Nat.card (Ob o) = 2 := by
  have ne : Ob.mk o (halfTurns 1) ≠ 0 := ob_ne_zero short (halfTurns_two 1)
  exact (Nat.card_eq_two_iff' 0).2 ⟨_, ne, fun c => (ob_eq_of_two long c).resolve_left⟩

end

/-! ## A harmless missing period -/

namespace TwoFixedPoints

/-- A triangle with loops at two of its corners. -/
def A : Mat 3 := !![1, 1, 0; 0, 1, 1; 1, 0, 0]

theorem short_orbits : orbitCount A 1 = 2 ∧ orbitCount A 2 = 0 := short_orbits_of_traces 2 0 (by decide +kernel)

theorem long_orbits : ∀ k, 2 < k → 0 < orbitCount A k :=
  orbitCount_pos_of_check 0 2 (by decide +kernel) (by decide +kernel)

theorem mixing : InfiniteMixing A := ⟨primitive_of_joined 2 (by decide +kernel), infinite_of_long_orbits 3 long_orbits⟩

theorem missing_iff (k : ℕ) (pos : 0 < k) : orbitCount A k = 0 ↔ k = 2 := by
  have short := short_orbits
  have long := long_orbits k
  obtain rfl | rfl | large : k = 1 ∨ k = 2 ∨ 2 < k := by omega
  all_goals omega

theorem card_ob : Nat.card (Ob (orbitCount A)) = 1 := card_ob_eq_one long_orbits short_orbits.1.ge

end TwoFixedPoints

/-! ## The example of Kim and Roush -/

namespace KimRoush

def A : Mat 7 :=
  !![0, 0, 1, 1, 3, 0, 0; 1, 0, 0, 0, 3, 0, 0; 0, 1, 0, 0, 3, 0, 0; 0, 0, 1, 0, 3, 0, 0;
     0, 0, 0, 0, 0, 0, 1; 1, 1, 1, 1, 10, 0, 0; 1, 1, 1, 1, 0, 1, 0]

def B : Mat 7 :=
  !![0, 0, 1, 1, 3, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1; 4, 5, 6, 3, 10, 0, 0; 4, 5, 6, 3, 0, 1, 0]

def R : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 2, 2, 1, 3, 0, 0; 1, 2, 2, 1, 3, 0, 0; 1, 1, 2, 1, 3, 0, 0; 1, 1, 1, 1, 3, 0, 0;
     0, 0, 0, 0, 0, 0, 1; 4, 5, 6, 3, 10, 0, 0; 4, 5, 6, 3, 0, 1, 0]

/-- One signed step joins A to B, and its residue modulo 2 is 1. -/
theorem odd_step : IsEquivalence (toInt A) (toInt B) R ∧ residue (toInt A) (toInt B) R 2 = 1 := by
  have RS : kimRoushR * kimRoushS = toInt A := by decide +kernel
  have SR : kimRoushS * kimRoushR = toInt B := by decide +kernel
  have same : kimRoushR = R := by decide +kernel
  rw [← RS, ← SR, ← same]
  exact ⟨⟨_, _, .step kimRoushR kimRoushS⟩, residue_kimRoush⟩

theorem short_orbits : orbitCount A 1 = 0 ∧ orbitCount A 2 = 0 := short_orbits_of_traces 0 0 (by decide +kernel)

theorem first_counts : [1, 2, 3, 4, 5].map (orbitCount A) = [0, 0, 23, 28, 33] := by
  have traces : (toInt A ^ 3).trace = 69 ∧ (toInt A ^ 4).trace = 112 ∧ (toInt A ^ 5).trace = 165 := by decide +kernel
  simp only [trace_pow (nonneg_toInt _), Nat.ofNat_pos, orbits_toInt] at traces
  simp [show Nat.divisors 3 = {1, 3} by decide, show Nat.divisors 4 = {1, 2, 4} by decide,
    show Nat.divisors 5 = {1, 5} by decide, short_orbits] at traces ⊢
  omega

theorem long_orbits : ∀ k, 2 < k → 0 < orbitCount A k :=
  orbitCount_pos_of_check 0 2 (by decide +kernel) (by decide +kernel)

theorem mixing_A : InfiniteMixing A :=
  ⟨primitive_of_joined 4 (by decide +kernel), infinite_of_long_orbits 3 long_orbits⟩

theorem mixing_B : InfiniteMixing B := odd_step.1.infiniteMixing mixing_A (primitive_of_joined 8 (by decide +kernel))

theorem card_ob : Nat.card (Ob (orbitCount A)) = 2 := card_ob_eq_two long_orbits short_orbits

/-- Since R is non-negative, it is part of a shift equivalence in Williams' sense. -/
theorem positive : IsPositiveEquivalence (toInt A) (toInt B) R := by
  refine odd_step.1.positive_of_nonneg ((mixing_toInt A).2 mixing_A) ((mixing_toInt B).2 mixing_B) ?_
  rw [show R = toInt (toNat R) by decide +kernel]
  exact nonneg_toInt _

/-- **No conjugacy induces the order isomorphism v ↦ vR.** -/
theorem not_realizable :
    ∃ φ : ModuleIso A B, Represents [R] φ ∧ IsOrderIso φ ∧ HasInvariant 2 φ 1 ∧ ¬ Realizable φ := by
  obtain ⟨φ, order, matrix⟩ := positive.exists_orderIso 0
  refine ⟨φ, fun i => ?_, order, (hasInvariant_iff two_pos).2 ?_, ?_⟩
  · rw [matrix.generator, atLevel_eq_sum]
    exact (Fin.sum_univ_one fun s : Fin 1 => ∑ j, [R][s] i j • generator B s j).symm
  · rw [matrix.invariants_eq odd_step.1, zero_smul, zero_sub, Pi.neg_apply, odd_step.2]
    rfl
  · rw [realizable_iff_ob_eq_zero mixing_A mixing_B order, matrix.ob_eq mixing_A odd_step.1]
    exact ob_ne_zero short_orbits odd_step.2

end KimRoush
end Examples

/-! ## Tests of the definitions -/

/-- An algorithm is given a matrix as the list of its rows. -/
theorem encode_matrix (n : ℕ) (A : Mat n) : (inferInstance : Primcodable (Σ n, Mat n)).encode ⟨n, A⟩ =
    (inferInstance : Primcodable (List (List ℕ))).encode (List.ofFn fun i => List.ofFn (A i)) := rfl

/-- The shift of the introduction. -/
theorem mem_avoiding_one_one (x : ℤ → Fin 2) : x ∈ avoiding 2 [[1, 1]] ↔ ∀ i, ¬ (x i = 1 ∧ x (i + 1) = 1) := by
  simp only [avoiding, Set.mem_ofPred_eq, List.forall_mem_singleton]
  exact forall_congr' fun i => not_congr (Fin.forall_fin_two.trans (by simp [Fin.ext_iff]))

open FullShifts in
/-- Full shifts on different numbers of symbols are not conjugate. -/
theorem full_shifts_conjugate_iff (a b : ℕ) :
    Conjugate (Set.univ : Set (ℤ → Fin a)) (Set.univ : Set (ℤ → Fin b)) ↔ a = b := by
  refine ⟨fun h => ?_, by rintro rfl; exact .refl _⟩
  obtain ⟨_, steps⟩ := conjugate_iff_steps.1 (((conjugate_rose a).trans h).trans (conjugate_rose b).symm)
  simpa [trace, rose] using steps.isEquivalence.trace_eq one_pos

end ShiftConjugacy
