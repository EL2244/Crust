import Shared.Complexity.Math.F2

/-!
# A few parities detect a few errors (Step 2)

Among `2 ^ T` positions there are `poly(T)` sets such that each of any `T` positions is alone in one of the sets. We use the
residue classes to small moduli, where the paper uses polynomials. The parities of the errors over these sets are all zero
only if there is no error.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Finset

variable {Z Z' : Type} {T : ℕ}

/-- A number of `n` bits is not divisible by everything up to `2 n + 2`. This is Chebyshev's bound on their least
common multiple. -/
theorem exists_small_nondivisor {D n : ℕ} (pos : D ≠ 0) (le : D ≤ 2 ^ n) : ∃ p, 0 < p ∧ p ≤ 2 * n + 2 ∧ ¬p ∣ D := by
  by_contra! divides
  have small : Nat.lcmUpto (2 * n + 2) ≤ 2 ^ n :=
    (Nat.le_of_dvd (by omega) (Finset.lcm_dvd fun p hp => (mem_Icc.1 hp).elim (divides p))).trans le
  have large := (Chebyshev.two_pow_le_mul_lcmUpto (2 * n + 2)).trans (Nat.mul_le_mul_left _ small)
  rw [pow_add, pow_mul'] at large
  nlinarith [n.lt_two_pow_self]

/-- A test is a modulus and a residue. -/
abbrev Test (T : ℕ) : Type := Fin (2 * (T * T) + 3) × Fin (2 * (T * T) + 3)

section
variable [Finite Z]

/-- Some numbering of a finite type. -/
def number (z : Z) : ℕ := (Finite.equivFin Z z).val

theorem number_injective : Function.Injective (number (Z := Z)) := Fin.val_injective.comp (Finite.equivFin Z).injective

theorem number_lt (z : Z) : number z < Nat.card Z := Fin.isLt _

/-- The number of `z` lies in the residue class. -/
def Passes (y : Test T) (z : Z) : Prop := number z % y.1.val = y.2.val

/-- `z` is the one member of `s` that passes the test. -/
def Isolates (y : Test T) (s : Finset Z) (z : Z) : Prop := z ∈ s ∧ ∀ z' ∈ s, Passes y z' ↔ z' = z

theorem Isolates.unique {y : Test T} {s : Finset Z} {z z' : Z} (h : Isolates y s z) (h' : Isolates y s z') : z = z' :=
  (h'.2 z h.1).1 ((h.2 z h.1).2 rfl)

/-- Each of any `T` things is isolated by some test. -/
theorem exists_isolates {s : Finset Z} {z : Z} (small : Nat.card Z ≤ 2 ^ T) (few : #s ≤ T) (hz : z ∈ s) :
    ∃ y : Test T, Isolates y s z := by
  classical
  obtain ⟨p, pos, le, misses⟩ := exists_small_nondivisor (n := T * T)
    (D := ∏ z' ∈ s.erase z, (number z - number z' : ℤ).natAbs)
    (prod_ne_zero_iff.2 fun z' h => by have := number_injective.ne (ne_of_mem_erase h); omega)
    ((prod_le_pow_card _ _ (2 ^ T) fun z' _ => by have := number_lt z; have := number_lt z'; omega).trans <| by
      rw [pow_mul]
      exact Nat.pow_le_pow_right (Nat.two_pow_pos T) (card_erase_le.trans few))
  have residue := Nat.mod_lt (number z) pos
  refine ⟨(⟨p, by omega⟩, ⟨number z % p, by omega⟩), hz, fun z' hz' => ⟨fun (h : number z' % p = number z % p) => ?_, ?_⟩⟩
  · by_contra ne
    exact misses <| (Int.natCast_dvd.1 (Nat.ModEq.dvd h)).trans
      (dvd_prod_of_mem (fun z' => (number z - number z' : ℤ).natAbs) (mem_erase.2 ⟨ne, hz'⟩))
  · rintro rfl
    exact rfl

end

variable [Fintype Z] [Fintype Z'] {e : Z → F2} {P P' : Z → Prop}

open Classical in
/-- The parity of the errors that have the property `P` and pass the test `y`. -/
def parity (P : Z → Prop) (e : Z → F2) (y : Test T) : F2 := ∑ z, e z * if P z ∧ Passes y z then 1 else 0

/-- The parities tell whether some error has the property `P`. -/
theorem exists_parity_iff (small : Nat.card Z ≤ 2 ^ T) (few : hammingNorm e ≤ T) :
    (∃ y : Test T, parity P e y = 1) ↔ ∃ z, e z ≠ 0 ∧ P z := by
  constructor
  · rintro ⟨y, h⟩
    by_contra! absent
    refine one_ne_zero (h.symm.trans (sum_eq_zero fun z _ => ?_))
    by_cases hz : e z = 0
    · rw [hz, zero_mul]
    · rw [ite_eq_right fun h => absent z hz h.1, mul_zero]
  · rintro ⟨z, hz, hP⟩
    obtain ⟨y, mem, alone⟩ := exists_isolates (s := {z | e z ≠ 0}) (z := z) small few (by simpa using hz)
    refine ⟨y, (sum_eq_single z (fun z' _ ne => ?_) (by simp)).trans ?_⟩
    · by_cases hz' : e z' = 0
      · rw [hz', zero_mul]
      · rw [ite_eq_right fun h => ne ((alone z' (by simpa using hz')).1 h.2), mul_zero]
    · rw [ite_eq_left ⟨hP, (alone z mem).2 rfl⟩, mul_one, F2.eq_one_of_ne_zero hz]

theorem parity_congr (h : ∀ z, e z ≠ 0 → (P z ↔ P' z)) (y : Test T) : parity P e y = parity P' e y := by
  classical
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : e z = 0
  · rw [hz, zero_mul, zero_mul]
  · exact congrArg _ (if_congr (and_congr_left' (h z hz)) rfl rfl)

theorem hammingNorm_part_le (e : Z → F2) {f : Z' → Z} (hf : Function.Injective f) :
    hammingNorm (fun z => e (f z)) ≤ hammingNorm e :=
  card_le_card_of_injOn f (fun _ h => by simpa using h) hf.injOn

end SpnFromLpn.Decoder
