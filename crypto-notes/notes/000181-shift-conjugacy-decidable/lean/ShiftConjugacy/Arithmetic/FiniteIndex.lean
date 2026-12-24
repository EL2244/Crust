import Mathlib
/-!
# Unipotent elements in a subgroup of finite index

Let Λ be a ring with a central element a, and consider the units of Λ[1/a] that commute with e. The ring Λ[1/a] is not
constructed: a unit is a pair x, y whose product is a power of a.

A subgroup of finite index contains 1 + m² z for every nilpotent z, where m is the factorial of the index. This does the
work of Step 3 of Lemma 14.2. The subgroup contains all m-th powers, and (1 - mz)^m cancels 1 + m² z to first order, so
z can be replaced by a multiple of z², and so on until it is 0.
-/
namespace ShiftConjugacy.Arithmetic
open Finset
open scoped Nat
variable {Λ : Type} [Ring Λ] {a e e' e'' x y x' y' z : Λ} {l l' n : ℕ} {H : Submonoid Λ}

/-- `x` and `y` are inverse up to a^l, and conjugate `e` to `e'`. -/
structure IsPair (a e e' x y : Λ) (l : ℕ) : Prop where
  forth : e * x = x * e'
  back : e' * y = y * e
  mul : x * y = a ^ l
  mul' : y * x = a ^ l

theorem intertwine_mul (h : e * x = x * e') (h' : e' * x' = x' * e'') : e * (x * x') = x * x' * e'' := by
  rw [← mul_assoc, h, mul_assoc, h', mul_assoc]

theorem IsPair.symm (h : IsPair a e e' x y l) : IsPair a e' e y x l := ⟨h.back, h.forth, h.mul', h.mul⟩

section
variable (central : ∀ x, Commute a x)
include central

theorem IsPair.trans (h : IsPair a e e' x y l) (h' : IsPair a e' e'' x' y' l') :
    IsPair a e e'' (x * x') (y' * y) (l + l') where
  forth := intertwine_mul h.forth h'.forth
  back := intertwine_mul h'.back h.back
  mul := by rw [mul_assoc, ← mul_assoc x', h'.mul, (central y).pow_left, ← mul_assoc, h.mul, pow_add]
  mul' := by rw [mul_assoc, ← mul_assoc y, h.mul', (central x').pow_left, ← mul_assoc, h'.mul', add_comm, pow_add]

theorem IsPair.powers (e : Λ) (i j : ℕ) : IsPair a e e (a ^ i) (a ^ j) (i + j) :=
  ⟨((central e).pow_left i).symm, ((central e).pow_left j).symm, (pow_add ..).symm, by rw [add_comm, pow_add]⟩

theorem IsPair.pow (h : IsPair a e e x y l) (k : ℕ) : IsPair a e e (x ^ k) (y ^ k) (l * k) := by
  induction k with
  | zero => simpa using IsPair.powers central e 0 0
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.trans central h

/-- A right inverse and a left inverse make a pair. -/
theorem IsPair.of_inverses (forth : e * x = x * e') (right : x * y = a ^ l) (left : y' * x = a ^ l) :
    IsPair a e e' x (a ^ l * y) (l + l) := by
  have slide (z) : a ^ l * z = z * a ^ l := (central z).pow_left l
  have same : a ^ l * y = a ^ l * y' := by rw [slide y']; nth_rw 1 [← left]; rw [mul_assoc, right]
  refine ⟨forth, ?_, by rw [slide, ← mul_assoc, right, pow_add], by rw [same, mul_assoc, left, pow_add]⟩
  calc e' * (a ^ l * y) = y' * (x * e') * y := by rw [← mul_assoc, ← slide, ← mul_assoc, left]
    _ = y' * e * a ^ l := by simp only [← forth, mul_assoc, right]
    _ = _ := by rw [← slide, same, mul_assoc]

/-- The geometric series. -/
theorem exists_inverse_of_nilpotent (nilpotent : z ^ n = 0) (l : ℕ) :
    ∃ y, (a ^ l - z) * y = a ^ (l * n) ∧ y * (a ^ l - z) = a ^ (l * n) :=
  ⟨_, (((central z).pow_left l).mul_geom_sum₂ n).trans (by rw [nilpotent, sub_zero, pow_mul]),
    (((central z).pow_left l).geom_sum₂_mul n).trans (by rw [nilpotent, sub_zero, pow_mul])⟩

/-- To first order in z, the inverse of a + j z is the j-th power of a - z. -/
theorem first_order (z : Λ) (j : ℕ) :
    ∃ q, (∀ x, Commute x z → Commute x q) ∧ (a - z) ^ j * (a + j • z) = a ^ (j + 1) + q * (z * z) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨q, hq, ih⟩ := ih
    have commute (x) (hz : Commute x z) : Commute x (a * q - (j + 1) • (a - z) ^ j) :=
      ((central x).symm.mul_right (hq x hz)).sub_right ((((central x).symm.sub_right hz).pow_right j).smul_right _)
    have step : (a - z) * (a + (j + 1) • z) = a * (a + j • z) - (j + 1) • (z * z) := by
      simp only [sub_mul, mul_add, mul_smul_comm, (central z).eq, add_smul, one_smul, smul_sub]; abel
    refine ⟨_, commute, ?_⟩
    rw [pow_succ, mul_assoc, step, mul_sub, ← (central _).left_comm, ih, pow_succ' a (j + 1)]
    simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, add_sub_assoc]

end

/-- `H` gives a subgroup of index at most `n` among the units of Λ[1/a] that commute with `e`. -/
structure IndexLE (a e : Λ) (H : Submonoid Λ) (n : ℕ) : Prop where
  central : ∀ x, Commute a x
  a_mem : a ∈ H
  cancel : ∀ {x k}, Commute e x → a ^ k * x ∈ H → x ∈ H
  inverse : ∀ x ∈ H, ∃ y ∈ H, ∃ l, IsPair a e e x y l
  pigeonhole : ∀ x y : Fin (n + 1) → Λ, (∀ i, ∃ l, IsPair a e e (x i) (y i) l) → ∃ i j, i ≠ j ∧ x i * y j ∈ H

namespace IndexLE
variable (h : IndexLE a e H n)
include h

theorem mono {n' : ℕ} (le : n ≤ n') : IndexLE a e H n' :=
  { h with
    pigeonhole := fun x y pairs =>
      have le := Nat.succ_le_succ le
      let ⟨_, _, ne, mem⟩ := h.pigeonhole (x ∘ Fin.castLE le) (y ∘ Fin.castLE le) fun _ => pairs _
      ⟨_, _, (Fin.castLE_injective le).ne ne, mem⟩ }

theorem cancel_left (hx : x ∈ H) (commute : Commute e y) (mem : x * y ∈ H) : y ∈ H := by
  obtain ⟨x', hx', l, pair⟩ := h.inverse x hx
  exact h.cancel (k := l) commute (by rw [← pair.mul', mul_assoc]; exact mul_mem hx' mem)

/-- Two of the first n + 1 powers of a unit lie in the same coset, so its n!-th power lies in H. -/
theorem pow_factorial_mem (pair : IsPair a e e x y l) : x ^ n ! ∈ H := by
  obtain ⟨i, j, ne, mem⟩ := h.pigeonhole (x ^ ·.val) (y ^ ·.val) fun i => ⟨_, pair.pow h.central i⟩
  have powers := pair.pow h.central
  obtain ⟨d, pos, le, mem⟩ : ∃ d, 0 < d ∧ d ≤ n ∧ x ^ d ∈ H := by
    rcases le_total i.val j.val with le | le <;> obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le <;>
      refine ⟨d, by omega, by omega, ?_⟩
    · rw [hd, pow_add, ← mul_assoc, (powers i).mul] at mem
      exact h.cancel_left (h.cancel (powers d).back mem) (powers d).forth ((powers d).mul' ▸ pow_mem h.a_mem _)
    · rw [hd, add_comm j.val, pow_add, mul_assoc, (powers j).mul, ← (h.central _).pow_left] at mem
      exact h.cancel (powers d).forth mem
  obtain ⟨k, hk⟩ := Nat.dvd_factorial pos le
  rw [hk, pow_mul]; exact pow_mem mem k

/-- Modulo an m-th power, 1 + m² z is 1 + m² z' for a multiple z' of z². -/
theorem unipotent_mem_of_pow (t : ℕ) (commute : Commute e z) (nilpotent : z ^ 2 ^ t = 0) :
    a ^ l + (n ! * n !) • z ∈ H := by
  induction t generalizing z l with
  | zero => rw [pow_zero, pow_one] at nilpotent; simpa [nilpotent] using pow_mem h.a_mem l
  | succ t ih =>
    have central (x) := (h.central x).pow_left l
    obtain ⟨y, right, left⟩ := exists_inverse_of_nilpotent h.central (z := n ! • z) (n := 2 ^ (t + 1))
      (by rw [smul_pow, nilpotent, smul_zero]) l
    obtain ⟨q, hq, eq⟩ := first_order central (n ! • z) n !
    have hz := (hq z (.smul_right (.refl z) _)).symm
    have unit := IsPair.of_inverses h.central ((central e).symm.sub_right (commute.smul_right _)) right left
    refine h.cancel_left (h.pow_factorial_mem unit) ((central e).symm.add_right (commute.smul_right _)) ?_
    rw [mul_smul, eq, ← pow_mul, smul_mul_smul_comm, mul_smul_comm]
    exact ih ((hq e (commute.smul_right _)).mul_right (commute.mul_right commute))
      (by rw [(hz.mul_right hz).mul_pow, ← sq, ← pow_mul, ← pow_succ', nilpotent, mul_zero])

/-- **Unipotent elements that are congruent to 1 modulo n!² lie in H.** -/
theorem unipotent_mem (commute : Commute e z) (nilpotent : IsNilpotent (a * z)) (l : ℕ) :
    a ^ l + (n ! * n !) • z ∈ H := by
  obtain ⟨t, nilpotent⟩ := nilpotent
  refine h.cancel (k := 1) (((h.central e).pow_left l).symm.add_right (commute.smul_right _)) ?_
  rw [mul_add, ← pow_add, mul_smul_comm, pow_one]
  exact h.unipotent_mem_of_pow t ((h.central e).symm.mul_right commute)
    (pow_eq_zero_of_le t.lt_two_pow_self.le nilpotent)

end IndexLE

/-! ## Making an element respect two idempotents -/

/-- The part of `x` that takes the idempotent `e` to the idempotent `e'`. -/
def project (e e' x : Λ) : Λ := e * x * e' + (1 - e) * x * (1 - e')

theorem project_intertwines (he : IsIdempotentElem e) (he' : IsIdempotentElem e') (x : Λ) :
    e * project e e' x = project e e' x * e' := by
  have twice (z) : e * (e * z) = e * z := by rw [← mul_assoc, he.eq]
  simp [project, mul_add, add_mul, sub_mul, mul_sub, mul_assoc, twice, he'.eq]

theorem project_eq (he' : IsIdempotentElem e') (h : e * x = x * e') : project e e' x = x := by
  simp [project, sub_mul, mul_sub, h, mul_assoc, he'.eq]

theorem map_project {Λ' : Type} [Ring Λ'] (f : Λ →+* Λ') : f (project e e' x) = project (f e) (f e') (f x) := by
  simp [project]

theorem project_add_smul (m : ℕ) : project e e' (x + m • z) = project e e' x + m • project e e' z := by
  simp only [project, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel

theorem project_mul (central : ∀ x, Commute a x) : project e e' (a * x) = a * project e e' x := by
  simp only [project, mul_add, mul_assoc, (central _).left_comm]

end ShiftConjugacy.Arithmetic
