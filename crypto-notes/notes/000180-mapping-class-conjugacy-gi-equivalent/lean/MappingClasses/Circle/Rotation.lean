import MappingClasses.Circle.Order

/-!
# Rotations of a circle

A map of finite order that keeps the cyclic order has no fixed point, unless it is the identity. So all its orbits look
alike, and a single orbit tells whether it is a rotation by one `n`-th of a turn. The orbits of such a rotation are
ordered like the residues modulo `n`. A centre of rotation of a periodic class is not a cusp, and we shall represent it
by the rotation of the circle about it.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {α : Type*} [LinearOrder α] {ψ : Perm α} {n : ℕ} {x y : α}

namespace PreservesOrder

/-- If a map of the circle fixes a point, then every point with a finite orbit is fixed. -/
theorem apply_eq_of_pow_apply_eq (h : PreservesOrder ψ) (fixed : ψ x = x) (pos : 0 < n) (hy : (ψ ^ n) y = y) :
    ψ y = y := by
  have iff (k : ℕ) (a b : α) : Ccw x ((ψ ^ k) a) ((ψ ^ k) b) ↔ Ccw x a b := by
    rw [← (h.pow k).ccw_iff (x := x) (y := a), Perm.pow_apply_eq_self_of_apply_eq_self fixed]
  have drifts (k : ℕ) : (Ccw x y (ψ y) → Ccw x y ((ψ ^ (k + 1)) y)) ∧ (Ccw x (ψ y) y → Ccw x ((ψ ^ (k + 1)) y) y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Perm.mul_apply]
      exact ⟨fun c => (ih.1 c).trans ((iff ..).2 c), fun c => ((iff ..).2 c).trans (ih.2 c)⟩
  have last := drifts (n - 1)
  rw [Nat.sub_add_cancel pos, hy] at last
  by_picture [last, ψ.injective.eq_iff' (a := y) fixed]

/-- A map of finite order that fixes a point is the identity. -/
theorem eq_one_of_apply_eq (h : PreservesOrder ψ) (pos : 0 < n) (pow : ψ ^ n = 1) (fixed : ψ x = x) : ψ = 1 :=
  Equiv.ext fun _ => h.apply_eq_of_pow_apply_eq fixed pos (by rw [pow]; rfl)

/-- Two of its powers that agree at a point are equal. -/
theorem pow_eq_of_apply_eq (h : PreservesOrder ψ) (pos : 0 < n) (pow : ψ ^ n = 1) {i j : ℕ}
    (eq : (ψ ^ i) x = (ψ ^ j) x) : ψ ^ i = ψ ^ j := by
  wlog le : i ≤ j generalizing i j
  · exact (this eq.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add] at eq ⊢
  rw [(h.pow k).eq_one_of_apply_eq pos (by rw [pow_right_comm, pow, one_pow]) ((ψ ^ i).injective eq).symm, mul_one]

/-- The images of the interval from `x` to `ψ x` cover the circle. -/
theorem exists_pow_interval (h : PreservesOrder ψ) (pos : 0 < n) (pow : ψ ^ n = 1) (moved : ψ x ≠ x) (y : α) :
    ∃ (i : ℕ) (z : α), (ψ ^ i) z = y ∧ (z = x ∨ Ccw x z (ψ x)) := by
  by_contra none
  have outside (i : ℕ) : ¬ (y = (ψ ^ i) x ∨ Ccw ((ψ ^ i) x) y ((ψ ^ (i + 1)) x)) := by
    obtain ⟨z, rfl⟩ := (ψ ^ i).surjective y
    rw [pow_succ, Perm.mul_apply, (h.pow i).ccw_iff, (ψ ^ i).injective.eq_iff]
    exact fun k => none ⟨i, z, rfl, k⟩
  have ne : y ≠ x := fun eq => outside 0 (.inl (by simpa using eq))
  have before (i : ℕ) : Ccw x ((ψ ^ (i + 1)) x) y := by
    induction i with
    | zero =>
      have out := outside 0
      simp only [zero_add, pow_zero, pow_one, Perm.one_apply] at out ⊢
      by_picture [out, moved, show y ≠ ψ x from fun eq => outside 1 (.inl (by simpa using eq))]
    | succ i ih => by_picture [ih, outside (i + 1), (not_or.1 (outside (i + 1 + 1))).1]
  simpa [Nat.sub_add_cancel pos, pow] using before (n - 1)

/-- A map of order `n` is a rotation if it takes one point to the next point of its orbit. -/
theorem isRotation (h : PreservesOrder ψ) (two : 2 ≤ n) (order : orderOf ψ = n)
    (next : ∀ k : ℕ, ¬ Ccw x ((ψ ^ k) x) (ψ x)) : IsRotation ψ n := by
  have pos : 0 < n := by omega
  have pow : ψ ^ n = 1 := order ▸ pow_orderOf_eq_one ψ
  have moved : ψ x ≠ x := fun eq => by rw [h.eq_one_of_apply_eq pos pow eq, orderOf_one] at order; omega
  have next' (i j : ℕ) : ¬ Ccw ((ψ ^ i) x) ((ψ ^ j) x) ((ψ ^ i) (ψ x)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' pos
    rw [show ψ ^ j = ψ ^ i * ψ ^ (m * i + j) by
      rw [← pow_add, show i + (m * i + j) = (m + 1) * i + j by ring, pow_add, pow_mul, pow, one_pow, one_mul],
      Perm.mul_apply, (h.pow i).ccw_iff]
    exact next _
  refine ⟨two, order, fun y k => ?_⟩
  obtain ⟨i, z, rfl, hz⟩ := h.exists_pow_interval pos pow moved y
  have inside (i : ℕ) := hz.imp (congrArg (ψ ^ i : Perm α)) (h.pow i ·)
  have comm (j : ℕ) : (ψ ^ j) ((ψ ^ i) z) = (ψ ^ i) ((ψ ^ j) z) := ψ.zpow_apply_comm j i
  rw [comm, show ψ ((ψ ^ i) z) = _ from comm 1, (h.pow i).ccw_iff]
  intro c
  have ne₀ : (ψ ^ k) x ≠ x := fun eq =>
    c.ne₁₂ (by simp [h.pow_eq_of_apply_eq (x := x) (i := k) (j := 0) pos pow (by simpa)])
  have ne₁ : (ψ ^ k) x ≠ (ψ ^ 1) x := fun eq => c.ne₂₃ (by rw [h.pow_eq_of_apply_eq pos pow eq])
  have facts := And.intro (next' 1 k) (And.intro (next' k 0) (inside 1))
  simp only [pow_one, pow_zero, Perm.one_apply] at facts ne₁ c
  by_picture [hz, facts.2.2, next k, facts.1, ne₀, ne₁, c, inside k, facts.2.1]

end PreservesOrder

namespace IsRotation

theorem pow_eq_one (r : IsRotation ψ n) : ψ ^ n = 1 := r.orderOf_eq ▸ pow_orderOf_eq_one ψ
theorem pow_mod (r : IsRotation ψ n) (k : ℕ) : ψ ^ (k % n) = ψ ^ k := r.orderOf_eq ▸ pow_mod_orderOf ψ k

theorem ne_one (r : IsRotation ψ n) : ψ ≠ 1 := by
  rintro rfl
  simpa [← r.orderOf_eq] using r.two_le

theorem pow_apply_eq_iff (r : IsRotation ψ n) (h : PreservesOrder ψ) {k : ℕ} : (ψ ^ k) x = x ↔ n ∣ k := by
  rw [← r.orderOf_eq, orderOf_dvd_iff_pow_eq_one]
  refine ⟨fun eq => ?_, fun eq => by rw [eq]; rfl⟩
  simpa using h.pow_eq_of_apply_eq (x := x) (i := k) (j := 0) (two_pos.trans_le r.two_le) r.pow_eq_one (by simpa)

/-- The orbit of a point lies on the circle as the residues modulo `n` do. -/
theorem ccw_pow_iff (r : IsRotation ψ n) (h : PreservesOrder ψ) (x : α) {i j k : ℕ} :
    Ccw ((ψ ^ i) x) ((ψ ^ j) x) ((ψ ^ k) x) ↔ Ccw (i % n) (j % n) (k % n) := by
  have two := r.two_le
  have ne (x : α) {i : ℕ} (pos : 0 < i) (lt : i < n) : (ψ ^ i) x ≠ x :=
    fun eq => Nat.not_dvd_of_pos_of_lt pos lt ((r.pow_apply_eq_iff h).1 eq)
  have step (x : α) {i : ℕ} (pos : 0 < i) (lt : i + 1 < n) : Ccw x ((ψ ^ i) x) ((ψ ^ (i + 1)) x) := by
    have next := r.next ((ψ ^ i) x) (n - i)
    have ne₁ := ne x i.succ_pos lt
    have ne₂ := ne ((ψ ^ i) x) one_pos two
    rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), r.pow_eq_one, Perm.one_apply] at next
    rw [pow_one] at ne₂
    rw [pow_succ', Perm.mul_apply] at ne₁ ⊢
    by_picture [next, ne₁, ne₂, ne x pos (Nat.lt_of_succ_lt lt)]
  have mono (x : α) {i j : ℕ} (pos : 0 < i) (ij : i < j) (lt : j < n) : Ccw x ((ψ ^ i) x) ((ψ ^ j) x) := by
    induction j, ij using Nat.le_induction with
    | base => exact step x pos lt
    | succ j le ih => exact (ih (by omega)).trans (step x (by omega) lt)
  have sorted {i j k : Fin n} (lt : i < j ∧ j < k) : Ccw ((ψ ^ i.1) x) ((ψ ^ j.1) x) ((ψ ^ k.1) x) := by
    have ij : i.1 < j.1 := lt.1
    have jk : j.1 < k.1 := lt.2
    simpa only [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel ij.le, Nat.sub_add_cancel (ij.trans jk).le] using
      mono ((ψ ^ i.1) x) (i := j.1 - i.1) (j := k.1 - i.1) (by omega) (by omega) (by omega)
  have order : PreservesOrder fun i : Fin n => (ψ ^ i.1) x := fun _ _ _ c =>
    c.elim sorted (·.elim (sorted · |>.rotate.rotate) (sorted · |>.rotate))
  have lt (i : ℕ) : i % n < n := Nat.mod_lt _ (by omega)
  rw [← r.pow_mod i, ← r.pow_mod j, ← r.pow_mod k]
  exact order.ccw_iff (x := ⟨_, lt i⟩) (y := ⟨_, lt j⟩) (z := ⟨_, lt k⟩)

/-- The `k`-th power of a rotation is a rotation exactly if the residue of `k` divides the order. -/
theorem pow_iff (r : IsRotation ψ n) (h : PreservesOrder ψ) {k m : ℕ} : IsRotation (ψ ^ k) m ↔ k % n * m = n := by
  have two := r.two_le
  have lt : k % n < n := Nat.mod_lt _ (by omega)
  rw [← r.pow_mod k]
  generalize k % n = k at lt
  obtain rfl | pos := k.eq_zero_or_pos
  · exact iff_of_false (fun r => r.ne_one (pow_zero ψ)) (by omega)
  have between (x : α) (j : ℕ) : Ccw x (((ψ ^ k) ^ j) x) ((ψ ^ k) x) ↔ 0 < k * j % n ∧ k * j % n < k := by
    have := r.ccw_pow_iff h x (i := 0) (j := k * j) (k := k)
    rw [pow_zero, Perm.one_apply, pow_mul, Nat.zero_mod, Nat.mod_eq_of_lt lt] at this
    rw [this, ccw_def]
    omega
  have order {m : ℕ} (eq : k * m = n) : orderOf (ψ ^ k) = m := by
    rw [orderOf_pow' ψ pos.ne', r.orderOf_eq, ← eq, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ pos]
  refine ⟨fun r' => ?_, fun eq => ⟨Nat.lt_of_mul_lt_mul_left (a := k) (by omega), order eq, fun x j => ?_⟩⟩
  · obtain ⟨x, -⟩ : ∃ x, ψ x ≠ x := not_forall.1 fun all => r.ne_one (Equiv.ext all)
    have next := r'.next x (n / k + 1)
    have := Nat.div_add_mod n k
    have := Nat.mod_lt n pos
    rw [between, show k * (n / k + 1) = n + (k - n % k) by rw [Nat.mul_succ]; omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at next
    have eq : k * (n / k) = n := by omega
    rwa [← r'.orderOf_eq, order eq]
  · rw [between, ← eq, Nat.mul_mod_mul_left]
    exact fun ⟨pos, lt⟩ => Nat.not_dvd_of_pos_of_lt pos lt (Nat.dvd_mul_right _ _)

theorem conj {φ : Perm α} (r : IsRotation ψ n) (hφ : PreservesOrder φ) : IsRotation (φ * ψ * φ⁻¹) n :=
  ⟨r.two_le, ((MulAut.conj φ).orderOf_eq ψ).trans r.orderOf_eq,
    fun x k c => r.next (φ⁻¹ x) k (by simpa [conj_pow] using hφ.inv c)⟩

end IsRotation

end MappingClasses
