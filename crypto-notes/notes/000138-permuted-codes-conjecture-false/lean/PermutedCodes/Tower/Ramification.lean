import PermutedCodes.Tower.Equation

/-!
# The tower is ramified at few places

The next level adjoins a root of `lhs z = rhs (x r)`. A pole of the right side does no harm if it can be removed by
subtracting some `lhs w`, which amounts to replacing `z` by `z - w`. Most poles can be removed, and that is why the genus
stays small.

At a pole of `rhs (x r)` other than infinity, the values of `x 0, x 1, …` read `0, …, 0, α, ∞, …, ∞`, with `α` at some
position `t`. By the symmetry of the equation, `α ^ 2 / x (t - j)` obeys the same recursion in `j` as `x (t + j)`, and the
two have the same principal part. So the pole can be removed as long as this mirror image lasts, which it does if `t` is past
the middle.
-/

noncomputable section

namespace PermutedCodes.Tower

open Place

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {ℓ r : ℕ} (hK : IsSquareField K ℓ)
include hK

section OnePlace

variable {P : Place K F} {x y : F}

/-- Where `x` has the value `α`, the right sides at `x` and at its mirror image have the same principal part. -/
theorem rhs_sub_mirror_regular {α : K} (hα : α ^ ℓ = α) (hx : P.HasValue x α) :
    rhs ℓ x - rhs ℓ (algebraMap K F α ^ 2 / x) ∈ P.atLeast 0 := by
  have two := hK.two_le
  have := hK.charP_extension F
  have fixed : algebraMap K F α ^ ℓ = algebraMap K F α := by rw [← map_pow, hα]
  have near := (hasValue_rhs two (hasValue_zero_iff.2 hx) (b := 0) (by simp [Follows, show ℓ ≠ 0 by omega])).regular
  rw [CharTwo.sub_eq_add, rhs_eq_div two, lhs_add hK, hK.add_pow, lhs.eq_1 ℓ (algebraMap K F α), fixed,
    CharTwo.add_self_eq_zero, add_zero] at near
  rw [rhs_div two (by rw [pow_right_comm, fixed]), rhs_eq_div two, CharTwo.sub_eq_add]
  by_cases l0 : lhs ℓ x = 0
  · simp [l0]
  convert Submodule.sub_mem _ near (P.const_mem α) using 1
  field_simp
  rw [lhs]
  ring

/-- Two solutions that have the same principal part at one step have it at the next. -/
theorem rhs_sub_rhs_regular (pole : P.ord x < 0) (h : lhs ℓ x - lhs ℓ y ∈ P.atLeast 0) :
    rhs ℓ x - rhs ℓ y ∈ P.atLeast 0 := by
  have two := hK.two_le
  have close : x - y ∈ P.atLeast 0 := by
    rw [P.mem_atLeast_of_nonpos le_rfl, ← not_lt] at h ⊢
    rwa [← ord_lhs_neg_iff two, lhs_sub hK]
  have pole' : P.ord y < 0 := not_le.1 fun regular => pole.not_ge <|
    (P.mem_atLeast_of_nonpos le_rfl).1 (by simpa using Submodule.add_mem _ close (P.mem_of_le_ord regular))
  convert Submodule.add_mem _ (Submodule.sub_mem _ (rhs_sub_regular two pole) (rhs_sub_regular two pole')) close using 1
  ring

end OnePlace

namespace Level

variable (L : Level K ℓ r) {P : Place K L.F}

theorem lhs_succ {i : ℕ} (hi : i < r) : lhs ℓ (L.x (i + 1)) = rhs ℓ (L.x i) := (L.follows i hi).lhs_eq_rhs hK.two_le

/-- Away from the zeros and poles of `lhs (x 0)`, no right side has a zero or a pole. -/
theorem ord_rhs_of_unit (h : P.ord (lhs ℓ (L.x 0)) = 0) {i : ℕ} (hi : i ≤ r) : P.ord (rhs ℓ (L.x i)) = 0 := by
  induction i with
  | zero => exact ord_rhs_eq_zero hK.two_le h
  | succ i ih => exact ord_rhs_eq_zero hK.two_le (L.lhs_succ hK hi ▸ ih (by omega))

/-- Once the right side has a pole, it keeps it, and each step divides the order by `ℓ`. -/
theorem pole_persists {t : ℕ} (pole : P.ord (rhs ℓ (L.x t)) < 0) (j : ℕ) (hj : t + j ≤ r) :
    P.ord (rhs ℓ (L.x (t + j))) < 0 ∧ P.ord (rhs ℓ (L.x t)) = ℓ ^ j * P.ord (rhs ℓ (L.x (t + j))) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    obtain ⟨neg, eq⟩ := ih (by omega)
    rw [← L.lhs_succ hK (i := t + j) hj] at neg eq
    rw [ord_lhs_neg_iff hK.two_le] at neg
    rw [← add_assoc, ord_rhs_of_pole hK.two_le neg, eq, ord_lhs_of_pole hK.two_le neg]
    exact ⟨neg, by ring⟩

/-- A pole that first appears at position `s + 1` can be removed for `s` more steps. -/
theorem removable_of_first {s : ℕ} (regular : 0 ≤ P.ord (rhs ℓ (L.x s))) (pole : P.ord (rhs ℓ (L.x (s + 1))) < 0)
    {j : ℕ} (hj : j ≤ s) (hr : s + 1 + j ≤ r) : ∃ w, rhs ℓ (L.x (s + 1 + j)) - lhs ℓ w ∈ P.atLeast 0 := by
  have two := hK.two_le
  have := hK.charP
  rw [← L.lhs_succ hK (by omega)] at regular
  obtain ⟨α, root, value⟩ := exists_value_of_lhs hK <| P.mem_of_le_ord <|
    regular.lt_of_ne' fun unit => pole.ne (ord_rhs_eq_zero two unit)
  have fixed : α ^ ℓ = α := sub_eq_zero.1 ((CharTwo.sub_eq_add _ _).trans root)
  have back (i : ℕ) (hi : i < r) := mirror (c := algebraMap K L.F α ^ 2) two
    (by rw [pow_right_comm, ← map_pow, fixed]) (L.lhs_succ hK hi)
  refine ⟨algebraMap K L.F α ^ 2 / L.x (s - j), ?_⟩
  induction j with
  | zero => rw [back _ (by omega)]; exact rhs_sub_mirror_regular hK fixed value
  | succ j ih =>
    have same := ih (by omega) (by omega)
    have neg := (L.pole_persists hK pole j (by omega)).1
    rw [← L.lhs_succ hK (by omega)] at same neg
    rw [back _ (by omega), show s - (j + 1) + 1 = s - j by omega]
    exact rhs_sub_rhs_regular hK ((ord_lhs_neg_iff two).1 neg) same

/-- A pole that has not appeared by the middle of the tower can be removed. -/
theorem removable (h : 0 ≤ P.ord (rhs ℓ (L.x (r / 2)))) : ∃ w, rhs ℓ (L.x r) - lhs ℓ w ∈ P.atLeast 0 := by
  by_contra none
  have regular (s : ℕ) (hs : r / 2 ≤ s) : s ≤ r → 0 ≤ P.ord (rhs ℓ (L.x s)) := by
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => h
    | succ s hs ih =>
      refine fun le => not_lt.1 fun pole => none ?_
      simpa only [Nat.add_sub_cancel' le] using
        L.removable_of_first hK (ih (by omega)) pole (j := r - (s + 1)) (by omega) (by omega)
  exact none ⟨0, Submodule.sub_mem _ (P.mem_of_le_ord (regular r (by omega) le_rfl)) (lhs_regular (Submodule.zero_mem _))⟩

theorem deg_poles_rhs {i : ℕ} (hi : i ≤ r) : deg (poles K (rhs ℓ (L.x i))) = (ℓ : ℤ) ^ (r + 1) := by
  rw [Tower.deg_poles_rhs hK.two_le, L.deg_poles i hi, pow_succ']

/-- **The poles that cannot be removed have degree at most `ℓ ^ (r / 2 + 1)`,** out of `ℓ ^ (r + 1)` in all. -/
theorem exists_ramification_divisor : ∃ S : Divisor K L.F, 0 ≤ S ∧ deg S = (ℓ : ℤ) ^ (r / 2 + 1) ∧
    ∀ P : Place K L.F, ∃ w, rhs ℓ (L.x r) - lhs ℓ w ∈ P.atLeast (-S P) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Divisor K L.F, ∀ P, S P = if P.ord (rhs ℓ (L.x (r / 2))) < 0 then -P.ord (rhs ℓ (L.x r)) else 0 :=
    ⟨.onFinset (principal K (rhs ℓ (L.x r))).support _ (by simp), fun _ => Finsupp.onFinset_apply⟩
  obtain ⟨j, hj⟩ : ∃ j, r / 2 + j = r := ⟨r - r / 2, by omega⟩
  have early (P : Place K L.F) (pole : P.ord (rhs ℓ (L.x (r / 2))) < 0) := L.pole_persists hK pole j hj.le
  rw [hj] at early
  have scaled : (ℓ : ℤ) ^ j • S = poles K (rhs ℓ (L.x (r / 2))) := Finsupp.ext fun P => by
    rw [Finsupp.smul_apply, smul_eq_mul, hS, poles_apply]
    split_ifs with pole
    · rw [mul_neg, ← (early P pole).2]; omega
    · omega
  refine ⟨S, fun P => ?_, ?_, fun P => ?_⟩
  · rw [hS]
    split_ifs with pole
    exacts [neg_nonneg.2 (early P pole).1.le, le_rfl]
  · refine mul_left_cancel₀ (pow_ne_zero j (show (ℓ : ℤ) ≠ 0 by have := hK.two_le; omega)) ?_
    rw [← smul_eq_mul, ← map_zsmul deg, scaled, L.deg_poles_rhs hK (by omega), ← pow_add]
    congr 1
    omega
  · rw [hS]
    split_ifs with pole
    · have := (early P pole).1
      exact ⟨0, Submodule.sub_mem _ (P.mem_of_le_ord (by omega)) (mem_of_le (lhs_regular (Submodule.zero_mem _)) (by omega))⟩
    · exact L.removable hK (not_lt.1 pole)

end Level

end PermutedCodes.Tower
