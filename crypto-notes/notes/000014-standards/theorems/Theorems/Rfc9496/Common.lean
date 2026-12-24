import Theorems.Rfc7748.Curves
import Standards.Rfc9496

/-! Section 2, and what the two groups share. -/
namespace Standards.Rfc9496
open Edwards
variable {p : ℕ} [NeZero p] [hp : GF.OddPrime p] {u v : GF p}

theorem IS_NEGATIVE_neg (h : u ≠ 0) : IS_NEGATIVE (-u) = !IS_NEGATIVE u := by
  have := hp.prime.eq_two_or_odd; have := hp.two_lt; have := u.val_lt
  have : u.val ≠ 0 := fun e => h (GF.ext (by rw [e]; exact (Nat.zero_mod p).symm))
  simp only [IS_NEGATIVE, GF.val_neg, Nat.mod_eq_of_lt (show p - u.val < p by omega)]
  grind

omit hp in
theorem CT_ABS_eq_CT_SELECT (u : GF p) : CT_ABS u = CT_SELECT (-u) (IS_NEGATIVE u) u := rfl

/-- `CT_ABS u` is the nonnegative one of `u` and `-u`. -/
theorem CT_ABS_eq_iff : CT_ABS u = v ↔ IS_NEGATIVE v = false ∧ v ^ 2 = u ^ 2 := by
  have z : IS_NEGATIVE (0 : GF p) = false := by simp [IS_NEGATIVE, show (0 : GF p).val = 0 from Nat.zero_mod p]
  rw [sq_eq_sq_iff_eq_or_eq_neg, CT_ABS]
  rcases eq_or_ne u 0 with rfl | h
  · grind
  · have := IS_NEGATIVE_neg h; grind

theorem CT_ABS_spec (u : GF p) : IS_NEGATIVE (CT_ABS u) = false ∧ CT_ABS u ^ 2 = u ^ 2 := CT_ABS_eq_iff.1 rfl

theorem eq_of_sq_eq (hu : IS_NEGATIVE u = false) (hv : IS_NEGATIVE v = false) (h : u ^ 2 = v ^ 2) : u = v :=
  (CT_ABS_eq_iff.2 ⟨hu, rfl⟩).symm.trans (CT_ABS_eq_iff.2 ⟨hv, h.symm⟩)

/-- The four cases of 4.2 and 5.2, where `n` is the nonsquare `SQRT_M1` or `-1`. -/
structure IsSqrtRatio (n u v : GF p) (result : Bool × GF p) : Prop where
  nonnegative : IS_NEGATIVE result.2 = false
  square : u ≠ 0 → v ≠ 0 → IsSquare (u / v) → result.1 = true ∧ result.2 ^ 2 = u / v
  zero : u = 0 → result = (true, 0)
  infinite : v = 0 → u ≠ 0 → result = (false, 0)
  nonsquare : u ≠ 0 → v ≠ 0 → ¬IsSquare (u / v) → result.1 = false ∧ result.2 ^ 2 = n * (u / v)

/-- The cases without division. -/
theorem IsSqrtRatio.cases {n r : GF p} {b : Bool} (h : IsSqrtRatio n u v (b, r)) (hu : u ≠ 0) :
    b = true ∧ r ^ 2 * v = u ∨ b = false ∧ v = 0 ∧ r = 0 ∨
      b = false ∧ v ≠ 0 ∧ ¬IsSquare (u / v) ∧ r ^ 2 * v = n * u := by
  by_cases hv : v = 0
  · cases h.infinite hv hu; simp [hv]
  by_cases s : IsSquare (u / v)
  · obtain ⟨e, e'⟩ := h.square hu hv s
    exact .inl ⟨e, by rw [e']; field_simp⟩
  · obtain ⟨e, e'⟩ := h.nonsquare hu hv s
    exact .inr (.inr ⟨e, hv, s, by rw [e']; field_simp⟩)

theorem IsSqrtRatio.inv {n r w : GF p} {b : Bool} (h : IsSqrtRatio n 1 v (b, r)) (hw : w ≠ 0) (e : v = w ^ 2) :
    b = true ∧ (r * w) ^ 2 = 1 := by
  obtain ⟨e₁, e₂⟩ := h.square one_ne_zero (by simp [e, hw]) ⟨1 / w, by rw [e]; field_simp⟩
  exact ⟨e₁, by rw [mul_pow, e₂, e]; field_simp⟩

variable {E : Edwards (GF p)} [E.Complete]

/-- The valid internal representations are those of the doubles of points. -/
def Valid (E : Edwards (GF p)) [E.Complete] (r : Extended (GF p)) : Prop := ∃ P : E.Point, Represents r (2 • P)

theorem Valid.add {r s} (hr : Valid E r) (hs : Valid E s) : Valid E (E.addExtended r s) :=
  let ⟨P, h⟩ := hr; let ⟨Q, h'⟩ := hs; ⟨P + Q, nsmul_add P Q 2 ▸ h.add h'⟩
theorem Valid.neg {r} (hr : Valid E r) : Valid E r.neg :=
  let ⟨P, h⟩ := hr; ⟨-P, neg_nsmul P 2 ▸ h.neg⟩
theorem Valid.mul {r} (hr : Valid E r) (k : ℕ) : Valid E (E.mulExtended k r) :=
  let ⟨P, h⟩ := hr; ⟨k • P, smul_comm k 2 P ▸ h.mul k⟩

end Standards.Rfc9496
