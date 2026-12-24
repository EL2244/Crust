import Theorems.Sec1.Schemes

/-! Section 4: ECDSA. -/
namespace Standards.Sec1
open Curve.Point
variable {K : Fq} (T : Domain K) (H : Hash) (M : Bytes)

/-- One turn of the loop of 4.1.3 succeeds with `k`. -/
def Signs (d k : Interval T.n) (r s : ℕ) : Prop :=
  ∃ x y h, T.mul k T.G = some (x, y) ∧ hash H M = some h ∧ r = Fq.val x % T.n ∧ r ≠ 0 ∧
    s = ((GF.ofNat T.n k)⁻¹ * .ofNat T.n (deriveInteger T h + r * d)).val ∧ s ≠ 0

theorem signs_of_sign {d draw criteria i r s} (e : sign T H d M draw criteria i = some (some (r, s))) :
    criteria r ∧ ∃ j ≥ i, Signs T H M d (draw j) r s := by
  refine sign.partial_correctness T H d M draw criteria
    (fun i o => ∀ r s, o = some (r, s) → criteria r ∧ ∃ j ≥ i, Signs T H M d (draw j) r s) ?_ i _ e r s rfl
  rintro f ih i _ e r s rfl
  have again (e : f (i + 1) = some (some (r, s))) : criteria r ∧ ∃ j ≥ i, Signs T H M d (draw j) r s :=
    (ih _ _ e r s rfl).imp_right fun ⟨j, _, h⟩ => ⟨j, by omega, h⟩
  dsimp only at e
  split at e
  · exact again e
  split at e
  · exact again e
  split at e
  · cases e
  rename_i x y hR hr _ h hh
  split_ifs at e with hs
  · exact again e
  cases e
  push Not at hr
  exact ⟨hr.2, i, le_rfl, x, y, h, hR, hh, rfl, hr.1, rfl, fun z => hs (GF.ext z)⟩

/-- The loop ends at a draw that succeeds, if not before. -/
theorem sign_ends {d draw criteria j r s} (h : Signs T H M d (draw j) r s) (hc : criteria r) {i} (hi : i ≤ j) :
    ∃ S, sign T H d M draw criteria i = some (some S) := by
  obtain ⟨x, y, h, hR, hh, rfl, hr, rfl, hs⟩ := h
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [sign]; simp only [generateKeyPair, hR, hh, elementToInteger]
    rw [if_no (by simp [hr, hc]), if_no fun z => hs (congrArg GF.val z)]; exact ⟨_, rfl⟩
  | of_succ i _ ih =>
    rw [sign]; simp only [hh]
    split
    · exact ih
    split
    · exact ih
    split_ifs
    exacts [ih, ⟨_, rfl⟩]

variable [K.Valid] [v : T.Valid]

omit [K.Valid] v in
theorem cast_val (a : GF T.n) : (a.val : GF T.n) = a := GF.ofNat_val a

theorem nsmul_congr {P : T.Point} (hP : T.n • P = 0) {a b : ℕ} (h : (a : GF T.n) = b) : a • P = b • P := by
  have : a % T.n = b % T.n := congrArg GF.val h
  rw [← Nat.mod_add_div a T.n, ← Nat.mod_add_div b T.n, this]
  simp only [add_nsmul, mul_nsmul, hP, smul_zero]

omit [K.Valid] v in
theorem cast_ne_zero {a : ℕ} (h : 1 ≤ a ∧ a ≤ T.n - 1) : (a : GF T.n) ≠ 0 := fun e => by
  have : a % T.n = 0 % T.n := congrArg GF.val e
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this; omega

omit [K.Valid] v in
theorem verifyWith_iff (r s : ℕ) (R) : verifyWith T H M r s R ↔ (1 ≤ r ∧ r ≤ T.n - 1) ∧ (1 ≤ s ∧ s ≤ T.n - 1) ∧
    ∃ h x y, hash H M = some h ∧ Fq.val x % T.n = r ∧
      R (GF.ofNat T.n (deriveInteger T h) * (GF.ofNat T.n s)⁻¹).val (GF.ofNat T.n r * (GF.ofNat T.n s)⁻¹).val = some (x, y) := by
  have := T.n.pos_of_neZero
  have cast (a : ℕ) : @Eq (GF T.n) ((a : ℤ) mod T.n) (.ofNat T.n a) := GF.ext (by
    change ((a : ℤ) mod T.n).val = a % T.n; rw [val_mod, ← Int.natCast_mod, Int.toNat_natCast])
  simp only [verifyWith, cast]
  split_ifs with c
  swap
  · simp; omega
  have c : (1 ≤ r ∧ r ≤ T.n - 1) ∧ 1 ≤ s ∧ s ≤ T.n - 1 := by omega
  cases hash H M with
  | none => simp
  | some h =>
    simp only [c, true_and, Option.some.injEq, exists_and_left, exists_eq_left']
    split
    · rename_i e; simp [e, elementToInteger]; norm_cast; simp
    · rename_i e; simp; exact fun x _ y h => e x y h

omit [K.Valid] v in
theorem verifyWith_range {r s : ℤ} {R} (h : verifyWith T H M r s R) : (1 ≤ r ∧ r < T.n) ∧ 1 ≤ s ∧ s < T.n := by
  simp only [verifyWith] at h; split_ifs at h with c
  · omega
  · cases h

/-- 4.1.5: the signer's own method gives the same verdict. -/
theorem verifyAlternative_eq (d) (r s : ℤ) :
    verifyAlternative T H d M r s = verify T H (generateKeyPair T d).Q M r s := by
  unfold verifyAlternative verify; congr; ext1 u₁; ext1 u₂
  rw [generateKeyPair_Q]
  change T.mul _ T.base.1 = T.add (T.mul _ T.base.1) _
  rw [← val_nsmul, ← val_nsmul, ← val_nsmul, ← val_add, smul_smul, add_nsmul]

/-- The valid signatures under a key pair are those that some `k` gives. -/
theorem verify_iff (d) (r s : ℕ) : verify T H (generateKeyPair T d).Q M r s ↔ ∃ k, Signs T H M d k r s := by
  have pos := T.n.pos_of_neZero
  rw [← verifyAlternative_eq, verifyAlternative, verifyWith_iff]
  have mul (a) : T.mul a (some T.G) = (a • T.base).1 := (val_nsmul a T.base).symm
  simp only [Signs, mul]
  constructor
  · rintro ⟨hr, hs, h, x, y, hh, rfl, e⟩
    generalize hx : Fq.val x % T.n = r at *
    generalize hk : GF.val _ + GF.val _ * d.val = k at e
    have k0 : (k : GF T.n) ≠ 0 := fun z => by
      rw [nsmul_congr T (nsmul_base T) (z.trans Nat.cast_zero.symm), zero_nsmul, val_zero] at e; cases e
    have lt := GF.val_lt (k : GF T.n)
    have : (k : GF T.n).val ≠ 0 := fun z => k0 (GF.ext z)
    refine ⟨⟨(k : GF T.n).val, by omega⟩, x, y, h, by rw [← e, nsmul_congr T (nsmul_base T) (cast_val T _)], hh,
      hx.symm, by omega, ?_, by omega⟩
    have hs' := cast_ne_zero T hs
    rw [← Nat.mod_eq_of_lt (show s < T.n by omega)]
    refine congrArg GF.val (?_ : (s : GF T.n) = (((k : GF T.n).val : GF T.n))⁻¹ * (deriveInteger T h + r * d.val : ℕ))
    rw [cast_val, eq_inv_mul_iff_mul_eq₀ k0, ← hk]
    simp only [Nat.cast_add, Nat.cast_mul, cast_val]
    change ((_ : ℕ) * (s : GF T.n)⁻¹ + (_ : ℕ) * (s : GF T.n)⁻¹ * _) * _ = _
    field_simp
  · rintro ⟨k, x, y, h, e, hh, rfl, hr, hs, hs0⟩
    have := Nat.mod_lt (Fq.val x) pos
    have lt : s < T.n := hs ▸ GF.val_lt _
    refine ⟨by omega, by omega, h, x, y, hh, rfl, e ▸ congrArg _ (nsmul_congr T (nsmul_base T) ?_)⟩
    have hk := cast_ne_zero T k.2
    have hs' := cast_ne_zero T (a := s) (by omega)
    have : (s : GF T.n) = (k.val : GF T.n)⁻¹ * (deriveInteger T h + (Fq.val x % T.n : ℕ) * d.val : ℕ) := hs ▸ cast_val T _
    simp only [Nat.cast_add, Nat.cast_mul, cast_val] at this ⊢
    change (_ : ℕ) * (s : GF T.n)⁻¹ + (_ : ℕ) * (s : GF T.n)⁻¹ * _ = _
    field_simp at this ⊢
    linear_combination -this

theorem verify_sign {d draw criteria i r s} (e : sign T H d M draw criteria i = some (some (r, s))) :
    verify T H (generateKeyPair T d).Q M r s :=
  let ⟨_, _, _, h⟩ := signs_of_sign T H M e; (verify_iff T H M d r s).2 ⟨_, h⟩

/-- The point of step 5 of 4.1.4 is the `R` with `s R = e G + r Q`. -/
theorem verify_iff_point (Q : T.Point) (hQ : T.n • Q = 0) (r s : ℕ) : verify T H Q.1 M r s ↔
    (1 ≤ r ∧ r ≤ T.n - 1) ∧ (1 ≤ s ∧ s ≤ T.n - 1) ∧ ∃ h x y, ∃ R : T.Point, hash H M = some h ∧ Fq.val x % T.n = r ∧
      R.1 = some (x, y) ∧ T.n • R = 0 ∧ s • R = deriveInteger T h • T.base + r • Q := by
  rw [verify, verifyWith_iff]
  refine and_congr_right fun _ => and_congr_right fun hs => exists₃_congr fun h x y => ?_
  have hs' := cast_ne_zero T hs
  rw [show some T.G = T.base.1 from rfl, ← val_nsmul, ← val_nsmul, ← val_add]
  have c {P : T.Point} (hP : T.n • P = 0) (a : ℕ) : s • (GF.ofNat T.n a * (GF.ofNat T.n s)⁻¹).val • P = a • P := by
    rw [smul_smul]; refine nsmul_congr T hP ?_
    rw [Nat.cast_mul, cast_val]; exact mul_div_cancel₀ (a : GF T.n) hs'
  constructor
  · rintro ⟨hh, hx, e⟩
    exact ⟨_, hh, hx, e, by rw [smul_add, smul_comm, nsmul_base, smul_comm, hQ]; simp,
      by rw [smul_add, c (nsmul_base T), c hQ]⟩
  · rintro ⟨R, hh, hx, e, hR, eq⟩
    refine ⟨hh, hx, e ▸ congrArg _ (sub_eq_zero.1 (by_contra fun n => nsmul_ne_zero T ⟨s, hs⟩ ?_ n ?_))⟩
    · rw [smul_sub, hR, smul_add, smul_comm, nsmul_base, smul_comm, hQ]; simp
    · rw [smul_sub, smul_add, c (nsmul_base T), c hQ, eq, sub_self]

omit v in
theorem neg_some {x y : K} {R : T.Point} [T.toCurve.Smooth] (e : R.1 = some (x, y)) : ∃ y', (-R).1 = some (x, y') := by
  rw [val_neg, e]; cases K <;> exact ⟨_, rfl⟩

/-- 4.1.3: `(r, -s mod n)` is an equivalent signature. -/
theorem verify_neg (Q : T.Point) (hQ : T.n • Q = 0) {r s : ℕ} (h : verify T H Q.1 M r s) :
    verify T H Q.1 M r (T.n - s : ℕ) := by
  rw [verify_iff_point T H M Q hQ] at h ⊢
  obtain ⟨hr, hs, h, x, y, R, hh, hx, e, hR, eq⟩ := h
  obtain ⟨y', e'⟩ := neg_some T e
  refine ⟨hr, by omega, h, x, y', -R, hh, hx, e', by rw [smul_neg, hR, neg_zero], ?_⟩
  rw [← eq, smul_neg, neg_eq_iff_add_eq_zero, ← add_nsmul, Nat.sub_add_cancel (by omega), hR]

end Standards.Sec1
