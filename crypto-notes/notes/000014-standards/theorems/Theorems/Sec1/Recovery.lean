import Theorems.Sec1.Conversions
import Theorems.Sec1.Signatures

/-! Sections 4.1.3 (step 5), 4.1.6 and 4.1.7. -/
namespace Standards.Sec1
open Curve.Point
variable {K : Fq} (T : Domain K) (H : Hash) (M : Bytes)

/-- `e` is the hash value without the bits to the right of the leftmost `⌈log₂ n⌉`. -/
theorem deriveInteger_eq {l : ℕ} (h : Vector Byte l) :
    deriveInteger T h = octetsToInteger h / 2 ^ (8 * l - clog2 T.n) := by
  have e : octetsToInteger h = natOfBitsMsb (octetsToBits h) := by
    rw [octetsToBits_eq, natOfBitsMsb_bitsOfBytesMsb, octetsToInteger]
  simp only [deriveInteger, octetsToInteger_bitsToOctets, e, toList_first, List.take_length]
  split
  · rw [Nat.sub_eq_zero_of_le ‹_›, pow_zero, Nat.div_one]
  · refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [natOfBitsMsb, Nat.testBit_div_two_pow, testBit_natOfBitsLsb, List.reverse_take,
      List.getElem?_drop, Vector.length_toList, Nat.add_comm i]

private theorem loop {α β : Type} (g : α → Option β) (body : α → Option β × Unit → Id (ForInStep (Option β × Unit)))
    (h : ∀ a, body a (none, ()) = (g a).elim (.yield (none, ())) fun b => .done (some b, ())) (l : List α) :
    forIn (m := Id) l (none, ()) body = (l.findSome? g, ()) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons, h, List.findSome?_cons]; cases g a; exacts [ih, rfl]

/-- The two candidates of step 1.6. -/
private def candidates (e r s : ℕ) (R : Point K) : List (Point K) :=
  [R, Curve.neg R].map fun R => T.mul (GF.ofNat T.n r)⁻¹.val (T.sub (T.mul s R) (T.mul e T.G))

private theorem recover_eq (r s : Interval T.n) (authentic) : recover T H M r s authentic = ((between 0 T.h).findSome? fun ⟨j, _⟩ =>
    if h : r + j * T.n < 2 ^ (8 * mlen K) then do
      let R ← octetsToPoint T.toCurve (0x02 :: integerToOctets (r + j * T.n) (mlen K) h)
      guard (T.mul T.n R = none)
      (hash H M).elim (some none) fun h => some <$> (candidates T (deriveInteger T h) r s R).find? authentic
    else none).join := by
  simp only [recover, show between 1 2 = [⟨1, by omega⟩, ⟨2, by omega⟩] from rfl]
  rw [loop]
  · generalize List.findSome? _ _ = o; cases o <;> rfl
  rintro ⟨j, _⟩
  dsimp only
  split
  swap
  · rfl
  cases octetsToPoint _ _ with
  | none => rfl
  | some R =>
    by_cases hR : T.mul T.n R = none
    swap
    · simp [hR]; rfl
    cases hash H M with
    | none => simp [hR]; rfl
    | some h =>
      generalize he : deriveInteger T h = e
      by_cases h₁ : authentic (T.mul (GF.ofNat T.n r)⁻¹.val (T.sub (T.mul s R) (T.mul e T.G))) <;>
        by_cases h₂ : authentic (T.mul (GF.ofNat T.n r)⁻¹.val (T.sub (T.mul s (Curve.neg R)) (T.mul e T.G))) <;>
        simp [hR, candidates, he, h₁, h₂] <;> rfl

variable [K.Valid] [v : T.Valid]

omit v in
private theorem lifts_iff {x : ℕ} (h) {R : Point K} : octetsToPoint T.toCurve (0x02 :: integerToOctets x (mlen K) h) = some R ↔
    ∃ a b, x = Fq.val a ∧ R = some (a, b) ∧ recoverY T.toCurve a 0 = some b := by
  have pos := mlen_pos (K := K)
  have : rightmost (mlen K) (0x02 :: (integerToOctets x (mlen K) h).toList) (by simp) = integerToOctets x (mlen K) h := by
    ext1; simp [rightmost]
  rw [octetsToPoint, if_no (by simp), dif_yes (by simp)]
  simp only [this, octetsToElement_eq, octetsToInteger_integerToOctets]
  simp [Option.bind_eq_some_iff, Fq.ofNat?_eq_some]
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm.trans (and_congr_left' eq_comm)

private theorem mem_candidates {e r s : ℕ} (hr : 1 ≤ r ∧ r ≤ T.n - 1) {R : T.Point} (hR : T.n • R = 0) {Q} :
    Q ∈ candidates T e r s R.1 ↔ ∃ Q' : T.Point, Q = Q'.1 ∧ T.n • Q' = 0 ∧
      (s • R = e • T.base + r • Q' ∨ s • (-R) = e • T.base + r • Q') := by
  have one (R : T.Point) (hR : T.n • R = 0) : Q = T.mul (GF.ofNat T.n r)⁻¹.val (T.sub (T.mul s R.1) (T.mul e T.G)) ↔
      ∃ Q' : T.Point, Q = Q'.1 ∧ T.n • Q' = 0 ∧ s • R = e • T.base + r • Q' := by
    rw [show some T.G = T.base.1 from rfl, ← val_nsmul, ← val_nsmul, ← val_sub, ← val_nsmul]
    have inv {P : T.Point} (hP : T.n • P = 0) : r • (GF.ofNat T.n r)⁻¹.val • P = P := by
      rw [smul_smul, nsmul_congr T hP (b := 1), one_nsmul]
      rw [Nat.cast_mul, cast_val, Nat.cast_one]; exact mul_inv_cancel₀ (cast_ne_zero T hr)
    have z : T.n • (s • R - e • T.base) = 0 := by rw [smul_sub, smul_comm, hR, smul_comm, nsmul_base]; simp
    constructor
    · rintro rfl; exact ⟨_, rfl, by rw [smul_comm, z, smul_zero], by rw [inv z]; abel⟩
    · rintro ⟨Q, rfl, hQ, eq⟩; rw [eq, add_sub_cancel_left, smul_comm, inv hQ]
  simp only [candidates, List.map, List.mem_cons, List.not_mem_nil, or_false, ← val_neg]
  rw [one R hR, one (-R) (by rw [smul_neg, hR, neg_zero]), ← exists_or]
  simp only [and_or_left]

/-- 4.1.6: a recovered key is one for which the signature is valid. -/
theorem recover_sound {r s : Interval T.n} {authentic Q} (e : recover T H M r s authentic = some Q) :
    authentic Q ∧ verify T H Q M r.val s.val := by
  obtain ⟨r, hr⟩ := r; obtain ⟨s, hs⟩ := s
  rw [recover_eq, Option.join_eq_some_iff] at e
  obtain ⟨⟨j, _⟩, -, e⟩ := List.exists_of_findSome?_eq_some e
  simp only [Option.dite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, lifts_iff] at e
  obtain ⟨_, _, ⟨x, y, hx, rfl, hy⟩, _, g, e⟩ := e
  cases hh : hash H M <;> simp [hh] at e
  rename_i h
  let R : T.Point := ⟨some (x, y), ((recoverY_eq_some_iff _).1 hy).1⟩
  have hR : T.n • R = 0 := val_eq_none.1 ((val_nsmul ..).trans (by simpa using g))
  obtain ⟨Q, rfl, hQ, eq⟩ := (mem_candidates T hr hR).1 (List.mem_of_find?_eq_some e)
  have hx : Fq.val x % T.n = r := by rw [← hx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨List.find?_some e, (verify_iff_point T H M Q hQ r s).2 ⟨hr, hs, h, x, ?_⟩⟩
  rcases eq with eq | eq
  · exact ⟨y, R, hh, hx, rfl, hR, eq⟩
  · obtain ⟨y', e'⟩ := neg_some T (R := R) rfl
    exact ⟨y', -R, hh, hx, e', by rw [smul_neg, hR, neg_zero], eq⟩

/-- 4.1.6: the signer's key is among the candidates, if `j ≤ h` reaches every field element. -/
theorem recover_complete (hq : K.q ≤ (T.h + 1) * T.n) (Q : T.Point) (hQ : T.n • Q = 0) {r s : Interval T.n}
    (e : verify T H Q.1 M r.val s.val) : recover T H M r s (· = Q.1) = some Q.1 := by
  obtain ⟨r, _⟩ := r; obtain ⟨s, _⟩ := s
  obtain ⟨hr, hs, h, x, y, R, hh, hx, hxy, hR, eq⟩ := (verify_iff_point T H M Q hQ r s).1 e
  have lt := Fq.val_lt x
  have split : r + Fq.val x / T.n * T.n = Fq.val x := hx ▸ Nat.mod_add_div' ..
  have hj : Fq.val x / T.n ≤ T.h := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (mul_comm T.n _ ▸ lt.trans_le hq))
  obtain ⟨R', y', hy', rec, hR', eq'⟩ : ∃ (R' : T.Point) (y' : K), R'.1 = some (x, y') ∧ recoverY T.toCurve x 0 = some y' ∧
      T.n • R' = 0 ∧ (R = R' ∨ R = -R') := by
    have on : T.OnCurve (some (x, y)) := hxy ▸ R.2
    obtain ⟨y', e'⟩ := neg_some T hxy
    by_cases c : compressedY (x, y) = 0 ∨ Curve.neg (some (x, y)) = some (x, y)
    · exact ⟨R, y, hxy, (recoverY_eq_some_iff _).2 ⟨on, c⟩, hR, .inl rfl⟩
    refine ⟨-R, y', e', (recoverY_eq_some_iff _).2 ⟨e' ▸ (-R).2, .inl ?_⟩, by rw [smul_neg, hR, neg_zero],
      .inr (neg_neg R).symm⟩
    have one (t : Fin 2) : t ≠ 0 → t = 1 := by omega
    by_contra n
    have a := (recoverY_eq_some_iff _).2 ⟨on, .inl (one _ (not_or.1 c).1)⟩
    rw [(recoverY_eq_some_iff _).2 ⟨e' ▸ (-R).2, .inl (one _ n)⟩] at a
    exact (not_or.1 c).2 (by rw [← hxy, ← val_neg, e', hxy, Option.some.inj a])
  rw [recover_eq]
  cases o : (between 0 T.h).findSome? _ with
  | none =>
    have := List.findSome?_eq_none_iff.1 o ⟨_, Nat.zero_le _, hj⟩ (List.mem_map.2 ⟨⟨_, by omega⟩, List.mem_finRange _, Subtype.ext (Nat.zero_add _)⟩)
    have b : r + Fq.val x / T.n * T.n < 2 ^ (8 * mlen K) := by rw [split]; exact lt.trans_le (q_le K)
    simp only [dif_yes b, (lifts_iff T b).2 ⟨x, y', split, hy', rec⟩, hh] at this
    simp [← val_nsmul, hR', val_zero] at this
    exact absurd rfl (this _ ((mem_candidates T hr hR').2 ⟨Q, rfl, hQ, by rcases eq' with rfl | rfl; exacts [.inl eq, .inr eq]⟩))
  | some o' =>
    obtain ⟨⟨j, _⟩, -, e⟩ := List.exists_of_findSome?_eq_some o
    simp only [Option.dite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, hh] at e
    obtain ⟨_, _, -, _, -, e⟩ := e
    simp only [Option.elim_some, Option.map_eq_map, Option.map_eq_some_iff] at e
    obtain ⟨Q', e, rfl⟩ := e
    exact congrArg some (by simpa using List.find?_some e)

/-- 4.1.7: the result is a key pair, and the message holds a valid signature on itself. -/
theorem selfSign_sound {I form draw s i U} (e : selfSign T H I form draw s i = some (some (U, M))) :
    U.Q = (generateKeyPair T U.d).Q ∧ ∃ r : ℕ, M = form I (r, s) ∧ verify T H U.Q M r s.val := by
  refine selfSign.partial_correctness T H I form draw s
    (fun _ o => o = some (U, M) → U.Q = _ ∧ ∃ r : ℕ, M = form I (r, s) ∧ verify T H U.Q M r s.val) ?_ i _ e rfl
  rintro f ih i _ e rfl
  dsimp only at e
  split at e
  · exact ih _ _ e rfl
  split_ifs at e with hr
  · exact ih _ _ e rfl
  simp only [Option.some.injEq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
    Prod.mk.injEq] at e
  obtain ⟨h, -, Q, hQ, _, rfl, rfl⟩ := e
  have := recover_sound T H _ hQ
  exact ⟨of_decide_eq_true this.1, _, rfl, this.2⟩

end Standards.Sec1
