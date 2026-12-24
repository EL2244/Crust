import Theorems.BinaryField.Spaced
import Theorems.BinaryField.Trace
import Theorems.Curve.Binary

/-!
The number of points of a binary curve. A curve and its quadratic twist have `2 q + 2` points together. Multiples of
points are checked in the coordinates `(X / Z, Y / Z²)`, with the arithmetic of `Theorems.BinaryField.Spaced`.
-/
namespace Standards.BinaryWeierstrass
open Spaced
variable {m : ℕ} {r : BitVec m} [Fact (Irreducible (modulus r))] (B : BinaryWeierstrass (GF2 m r))

/-- The quadratic twist, for an odd degree. -/
def twist : BinaryWeierstrass (GF2 m r) := ⟨B.a + 1, B.b⟩

instance [h : B.Smooth] : B.twist.Smooth := ⟨h.b⟩

theorem onCurve_div {x y : GF2 m r} (hx : x ≠ 0) :
    B.OnCurve (some (x, y)) ↔ (y / x) ^ 2 + y / x = x + B.a + B.b / x ^ 2 := by
  rw [OnCurve]; field_simp

private theorem card_fibre (odd : m % 2 = 1) (x : GF2 m r) : Nat.card {y // B.OnCurve (some (x, y))} =
    if x = 0 then 1 else if GF2.trace (x + B.a + B.b / x ^ 2) = 0 then 2 else 0 := by
  split_ifs with hx h
  · subst hx
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨B.b ^ 2 ^ (m - 1), by simp [OnCurve, GF2.sq_pow]⟩, fun ⟨y, hy⟩ => Subtype.ext ?_⟩
    have : (y + B.b ^ 2 ^ (m - 1)) ^ 2 = 0 := by have := GF2.sq_pow B.b; rw [OnCurve] at hy; grind
    grind
  · obtain ⟨α, hα⟩ := (GF2.exists_sq_add_iff odd _).2 h
    refine Nat.card_eq_two_iff.2 ⟨⟨α * x, ?_⟩, ⟨(α + 1) * x, ?_⟩, fun e => by have := congrArg Subtype.val e; grind, Set.eq_univ_of_forall fun ⟨y, hy⟩ => ?_⟩
    · simpa [B.onCurve_div hx, hx]
    · simp only [B.onCurve_div hx, mul_div_cancel_right₀ _ hx]; grind
    · rw [B.onCurve_div hx] at hy
      have : (y / x + α) * (y / x + α + 1) = 0 := by grind
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]; grind
  · have : IsEmpty {y // B.OnCurve (some (x, y))} :=
      ⟨fun ⟨y, hy⟩ => h ((GF2.exists_sq_add_iff odd _).1 ⟨_, (B.onCurve_div hx).1 hy⟩)⟩
    exact Nat.card_of_isEmpty

theorem card_add_card_twist (odd : m % 2 = 1) : Nat.card B.Point + Nat.card B.twist.Point = 2 * 2 ^ m + 2 := by
  have e (B : BinaryWeierstrass (GF2 m r)) : B.Point ≃ Option (Σ x, {y // B.OnCurve (some (x, y))}) :=
    ⟨fun | ⟨.none, _⟩ => .none | ⟨some (x, y), h⟩ => some ⟨x, y, h⟩,
     fun | .none => ⟨.none, trivial⟩ | some ⟨x, y, h⟩ => ⟨some (x, y), h⟩,
     by rintro ⟨_ | _, _⟩ <;> rfl, by rintro (_ | _) <;> rfl⟩
  have (x : GF2 m r) : Nat.card {y // B.OnCurve (some (x, y))} + Nat.card {y // B.twist.OnCurve (some (x, y))} = 2 := by
    rw [card_fibre _ odd, card_fibre _ odd, twist, show x + (B.a + 1) + B.b / x ^ 2 = x + B.a + B.b / x ^ 2 + 1 by ring,
      GF2.trace_add _ 1, GF2.trace_one odd]
    rcases GF2.trace_eq (x + B.a + B.b / x ^ 2) with h | h <;> split_ifs <;> simp_all [CharTwo.add_self_eq_zero]
  simp only [Nat.card_congr (e _), Finite.card_option, Nat.card_sigma]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  simp [this, GF2.card, mul_comm]

/-! ## Multiples -/

/-- Doubling, passed on to `k`. An exceptional case makes `Z` zero, and it stays zero. -/
@[inline] private def dbl {α : Type} (mul : ℕ → ℕ → ℕ) (a X Y Z : ℕ) (k : ℕ → ℕ → ℕ → α) : α :=
  seq (mul X X) fun XX => seq (Nat.xor XX Y) fun L => seq (mul X Z) fun C => seq (mul C C) fun Z₃ =>
  seq (Nat.xor L C) fun LC => seq (Nat.xor (mul L LC) (mul a Z₃)) fun X₃ =>
  seq (mul XX XX) fun X4 => seq (mul LC C) fun E => seq (Nat.xor (mul X4 Z₃) (mul E X₃)) fun Y₃ => k X₃ Y₃ Z₃

/-- Addition of the affine point `(x, y)`. -/
@[inline] private def madd {α : Type} (mul : ℕ → ℕ → ℕ) (a x y X Y Z : ℕ) (k : ℕ → ℕ → ℕ → α) : α :=
  seq (mul Z Z) fun ZZ => seq (Nat.xor (mul y ZZ) Y) fun A => seq (Nat.xor (mul x Z) X) fun D => seq (mul Z D) fun C =>
  seq (mul C C) fun Z₃ => seq (mul A C) fun E => seq (mul D C) fun G =>
  seq (Nat.xor (Nat.xor (mul A A) E) (Nat.xor (mul a Z₃) (mul D G))) fun X₃ =>
  seq (Nat.xor (mul x Z₃) X₃) fun H => seq (Nat.xor (mul y Z₃) X₃) fun I =>
  seq (Nat.xor (mul E H) (mul I Z₃)) fun Y₃ => k X₃ Y₃ Z₃

private def ladder (mul : ℕ → ℕ → ℕ) (a x y k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, X, Y, Z => (X, Y, Z)
  | i + 1, X, Y, Z => dbl mul a X Y Z fun X Y Z =>
    cond (k.testBit i) (madd mul a x y X Y Z fun X Y Z => ladder mul a x y k i X Y Z) (ladder mul a x y k i X Y Z)

/-- If `Z` is not zero, then the numbers are coordinates of `P`. -/
private def Rep (P : B.Point) (XYZ : ℕ × ℕ × ℕ) : Prop :=
  ∃ X Y Z : GF2 m r, Has XYZ.1 X ∧ Has XYZ.2.1 Y ∧ Has XYZ.2.2 Z ∧ (Z ≠ 0 → P.1 = some (X / Z, Y / Z ^ 2))

private theorem add_projective {x y X Y Z : GF2 m r} (hD : x * Z + X ≠ 0) (hZ : Z ≠ 0) :
    B.add (some (x, y)) (some (X / Z, Y / Z ^ 2)) =
      let A := y * (Z * Z) + Y; let D := x * Z + X; let C := Z * D
      let X₃ := A * A + A * C + (B.a * (C * C) + D * (D * C))
      some (X₃ / (C * C), (A * C * (x * (C * C) + X₃) + (y * (C * C) + X₃) * (C * C)) / (C * C) ^ 2) := by
  rw [add_of_ne (by grind)]
  have l : (y + Y / Z ^ 2) / (x + X / Z) = (y * (Z * Z) + Y) / (Z * (x * Z + X)) := by grind
  have s : X / Z = (x * Z + X) / Z + x := by grind
  simp only [Option.some.injEq, Prod.mk.injEq, l]
  rw [s]
  generalize x * Z + X = D at *
  generalize y * (Z * Z) + Y = A at *
  constructor <;> field_simp <;> grind

variable {B} [B.Smooth]

private theorem ladder_rep {f : ℕ → ℕ → ℕ} (mul : ∀ {u v} {u' v' : GF2 m r}, Has u u' → Has v v' → Has (f u v) (u' * v'))
    {a x y k : ℕ} {x' y' : GF2 m r} (ha : Has a B.a) (hx : Has x x') (hy : Has y y')
    {P : B.Point} (hP : P.1 = some (x', y')) (i X Y Z : ℕ) (h : Rep B ((k / 2 ^ i) • P) (X, Y, Z)) :
    Rep B (k • P) (ladder f a x y k i X Y Z) := by
  have xor := @Has.xor m r
  induction i generalizing X Y Z with
  | zero => simpa [ladder] using h
  | succ i ih =>
    obtain ⟨X', Y', Z', hX, hY, hZ, e⟩ := h
    have L := xor (mul hX hX) hY
    have C := mul hX hZ
    have X₃ := xor (mul L (xor L C)) (mul ha (mul C C))
    have d : Rep B ((k / 2 ^ (i + 1)) • P + (k / 2 ^ (i + 1)) • P) (_, _, _) :=
      ⟨_, _, _, X₃, xor (mul (mul (mul hX hX) (mul hX hX)) (mul C C)) (mul (mul (xor L C) C) X₃), mul C C, fun n => by
        have : X' ≠ 0 ∧ Z' ≠ 0 := by grind
        rw [Point.val_add, e this.2, add_self (by grind)]
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor <;> field_simp [this.1, this.2]⟩
    have step : k / 2 ^ i = k / 2 ^ (i + 1) + k / 2 ^ (i + 1) + (k.testBit i).toNat := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.toNat_testBit]; omega
    simp only [ladder, dbl, madd, seq_eq]
    cases hb : k.testBit i <;> simp only [cond] <;> refine ih _ _ _ ?_ <;> rw [step, hb, add_nsmul, add_nsmul]
    · rw [Bool.toNat_false, zero_nsmul, add_zero]; exact d
    · obtain ⟨X', Y', Z', hX, hY, hZ, e⟩ := d
      have A := xor (mul hy (mul hZ hZ)) hY
      have D := xor (mul hx hZ) hX
      have C := mul hZ D
      have X₃ := xor (xor (mul A A) (mul A C)) (xor (mul ha (mul C C)) (mul D (mul D C)))
      refine ⟨_, _, _, X₃, xor (mul (mul A C) (xor (mul hx (mul C C)) X₃)) (mul (xor (mul hy (mul C C)) X₃) (mul C C)),
        mul C C, fun n => ?_⟩
      have : x' * Z' + X' ≠ 0 ∧ Z' ≠ 0 := by simp only [ne_eq, mul_self_eq_zero, mul_eq_zero, not_or] at n; exact n.symm
      rw [Bool.toNat_true, one_nsmul, add_comm, Point.val_add, e this.2, hP, add_projective _ this.1 this.2]

omit [B.Smooth] in
variable (B) in
/-- Accepts only if `k P` is finite, and equal to `Q` if that is given. -/
def isMul (k : ℕ) (P : GF2 m r × GF2 m r) (Q : Option (GF2 m r × GF2 m r)) : Bool :=
  seq (mask m) fun M => seq (11 * m) fun w => seq (spread r.toNat m) fun r => seq (spread B.a.val m) fun a =>
  seq (spread P.1.val m) fun x => seq (spread P.2.val m) fun y => seq k fun k =>
  match ladder (Spaced.mul M w r) a x y k k.log2 x y 1 with
  | (X, Y, Z) => Nat.blt 0 k && !Nat.beq (Nat.land Z M) (Nat.land 0 M) && Q.all fun Q =>
    Nat.beq (Nat.land X M) (Nat.land (Spaced.mul M w r (spread Q.1.val m) Z) M) &&
    Nat.beq (Nat.land Y M) (Nat.land (Spaced.mul M w r (spread Q.2.val m) (Spaced.mul M w r Z Z)) M)

theorem isMul_sound (fits : Fits r) {k : ℕ} {P Q} (hP : B.OnCurve (some P)) (h : B.isMul k P Q) :
    k • (⟨some P, hP⟩ : B.Point) ≠ 0 ∧ ∀ R ∈ Q, (k • (⟨some P, hP⟩ : B.Point)).1 = some R := by
  simp only [isMul, seq_eq] at h
  have rep (hk : 0 < k) := ladder_rep (P := ⟨some P, hP⟩) (k := k) (Has.mul fits) (Holds.spread _) (Holds.spread _)
    (Holds.spread _) rfl k.log2 _ _ _ ⟨_, _, _, Holds.spread P.1, Holds.spread P.2, .one (GF2.pos r), fun _ => by
      rw [Nat.div_eq_of_lt_le (k := 1) (by simpa using Nat.log2_self_le hk.ne') (by
        have := @Nat.lt_log2_self k; rw [pow_succ] at this; omega)]; simp⟩
  generalize ladder .. = XYZ at h rep
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff] at h
  obtain ⟨⟨hk, hZ⟩, hQ⟩ := h
  obtain ⟨X, Y, Z, hX, hY, hZ', e⟩ := rep hk
  have n : Z ≠ 0 := mt (hZ'.eq_iff .zero).2 hZ
  refine ⟨fun z => by simpa [z] using (show _ = some _ from e n), fun R hR => ?_⟩
  subst hR
  simp only [Option.all_some, Bool.and_eq_true] at hQ
  have e₁ := (hX.eq_iff (Has.mul fits (Holds.spread R.1) hZ')).1 hQ.1
  have e₂ := (hY.eq_iff (Has.mul fits (Holds.spread R.2) (hZ'.mul fits hZ'))).1 hQ.2
  rw [e n, e₁, e₂]; congr 2 <;> field_simp

/-- The number of points, from a point `G` of prime order `n` and a point `T` of the twist that excludes every
multiple of `n` but `h n`. -/
theorem order_and_card (fits : Fits r) (odd : m % 2 = 1) {n h : ℕ} (hn : n.Prime) {G T} (hG : B.OnCurve (some G))
    (hT : B.twist.OnCurve (some T)) (order : B.isMul (n - 1) G (neg (some G)))
    (others : ∀ c ≤ (2 * 2 ^ m + 1) / n, c = 0 ∨ c = h ∨ B.twist.isMul (2 * 2 ^ m + 2 - c * n) T none) :
    addOrderOf (⟨some G, hG⟩ : B.Point) = n ∧ Nat.card B.Point = h * n := by
  have := Fact.mk hn
  have o : addOrderOf (⟨some G, hG⟩ : B.Point) = n := by
    refine addOrderOf_eq_prime ?_ fun e => by cases e
    rw [← Nat.sub_add_cancel hn.pos, succ_nsmul, add_eq_zero_iff_eq_neg]
    exact Subtype.ext ((isMul_sound fits hG order).2 _ rfl)
  obtain ⟨c, hc⟩ : n ∣ Nat.card B.Point := o ▸ addOrderOf_dvd_natCard (⟨some G, hG⟩ : B.Point)
  have sum := B.card_add_card_twist odd
  have : 0 < Nat.card B.Point := Nat.card_pos
  have : 0 < Nat.card B.twist.Point := Nat.card_pos
  rw [mul_comm] at hc
  rcases others c ((Nat.le_div_iff_mul_le hn.pos).2 (by omega)) with rfl | rfl | e
  · omega
  · exact ⟨o, hc⟩
  · exact absurd (by rw [show _ - _ = Nat.card B.twist.Point by omega, card_nsmul_eq_zero']) (isMul_sound fits hT e).1

end Standards.BinaryWeierstrass
