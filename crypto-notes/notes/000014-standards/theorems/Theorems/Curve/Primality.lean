import Theorems.Curve.Count
import Theorems.Field
import Mathlib.FieldTheory.Finite.Basic

/-!
Certificates of primality on elliptic curves, after Goldwasser, Kilian, Atkin and Morain. A step `(a, x, y, q)` for
`N` claims that `(x, y)` has order `q` on the curve `y² = x³ + a x + b` through it, modulo `N`. The usual proof bounds the
number of points modulo a prime factor `l ≤ √N` by Hasse's theorem. The bound `2 l + 1` is enough if `q > 2 √N + 1`, as
Théry and Hanrot observed (TPHOLs 2007).
-/
namespace Standards

/-- No number in `2 .. i + 1` divides `n`. -/
def noDivisorUpTo (n : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => !Nat.beq (n % (i + 2)) 0 && noDivisorUpTo n i

/-- Trial division by `2 .. r`, where `n < (r + 1)^2` and `r < n`. -/
def trialPrime (n r : Nat) : Bool :=
  Nat.blt 0 r && Nat.blt r n && Nat.blt n ((r + 1) * (r + 1)) && noDivisorUpTo n (r - 1)

/-- `q (x, y) = 0` and `2 y ≠ 0` modulo every prime factor of `N`. -/
def isOrder (N a x y q : Nat) : Bool :=
  Nat.blt y N && Nat.beq (Nat.gcd (2 * y) N) 1 && isMul N a (q - 1) x y x (N - y)

/-- One step: if `q` is prime then so is `N`. -/
def ecppStep (N a x y q : Nat) : Bool :=
  Nat.blt 1 N && Nat.blt (4 * N) ((q - 1) * (q - 1)) && isOrder N a x y q

/-- A chain of steps `(a, x, y, q)` from `N` down to a number below `(r + 1)^2`. -/
def ecpp (r : Nat) : Nat → List (Nat × Nat × Nat × Nat) → Bool
  | N, [] => trialPrime N r
  | N, (a, x, y, q) :: t => ecppStep N a x y q && ecpp r q t

theorem noDivisorUpTo_sound {n : ℕ} : ∀ {i : ℕ}, noDivisorUpTo n i = true →
    ∀ d, 2 ≤ d → d ≤ i + 1 → ¬d ∣ n
  | 0, _, d, h1, h2 => by omega
  | i + 1, h, d, h1, h2 => by
    simp only [noDivisorUpTo, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_or_ge d (i + 2) with h3 | h3
    · exact noDivisorUpTo_sound h.2 d h1 (by omega)
    · obtain rfl : d = i + 2 := by omega
      intro e
      rw [Nat.mod_eq_zero_of_dvd e] at h
      simp at h

theorem trialPrime_sound {n r : ℕ} (h : trialPrime n r = true) : n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun d hd hs => noDivisorUpTo_sound h3 d hd ?_⟩
  have := Nat.sqrt_lt.2 h2
  omega

/-- If `isOrder` accepts then, in any field in which `N` is zero, `(x, y)` is a point on the curve
with coefficient `a` through it, and `q` kills it. -/
theorem isOrder_sound {F : Type} [Field F] [DecidableEq F] {N a x y q : ℕ} (hN : (N : F) = 0)
    {a' b : F} (ha : (a : F) = a') (hb : (y : F) ^ 2 = (x : F) ^ 3 + a' * x + b)
    (h : isOrder N a x y q = true) :
    ∃ hP : (short a' b).Nonsingular (x : F) (y : F), q • (.some _ _ hP : Pt a' b) = 0 := by
  simp only [isOrder, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hy, hg⟩, hm⟩ := h
  have h2 := cast_ne_zero_of_gcd hN hg
  have hP := nonsingular_of_two_mul_ne_zero hb (by exact_mod_cast h2)
  refine ⟨hP, ?_⟩
  have hA : IsAff (.some _ _ hP : Pt a' b) (x : F) (y : F) := ⟨hP, rfl⟩
  have h1 := isMul_sound hN ha hA hm
  rw [Nat.cast_sub hy.le, hN, zero_sub] at h1
  have hq : q = q - 1 + 1 := by
    simp only [isMul, Bool.and_eq_true, Nat.blt_eq] at hm
    omega
  rw [hq, succ_nsmul, h1.point_eq hA.neg, neg_add_cancel]

theorem ecppStep_sound {N a x y q : ℕ} (h : ecppStep N a x y q = true) (hq : q.Prime) :
    N.Prime := by
  simp only [ecppStep, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h4⟩, ho⟩ := h
  by_contra hN
  have := Fact.mk (Nat.minFac_prime h1.ne')
  have hsq := Nat.minFac_sq_le_self (by omega) hN
  have h0 : (N : ZMod N.minFac) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.minFac_dvd N)
  obtain ⟨hP, hz⟩ := isOrder_sound h0 rfl
    (b := (y : ZMod N.minFac) ^ 2 - (x : ZMod N.minFac) ^ 3 - a * x) (by ring) ho
  have hd := prime_dvd_card hq (WeierstrassCurve.Affine.Point.some_ne_zero hP) hz
  have hle := (Nat.le_of_dvd Nat.card_pos hd).trans Pt.card_le
  rw [ZMod.card] at hle
  have : (q - 1) * (q - 1) ≤ (2 * N.minFac) * (2 * N.minFac) :=
    Nat.mul_self_le_mul_self (by omega)
  nlinarith

/-- A number whose certificate the checker `ecpp` accepts is prime. -/
theorem ecpp_sound {r : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ × ℕ)} {N : ℕ}, ecpp r N l = true → N.Prime
  | [], _, h => trialPrime_sound h
  | (_, _, _, _) :: _, _, h => by
    simp only [ecpp, Bool.and_eq_true] at h
    exact ecppStep_sound h.1 (ecpp_sound h.2)

/-! ## The same checks for curves over `GF p` -/

namespace Weierstrass
variable {p n : ℕ} [NeZero p] [GF.OddPrime p] {W : Weierstrass (GF p)} [W.Smooth] {x y : GF p}

private theorem isAff (h : W.OnCurve (some (x, y))) :
    IsAff (a := W.a) (b := W.b) (Point.equivAffine.symm ⟨_, h⟩) (x.val : GF p) (y.val : GF p) := by
  rw [show (x.val : GF p) = x from GF.ofNat_val x, show (y.val : GF p) = y from GF.ofNat_val y]
  obtain ⟨_ | ⟨x', y', h'⟩, e⟩ := (W.onCurve_iff _).1 h
  · cases e
  · obtain ⟨rfl, rfl⟩ : x' = x ∧ y' = y := by simpa [coords] using e
    exact ⟨h', Point.equivAffine.symm_apply_eq.2 (Subtype.ext e.symm)⟩

theorem addOrderOf_eq (h : W.OnCurve (some (x, y))) (hn : n.Prime) (c : isOrder p W.a.val x.val y.val n) :
    addOrderOf (⟨_, h⟩ : W.Point) = n := by
  have := Fact.mk hn
  obtain ⟨_, e⟩ := isOrder_sound (CharP.cast_eq_zero (GF p) p) (GF.ofNat_val W.a) (isAff h).eqn c
  rw [← Point.equivAffine.symm.addOrderOf_eq]
  obtain ⟨_, e'⟩ := isAff h
  exact addOrderOf_eq_prime (e' ▸ e) (isAff h).ne_zero

/-- A point of prime order `n` leaves `n` and `2 n` as the number of points, and a point of the twist excludes `2 n`. -/
theorem card_eq {G : W.Point} (hG : addOrderOf G = n) (h3 : 2 * p + 1 < 3 * n) (d x y : GF p) (hd : d ^ (p / 2) = -1)
    (h : (W.twist d).OnCurve (some (x, y))) (c : isMulFinite p (W.twist d).a.val (2 * p + 2 - 2 * n) x.val y.val) :
    Nat.card W.Point = n := by
  have hs := GF.not_isSquare hd
  have := W.smooth_twist (d := d) fun e => hs (e ▸ IsSquare.zero)
  have hT := isMulFinite_sound (CharP.cast_eq_zero (GF p) p) (GF.ofNat_val _) (isAff h) c
  obtain ⟨k, hk⟩ : n ∣ Nat.card W.Point := hG ▸ addOrderOf_dvd_natCard G
  have le := (Nat.card_congr (Point.ofAffine (W := W))).symm.trans_le Pt.card_le
  have sum := W.card_add_card_twist GF.two_ne_zero' hs
  have : 0 < Nat.card W.Point := Nat.card_pos
  rw [GF.card] at le sum
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by
    have : k < 3 := lt_of_mul_lt_mul_left (a := n) (by omega) (Nat.zero_le _)
    omega
  · omega
  · omega
  · refine absurd ?_ hT
    rw [show 2 * p + 2 - 2 * n = Nat.card (W.twist d).Point by omega,
      ← Nat.card_congr (Point.ofAffine (W := W.twist d))]
    exact card_nsmul_eq_zero'

end Weierstrass
end Standards
