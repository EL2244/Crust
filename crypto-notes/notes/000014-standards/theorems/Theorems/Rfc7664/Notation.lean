import Mathlib.Data.Nat.Size
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Standards.Rfc7664.Lemmas
import Theorems.Field

/-! RFC 7664, 1.2.1 and 3.2.1: the notation, and the test for quadratic residues. -/
namespace Standards.Rfc7664

theorem len_eq (n : ℕ) : len n = n.size := by
  unfold len; split
  · simp [*]
  · exact le_antisymm (Nat.lt_size.2 (Nat.log2_self_le ‹_›)) (Nat.size_le.2 Nat.lt_log2_self)

theorem lsbBits_concat (a : Bits) (b : Bool) : lsbBits (a ++ [b]) = b := by
  cases b <;> simp [lsbBits, lsb, natOfBitsMsb, natOfBitsLsb]

theorem min_max_of_ne {a b : Bits} (h : a ≠ b) : min a b = a ⊓ b ∧ max a b = a ⊔ b := by
  rcases h.lt_or_gt with l | l <;> simp [min, max, h, l, l.le, l.not_gt]

theorem min_comm (a b : Bits) : min a b = min b a := by
  by_cases h : a = b
  · rw [h]
  · rw [(min_max_of_ne h).1, (min_max_of_ne (Ne.symm h)).1, inf_comm]

theorem max_comm (a b : Bits) : max a b = max b a := by
  by_cases h : a = b
  · rw [h]
  · rw [(min_max_of_ne h).2, (min_max_of_ne (Ne.symm h)).2, sup_comm]

variable {p : ℕ} [NeZero p] [hp : GF.OddPrime p]

theorem lgr_eq (a : ℕ) : lgr a p = legendreSym p a := by
  have := hp.two_lt
  have half : (p - 1) / 2 = p / 2 := by have := hp.prime.eq_two_or_odd; omega
  have one : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have e (n : ℕ) : powMod a (p / 2) p = n % p ↔ (legendreSym p a : ZMod p) = n := by
    rw [legendreSym.eq_pow, powMod_eq, ← ZMod.natCast_eq_natCast_iff']; simp
  have e0 := e 0; have e1 := e 1
  rw [Nat.zero_mod] at e0; rw [one] at e1
  have ne : (-1 : ZMod p) ≠ 1 := have := Fact.mk this; ZMod.neg_one_ne_one
  simp only [lgr, half, e0, e1]
  by_cases h : ((a : ℤ) : ZMod p) = 0
  · simp [(legendreSym.eq_zero_iff p a).2 h]
  · rcases legendreSym.eq_one_or_neg_one p h with h | h <;> simp [h, ne]

theorem lgr_eq_one_iff (x : GF p) : lgr x.val p = 1 ↔ x ≠ 0 ∧ IsSquare x := by
  have z : x = 0 ↔ ((x.val : ℤ) : ZMod p) = 0 := by
    rw [← GF.equivZMod.map_eq_zero_iff]; simp [GF.equivZMod, GF.toZMod]
  rw [lgr_eq]
  by_cases h : x = 0
  · rw [(legendreSym.eq_zero_iff p _).2 (z.1 h)]; simp [h]
  · rw [legendreSym.eq_one_iff p (mt z.2 h), and_iff_right h, Int.cast_natCast]
    exact ⟨fun s => by simpa using (show IsSquare (GF.equivZMod x) from s).map GF.equivZMod.symm, (·.map GF.equivZMod)⟩

omit hp in
theorem qr_spec {random i a} (h : qr p random i = some a) : lgr a p = 1 := by
  obtain ⟨n, e, -⟩ := (qr_eq_some ..).1 h
  simp only at e; split_ifs at e; cases e; assumption

omit hp in
theorem qnr_spec {random i a} (h : qnr p random i = some a) : lgr a p = -1 := by
  obtain ⟨n, e, -⟩ := (qnr_eq_some ..).1 h
  simp only at e; split_ifs at e; cases e; assumption

/-- The number of which `is_quadratic_residue` computes the Legendre symbol. -/
def blinded (val p qr qnr r : ℕ) : ℕ := val * r * r % p * (if lsb r then qr else qnr) % p

variable [NeZero (p - 1)] {val qr qnr : ℕ}

omit hp in
theorem is_quadratic_residue_blinded (random : ℕ) : let r := random % (p - 1) + 1
    is_quadratic_residue val p qr qnr random = (lgr (blinded val p qr qnr r) p = if lsb r then 1 else -1) := by
  simp only [is_quadratic_residue, blinded, ← Nat.cast_mul, val_mod_nat]; cases lsb _ <;> simp <;> split_ifs <;> simp [*]

omit [NeZero (p - 1)] in
private theorem symbol {r : ℕ} (h0 : 0 < r) (hr : r < p) :
    lgr (blinded val p qr qnr r) p = lgr val p * lgr (if lsb r then qr else qnr) p := by
  have m (a : ℕ) : legendreSym p (a % p : ℕ) = legendreSym p a := by push_cast; exact (legendreSym.mod p a).symm
  have : ((r : ℤ) : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using Nat.not_dvd_of_pos_of_lt h0 hr
  simp only [lgr_eq, blinded, m, Nat.cast_mul, legendreSym.mul]
  rw [mul_assoc _ _ (legendreSym p r), ← sq, legendreSym.sq_one p this, mul_one]

/-- The blinding does not change the answer. -/
theorem is_quadratic_residue_eq (hqr : lgr qr p = 1) (hqnr : lgr qnr p = -1) (random : ℕ) :
    is_quadratic_residue val p qr qnr random = (lgr val p = 1) := by
  have := hp.two_lt; have := Nat.mod_lt random (show 0 < p - 1 by omega)
  rw [is_quadratic_residue_blinded, symbol (by omega) (by omega)]
  cases lsb _ <;> simp [hqr, hqnr]

omit [NeZero (p - 1)] in
/-- The blinded value takes each number between 1 and `p - 1` for one `r`. -/
theorem blinded_bijOn (hval : lgr val p ≠ 0) (hqr : lgr qr p = 1) (hqnr : lgr qnr p = -1) :
    Set.BijOn (blinded val p qr qnr) (Set.Icc 1 (p - 1)) (Set.Icc 1 (p - 1)) := by
  have := hp.two_lt; have := hp.prime.eq_two_or_odd
  have zero (a : ℕ) : lgr a p = 0 ↔ (a : ZMod p) = 0 := by simp [lgr_eq, legendreSym.eq_zero_iff]
  have maps : Set.MapsTo (blinded val p qr qnr) (Set.Icc 1 (p - 1)) (Set.Icc 1 (p - 1)) := fun r ⟨h1, h2⟩ => by
    have : blinded val p qr qnr r ≠ 0 := fun e => by
      have := symbol (p := p) (val := val) (qr := qr) (qnr := qnr) h1 (by omega)
      rw [e, (zero 0).2 (by simp)] at this
      revert this; cases lsb r <;> simp [*, hval.symm]
    have : blinded val p qr qnr r < p := Nat.mod_lt _ (by omega)
    constructor <;> omega
  refine ((Set.finite_Icc ..).injOn_iff_bijOn_of_mapsTo maps).1 fun r ⟨h1, h2⟩ s ⟨h3, h4⟩ e => ?_
  have same : lsb r = lsb s := by
    have := congrArg (lgr · p) e
    simp only [symbol h1 (show r < p by omega), symbol h3 (show s < p by omega)] at this
    revert this; cases lsb r <;> cases lsb s <;> simp [*]
    all_goals omega
  have unit : ((if lsb s then qr else qnr : ℕ) : ZMod p) ≠ 0 := by rw [Ne, ← zero]; cases lsb s <;> simp [*]
  have := congrArg (Nat.cast : ℕ → ZMod p) e
  simp only [blinded, same, ZMod.natCast_mod, Nat.cast_mul, mul_left_inj' unit] at this
  rw [mul_assoc, mul_assoc, mul_right_inj' (mt (zero val).2 hval), mul_self_eq_mul_self_iff] at this
  rcases this with e | e
  · simpa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, show r < p by omega, show s < p by omega] using e
  · obtain ⟨k, hk⟩ : p ∣ r + s := by rw [← ZMod.natCast_eq_zero_iff]; simp [e]
    obtain rfl : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · simp only [Nat.mul_add] at hk; omega
    simp only [lsb, decide_eq_decide] at same; omega

end Standards.Rfc7664
