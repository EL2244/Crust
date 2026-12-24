import Standards.Field.Lemmas
import Theorems.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality

/-! `GF p` is Mathlib's `ZMod p`, and a field with the operations of `Standards.Field` if `p` is an odd prime. -/
namespace Standards

theorem natOfBytesLE_injective : ∀ {a b : Bytes}, a.length = b.length → natOfBytesLE a = natOfBytesLE b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, h, e => by
    change x.toNat + 256 * natOfBytesLE a = y.toNat + 256 * natOfBytesLE b at e
    have := x.isLt; have := y.isLt
    rw [natOfBytesLE_injective (a := a) (b := b) (by simpa using h) (by omega), 
      BitVec.eq_of_toNat_eq (x := x) (y := y) (by omega)]

namespace GF
variable {p : ℕ}

theorem natOfBytesLE_bytesLE (n : ℕ) (s : GF p) (h) : natOfBytesLE (s.bytesLE n h) = s.val :=
  Standards.natOfBytesLE_bytesLE _

theorem bytesLE_eq_iff {n : ℕ} {s : GF p} {h} {b : Bytes} :
    (s.bytesLE n h).toList = b ↔ b.length = n ∧ natOfBytesLE b = s.val :=
  ⟨by rintro rfl; exact ⟨by simp, natOfBytesLE_bytesLE ..⟩,
   fun e => natOfBytesLE_injective (by simp [e.1]) ((natOfBytesLE_bytesLE ..).trans e.2.symm)⟩


instance : Fintype (GF p) := inferInstanceAs (Fintype (Fin p))
theorem card : Fintype.card (GF p) = p := Fintype.card_fin p

def toZMod (x : GF p) : ZMod p := x.val
theorem toZMod_injective : Function.Injective (toZMod (p := p)) := fun x y h =>
  ext (by simpa [toZMod, ZMod.val_natCast, Nat.mod_eq_of_lt (val_lt _)] using congrArg ZMod.val h)
theorem toZMod_add (x y : GF p) : toZMod (x + y) = toZMod x + toZMod y := by simp [toZMod, val_add]
theorem toZMod_mul (x y : GF p) : toZMod (x * y) = toZMod x * toZMod y := by simp [toZMod, val_mul]
theorem toZMod_sub (x y : GF p) : toZMod (x - y) = toZMod x - toZMod y := by
  simp [toZMod, val_sub, y.val_lt.le, sub_eq_neg_add]

variable [NeZero p]

def ofZMod (x : ZMod p) : GF p := ofNat p x.val

@[simp] theorem toZMod_ofNat (n : ℕ) : toZMod (ofNat p n) = n := by simp [toZMod, val_ofNat]
@[simp] theorem toZMod_ofZMod (x : ZMod p) : toZMod (ofZMod x) = x := by simp [ofZMod]
theorem toZMod_pow (x : GF p) (k : ℕ) : toZMod (x ^ k) = toZMod x ^ k := by simp [toZMod, val_pow]
theorem toZMod_neg (x : GF p) : toZMod (-x) = -toZMod x := by simp [toZMod, val_neg, x.val_lt.le]

/-- The moduli for which the inverse of `Standards.Field` is the inverse. -/
class OddPrime (p : ℕ) : Prop where
  prime : p.Prime
  two_lt : 2 < p

instance [h : OddPrime p] : Fact p.Prime := ⟨h.prime⟩

variable [h : OddPrime p]

theorem toZMod_inv (x : GF p) : toZMod x⁻¹ = (toZMod x)⁻¹ := by
  have := h.two_lt
  rw [show x⁻¹ = x ^ (p - 2) from rfl, toZMod_pow]
  by_cases hx : toZMod x = 0
  · simp [hx, show p - 2 ≠ 0 by omega]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]

instance : NatCast (GF p) := ⟨ofNat p⟩
instance : IntCast (GF p) := ⟨fun n => ofZMod n⟩
instance : NNRatCast (GF p) := ⟨fun n => ofZMod n⟩
instance : RatCast (GF p) := ⟨fun n => ofZMod n⟩
instance : SMul ℕ (GF p) := ⟨fun n x => ofZMod (n • toZMod x)⟩
instance : SMul ℤ (GF p) := ⟨fun n x => ofZMod (n • toZMod x)⟩
instance : SMul ℚ≥0 (GF p) := ⟨fun n x => ofZMod (n • toZMod x)⟩
instance : SMul ℚ (GF p) := ⟨fun n x => ofZMod (n • toZMod x)⟩
instance : Pow (GF p) ℤ := ⟨fun x n => ofZMod (toZMod x ^ n)⟩

instance : Field (GF p) :=
  toZMod_injective.field toZMod (by exact_mod_cast toZMod_ofNat 0) (by exact_mod_cast toZMod_ofNat 1)
    toZMod_add toZMod_mul toZMod_neg toZMod_sub toZMod_inv
    (fun x y => by rw [show x / y = x * y⁻¹ from rfl, toZMod_mul, toZMod_inv, div_eq_mul_inv])
    (fun _ _ => toZMod_ofZMod _) (fun _ _ => toZMod_ofZMod _) (fun _ _ => toZMod_ofZMod _)
    (fun _ _ => toZMod_ofZMod _) toZMod_pow (fun _ _ => toZMod_ofZMod _) toZMod_ofNat
    (fun _ => toZMod_ofZMod _) (fun _ => toZMod_ofZMod _) (fun _ => toZMod_ofZMod _)

/-- `GF p` is `ZMod p`. -/
def equivZMod : GF p ≃+* ZMod p where
  toFun := toZMod
  invFun := ofZMod
  left_inv _ := toZMod_injective (toZMod_ofZMod _)
  right_inv := toZMod_ofZMod
  map_mul' := toZMod_mul
  map_add' := toZMod_add

instance : CharP (GF p) p := charP_of_injective_ringHom (f := (equivZMod (p := p)).symm.toRingHom) (RingEquiv.injective _) p

theorem two_ne_zero' : (2 : GF p) ≠ 0 := fun e => by
  have := h.two_lt
  have := congrArg val e
  rw [show (2 : GF p) = ofNat p 2 from rfl, show (0 : GF p) = ofNat p 0 from rfl, val_ofNat, val_ofNat,
    Nat.mod_eq_of_lt (by omega)] at this
  simp at this

/-- Euler's criterion. -/
theorem pow_half (x : GF p) (hx : x ≠ 0) :
    IsSquare x ∧ x ^ (p / 2) = 1 ∨ ¬IsSquare x ∧ x ^ (p / 2) = -1 := by
  have hc : ringChar (GF p) ≠ 2 := by rw [ringChar.eq (GF p) p]; exact h.two_lt.ne'
  have h1 := FiniteField.isSquare_iff hc hx
  have h2 := FiniteField.pow_dichotomy hc hx
  have : (-1 : GF p) ≠ 1 := fun e => two_ne_zero' (p := p) (by linear_combination -e)
  rw [card] at h1 h2
  grind

theorem not_isSquare {x : GF p} (hx : x ^ (p / 2) = -1) : ¬IsSquare x := by
  have := h.two_lt
  have : (-1 : GF p) ≠ 1 := fun e => two_ne_zero' (p := p) (by linear_combination -e)
  have := pow_half x (by rintro rfl; simp [show p / 2 ≠ 0 by omega] at hx)
  grind

theorem isSquare_mul {x y : GF p} (hx : ¬IsSquare x) (hy : ¬IsSquare y) : IsSquare (x * y) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have : (-1 : GF p) ≠ 1 := fun e => two_ne_zero' (p := p) (by linear_combination -e)
  have := pow_half x hx0; have := pow_half y hy0; have := pow_half _ (mul_ne_zero hx0 hy0)
  rw [mul_pow] at this
  grind


end GF

/-! ## Pratt's certificates of primality -/

/-- `a` has order `m` modulo `n`, if the factors `qs` of `m` are prime. -/
def hasOrder (n : ℕ) [NeZero n] (a m : ℕ) (qs : List ℕ) : Bool :=
  qs.prod = m ∧ GF.ofNat n a ^ m = 1 ∧ ∀ q ∈ qs, GF.ofNat n a ^ (m / q) ≠ 1

/-- Each step gives an element of order `n - 1` modulo `n`, and each factor is the subject of a later step. -/
def pratt : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (0, _) :: _ => false
  | (m + 1, a, qs) :: rest => 0 < m && hasOrder (m + 1) a m qs && qs.all (· ∈ rest.map (·.1)) && pratt rest

theorem orderOf_eq_of_hasOrder {n a m : ℕ} [NeZero n] {qs : List ℕ} (h : hasOrder n a m qs) (hq : ∀ q ∈ qs, q.Prime) :
    orderOf (a : ZMod n) = m := by
  simp only [hasOrder, decide_eq_true_eq] at h
  have key (k) : GF.ofNat n a ^ k = 1 ↔ (a : ZMod n) ^ k = 1 := by
    rw [← GF.toZMod_injective.eq_iff, GF.toZMod_pow, GF.toZMod_ofNat, show (1 : GF n) = .ofNat _ 1 from rfl,
      GF.toZMod_ofNat, Nat.cast_one]
  refine orderOf_eq_of_pow_and_pow_div_prime (h.1 ▸ List.prod_pos fun q e => (hq q e).pos) ((key _).1 h.2.1)
    fun q hp hd => mt (key _).2 (h.2.2 q ?_)
  obtain ⟨r, hr, hd⟩ := (Prime.dvd_prod_iff hp.prime).1 (h.1 ▸ hd)
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hq r hr)).1 hd]

theorem pratt_sound : ∀ {l : List (ℕ × ℕ × List ℕ)}, pratt l → ∀ n ∈ l.map (·.1), n.Prime
  | [], _ => by simp
  | (m + 1, a, qs) :: rest, h => by
    simp only [pratt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have ih := pratt_sound h3
    have e := orderOf_eq_of_hasOrder h1 fun q hq => ih q (h2 q hq)
    refine List.forall_mem_cons.2 ⟨lucas_primality (m + 1) a (orderOf_dvd_iff_pow_eq_one.1 e.dvd) fun q hq d => ?_, ih⟩
    exact pow_ne_one_of_lt_orderOf (Nat.div_pos (Nat.le_of_dvd h0 d) hq.pos).ne' 
      (by rw [e]; exact Nat.div_lt_self h0 hq.one_lt)

theorem isPrime_iff {p : ℕ} : IsPrime p ↔ p.Prime := Nat.prime_def_lt.symm

end Standards
