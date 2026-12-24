import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Theorems.Rfc9380Second.Maps

/-! The two kinds of field that the suites use meet `Lawful`. -/
namespace Standards.Rfc9380Second
open Entries

/-- 2.1: entries that add and determine the element are the coordinates in a basis. -/
theorem exists_lawful {F : Type} [Field F] [Entries F] [GF.OddPrime (p F)] [Algebra (ZMod (p F)) F] (h : 3 < p F)
    (add : ∀ (x y : F) i, entry (x + y) i = entry x i + entry y i) (left : ∀ x : F, element (entry x) = x)
    (right : ∀ e i, entry (element e : F) i = e i) : ∃ β, Lawful (F := F) β :=
  let e : F ≃+ (Fin (m F) → ZMod (p F)) :=
    { toFun x i := (entry x i).toZMod
      invFun e := element fun i => .ofZMod (e i)
      left_inv x := by simpa only [show ∀ y, GF.ofZMod (GF.toZMod y) = y from GF.equivZMod.left_inv] using left x
      right_inv e := by ext; simp [right]
      map_add' x y := by ext; simp [add, GF.toZMod_add] }
  ⟨.ofEquivFun { e with map_smul' := ZMod.map_smul e }, h, fun _ _ => rfl, right⟩

variable {p : ℕ} [NeZero p] [GF.OddPrime p]

instance : Fact (Entries.p (GF p)).Prime := inferInstanceAs (Fact p.Prime)
instance : Algebra (ZMod (Entries.p (GF p))) (GF p) := ZMod.algebra (GF p) p

theorem lawful_prime (h : 3 < p) : ∃ β, Lawful (F := GF p) β :=
  have : GF.OddPrime (Entries.p (GF p)) := ‹_›
  exists_lawful h (fun _ _ _ => rfl) (fun _ => rfl) fun _ (i : Fin 1) => by fin_cases i; rfl

omit [GF.OddPrime p] in
private theorem even_zero : (0 : GF p).val % 2 = 0 := by simp [show (0 : GF p).val = 0 from GF.val_ofNat 0]

omit [GF.OddPrime p] in
/-- 4.1. -/
theorem sgn0Prime_eq (x : GF p) : sgn0Prime x = sgn0 x := by
  by_cases h : x = 0 <;> simp [sgn0, sgn0Prime, entry, m, h, even_zero, List.finRange_succ]

namespace Quadratic
variable {n : GF p}

omit [GF.OddPrime p] in
/-- 4.1. -/
theorem sgn0Quadratic_eq (x : Quadratic n) : sgn0Quadratic x = sgn0 x := by
  by_cases h : x.a = 0 <;> by_cases h' : x.b = 0 <;>
    simp [sgn0, sgn0Quadratic, sgn0Prime, entry, m, h, h', even_zero, List.finRange_succ]

/-- 2.1: `Quadratic n` is Mathlib's `GF(p)[X] / (X^2 - n)`. -/
def equiv : Quadratic n ≃ QuadraticAlgebra (GF p) n 0 := ⟨fun x => ⟨x.a, x.b⟩, fun x => ⟨x.re, x.im⟩, fun _ => rfl, fun _ => rfl⟩

section
omit [GF.OddPrime p]
omit [NeZero p] in
theorem add_def (x y : Quadratic n) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem neg_def (x : Quadratic n) : -x = ⟨-x.a, -x.b⟩ := rfl
omit [NeZero p] in
theorem mul_def (x y : Quadratic n) : x * y = ⟨x.a * y.a + n * x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl
theorem inv_def (x : Quadratic n) : x⁻¹ = ⟨x.a * x.norm⁻¹, -x.b * x.norm⁻¹⟩ := rfl
end

variable [Fact (¬IsSquare n)]

instance : NatCast (Quadratic n) := ⟨fun k => ⟨.ofNat p k, 0⟩⟩
instance : IntCast (Quadratic n) := ⟨fun k => equiv.symm k⟩
instance : NNRatCast (Quadratic n) := ⟨fun k => equiv.symm k⟩
instance : RatCast (Quadratic n) := ⟨fun k => equiv.symm k⟩
instance : SMul ℕ (Quadratic n) := ⟨fun k x => equiv.symm (k • equiv x)⟩
instance : SMul ℤ (Quadratic n) := ⟨fun k x => equiv.symm (k • equiv x)⟩
instance : SMul ℚ≥0 (Quadratic n) := ⟨fun k x => equiv.symm (k • equiv x)⟩
instance : SMul ℚ (Quadratic n) := ⟨fun k x => equiv.symm (k • equiv x)⟩
instance : Pow (Quadratic n) ℤ := ⟨fun x k => equiv.symm (equiv x ^ k)⟩

instance : Field (Quadratic n) :=
  have mul (x y : Quadratic n) : equiv (x * y) = equiv x * equiv y := by
    ext <;> simp [equiv, mul_def]
  have inv (x : Quadratic n) : equiv x⁻¹ = (equiv x)⁻¹ := by
    ext <;> simp [equiv, inv_def, norm, QuadraticAlgebra.norm_def, sq, mul_comm, mul_left_comm]
  equiv.injective.field equiv rfl rfl (fun _ _ => rfl) mul (fun _ => rfl) (fun _ _ => rfl) inv
    (fun x y => by rw [show x / y = x * y⁻¹ from rfl, mul, inv, div_eq_mul_inv])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x => iterate_induction (fun k y => equiv y = equiv x ^ k) rfl (pow_one _).symm
      fun _ _ _ _ a b => by rw [mul, a, b, pow_add])
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

instance : CharP (Quadratic n) p where
  cast_eq_zero_iff k := .trans ⟨congrArg a, congrArg (mk · 0)⟩ (CharP.cast_eq_zero_iff (GF p) p k)

instance : Fact (Entries.p (Quadratic n)).Prime := inferInstanceAs (Fact p.Prime)
instance : Algebra (ZMod (Entries.p (Quadratic n))) (Quadratic n) := ZMod.algebra (Quadratic n) p

theorem lawful (h : 3 < p) : ∃ β, Lawful (F := Quadratic n) β :=
  have : GF.OddPrime (Entries.p (Quadratic n)) := ‹_›
  exists_lawful h (fun _ _ i => by simp only [entry]; split <;> rfl) (fun _ => rfl)
    fun _ (i : Fin 2) => by fin_cases i <;> rfl

/-- 2.1: the prime field in its extension. -/
def const : GF p →+* Quadratic n where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := by simp [mul_def]
  map_add' _ _ := by simp [add_def]

/-- G.3: the Frobenius map is conjugation. -/
theorem pow_p (x : Quadratic n) : x ^ p = ⟨x.a, -x.b⟩ := by
  have hn : ¬IsSquare n := Fact.out
  have fix (a : GF p) : (const a : Quadratic n) ^ p = const a := by
    rw [← map_pow]; exact congrArg const (by simpa [GF.card] using FiniteField.pow_card a)
  have odd : p = 2 * (p / 2) + 1 := by
    have := GF.OddPrime.two_lt (p := p); have := (Fact.out : p.Prime).eq_two_or_odd; omega
  have hI : (I : Quadratic n) ^ p = -I := by
    have : (I : Quadratic n) ^ 2 = const n := by simp [sq, mul_def, I, const]
    have e := (GF.pow_half n (by rintro rfl; simp at hn)).resolve_left (hn ·.1)
    rw [congrArg ((I : Quadratic n) ^ ·) odd, pow_succ, pow_mul, this, ← map_pow, e.2]; simp
  have (a b : GF p) : (mk a b : Quadratic n) = const a + const b * I := by simp [const, add_def, mul_def, I]
  rw [this, congrArg (· ^ p) (this x.a x.b), add_pow_char, mul_pow, fix, fix, hI]; simp

/-- I.5. -/
theorem isSquareQuadratic_eq (h : 3 < p) (x : Quadratic n) : isSquareQuadratic x = isSquare x := by
  have e : (q (Quadratic n) - 1) / 2 = (p + 1) * (p / 2) ∧ (p - 1) / 2 = p / 2 := by
    obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by have := (Fact.out : p.Prime).eq_two_or_odd; omega⟩
    have : p ^ 2 = 2 * ((p + 1) * k) + 1 := by rw [hk]; ring
    change (p ^ 2 - 1) / 2 = _ ∧ _
    rw [this, show p / 2 = k by omega]; omega
  have norm : x ^ (p + 1) = const x.norm := by rw [pow_succ, pow_p]; simp [mul_def, const, norm]; constructor <;> ring
  have : (-1 : GF p) ≠ 1 := fun e => GF.two_ne_zero' (p := p) (by linear_combination -e)
  simp only [isSquareQuadratic, isSquare, e, pow_mul, norm, ← map_pow, map_eq_zero, map_eq_one_iff _ (RingHom.injective (const (n := n)))]
  rcases eq_or_ne x.norm 0 with z | z
  · simp [z, show p / 2 ≠ 0 by omega]
  · have := GF.pow_half _ z; grind

end Quadratic
end Standards.Rfc9380Second
