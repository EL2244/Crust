import RangeAvoidance.Strings
import Shared.Complexity.PolyTime.Search.Field

/-!
# Arithmetic modulo a polynomial

The residues modulo a polynomial of degree `r` over `F₂` are written as strings of `r` coefficients. They are added and
multiplied in polynomial time, whether or not the polynomial is irreducible.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial

/-- The polynomials over `F₂`, modulo the monic polynomial of degree `r` with the lower coefficients `f`. -/
abbrev Residue {r : ℕ} (f : Str r) : Type := AdjoinRoot (monicWith f)

namespace Residue

variable {r : ℕ} (f : Str r)

/-- The residue of the variable. -/
abbrev root : Residue f := AdjoinRoot.root (monicWith f)

/-- Its powers below `r` are a basis. -/
def coordinates : Str r ≃ₗ[F2] Residue f := .ofBijective _ (ofCoordinates_bijective f)

/-- The residue with the coefficients `v`. -/
def ofBits (v : Str r) : Residue f := coordinates f v

theorem ofBits_eq_sum (v : Str r) : ofBits f v = ∑ i, v i • root f ^ i.val := rfl

instance : Fintype (Residue f) := .ofEquiv _ (coordinates f).toEquiv

theorem card : Fintype.card (Residue f) = 2 ^ r := (Fintype.card_congr (coordinates f).toEquiv).symm.trans (by simp)

variable {f}

/-- The coefficients of a residue. -/
def bits (x : Residue f) : Str r := (coordinates f).symm x

instance : Coded (Residue f) := .comap bits (coordinates f).symm.injective

@[simp] theorem ofBits_bits (x : Residue f) : ofBits f (bits x) = x := (coordinates f).apply_symm_apply x

@[simp] theorem bits_ofBits (v : Str r) : bits (ofBits f v) = v := (coordinates f).symm_apply_apply v

theorem bits_add (x y : Residue f) : bits (x + y) = bits x + bits y := (coordinates f).symm.map_add x y

theorem bits_mul (x y : Residue f) : bits (x * y) = mulCoordinates f (bits x) (bits y) := by
  have product : ofBits f (mulCoordinates f (bits x) (bits y)) = ofBits f (bits x) * ofBits f (bits y) :=
    ofCoordinates_mul (c := f) (θ := root f) (by simp) _ _
  rw [ofBits_bits, ofBits_bits] at product
  rw [← product, bits_ofBits]

/-- The powers of the root up to the degree of the polynomial. -/
theorem root_pow {k : ℕ} (hk : k ≤ r) : root f ^ k = ofBits f fun i => if k = r then f i else if i.val = k then 1 else 0 := by
  rw [ofBits_eq_sum]
  rcases hk.lt_or_eq with lt | rfl
  · rw [Finset.sum_eq_single ⟨k, lt⟩ (fun i _ ne => by simp [lt.ne, Fin.ext_iff.not.1 ne]) (by simp)]
    simp [lt.ne]
  · have zero : aeval (root f) (X ^ k + ∑ i, C (f i) * X ^ i.val) = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    rw [← sub_eq_zero, ZModModule.sub_eq_add, ← zero]
    simp only [ite_true, map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def]

end Residue

variable {α : Type} {e : α → Tree} {r k : α → ℕ} {f : ∀ a, Str (r a)}

@[ptime] theorem ptime_residue_bits {x : ∀ a, Residue (f a)} (hx : PTime e x) : PTime e fun a => Residue.bits (x a) := hx

@[ptime] theorem ptime_residue_ofBits {v : ∀ a, Str (r a)} (hv : PTime e v) : PTime e fun a => Residue.ofBits (f a) (v a) :=
  hv.congr (g := fun a => Residue.bits (Residue.ofBits (f a) (v a))) fun _ => Residue.bits_ofBits _

@[ptime] theorem bounded_residue (hf : PTime e f) : Bounded e fun a => Residue (f a) :=
  have hr : PTime e r := .of_listed_fin hf.listed
  Bounded.of_codes (by ptime : Bounded e fun a => Str (r a)) (fun _ => Residue.bits) fun _ _ => rfl

/-- An operation on residues is carried out on their coefficients. -/
theorem ptime_residue_op (g : ∀ a, Str (r a) → Str (r a) → Str (r a)) (op : ∀ a, Residue (f a) → Residue (f a) → Residue (f a))
    (hg : PTime (ext e fun a => Str (r a) × Str (r a)) fun p => g p.1 p.2.1 p.2.2)
    (same : ∀ a x y, (op a x y).bits = g a x.bits y.bits) :
    PTime (ext e fun a => Residue (f a) × Residue (f a)) fun p => op p.1 p.2.1 p.2.2 :=
  PTime.congr (g := fun p : Σ a, Residue (f a) × Residue (f a) => (op p.1 p.2.1 p.2.2).bits)
    (hg.pull (fun p : Σ a, Residue (f a) × Residue (f a) => ⟨p.1, p.2.1.bits, p.2.2.bits⟩) .self) fun _ => same ..

@[ptime] theorem padd_residue (hf : PTime e f) : PAdd e fun a => Residue (f a) :=
  have strings : PAdd e fun a => Str (r a) := .pi (.fin (.of_listed_fin hf.listed)) (.const F2)
  ⟨bounded_residue hf,
    PTime.congr (g := fun a => Residue.bits (0 : Residue (f a))) strings.zero fun a => (Residue.coordinates (f a)).symm.map_zero,
    ptime_residue_op (fun _ u v => u + v) (fun _ x y => x + y) strings.add fun _ => Residue.bits_add⟩

/-- Multiplication by the root shifts the coefficients, and a product is a sum of such shifts. -/
@[ptime] theorem pmul_residue (hf : PTime e f) : PMul e fun a => Residue (f a) := by
  have hr : PTime e r := .of_listed_fin hf.listed
  have product : PTime (ext e fun a => Str (r a) × Str (r a)) fun p => mulCoordinates (f p.1) p.2.1 p.2.2 := by
    polytime [PTime.neg']
  exact ⟨bounded_residue hf, PTime.congr (by ptime) fun a => (pow_zero _).symm.trans (Residue.root_pow (Nat.zero_le (r a))),
    ptime_residue_op (fun a => mulCoordinates (f a)) (fun _ x y => x * y) product fun _ => Residue.bits_mul⟩

theorem ptime_residue_root (hf : PTime e f) (pos : ∀ a, 0 < r a) : PTime e fun a => Residue.root (f a) :=
  have hr : PTime e r := .of_listed_fin hf.listed
  PTime.congr (by ptime) fun a => (pow_one _).symm.trans (Residue.root_pow (pos a))

/-! ## Repeated squaring -/

variable {M : α → Type} [∀ a, Coded (M a)] [∀ a, CommMonoid (M a)] {x : ∀ a, M a}

theorem ptime_pow_two_pow (hM : PMul e M) (hx : PTime e x) (hk : PTime e k) : PTime e fun a => x a ^ 2 ^ k a :=
  PTime.recurrence (σ := fun a i => x a ^ 2 ^ i) (f := fun _ _ y => y * y) hM.bounded
    (fun a i _ => by rw [← pow_add, Nat.two_pow_succ]) hk (by simpa using hx) (by ptime)

theorem ptime_pow_two_pow_sub_one (hM : PMul e M) (hx : PTime e x) (hk : PTime e k) :
    PTime e fun a => x a ^ (2 ^ k a - 1) :=
  PTime.recurrence (σ := fun a i => x a ^ (2 ^ i - 1)) (f := fun a _ y => y * y * x a) hM.bounded
    (fun a i _ => by rw [← pow_add, ← pow_succ]; have := Nat.two_pow_pos i; congr 1; omega) hk
    (by simpa using hM.one) (by ptime)

end RangeAvoidance
