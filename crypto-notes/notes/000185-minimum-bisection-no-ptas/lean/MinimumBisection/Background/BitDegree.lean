import MinimumBisection.Background.Characters
import Shared.Algebra.MvPolynomial.FiniteField

/-!
# Degree over F₂

A map between vector spaces over F₂ has degree at most `d` if every bit of its value is a polynomial of degree at most
`d` in the bits of its argument. To avoid choosing coordinates, we count every linear form as a bit.
-/

noncomputable section

namespace MinimumBisection

open Finset

variable {A B C F ι : Type} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
  [AddCommGroup C] [Module (ZMod 2) C] {d e : ℕ}

/-- Every bit of `f a` is a polynomial of degree at most `d` in the bits of `a`. -/
def BitDegreeLE (f : A → B) (d : ℕ) : Prop :=
  ∀ φ : Form B, HasDegreeLEIn (fun a (ψ : Form A) => ψ a) (fun a => φ (f a)) d

theorem bitDegreeLE_iff {f : A → ZMod 2} : BitDegreeLE f d ↔ HasDegreeLEIn (fun a (ψ : Form A) => ψ a) f d := by
  refine ⟨fun h => h .id, fun h φ => (h.mul_const (φ 1)).congr fun a => ?_⟩
  rcases Complexity.F2.eq_zero_or_one (f a) with h | h <;> simp [h]

namespace BitDegreeLE

theorem congr {f g : A → B} (h : BitDegreeLE f d) (eq : ∀ a, f a = g a) : BitDegreeLE g d := funext eq ▸ h

theorem mono {f : A → B} (h : BitDegreeLE f d) (le : d ≤ e) : BitDegreeLE f e := fun φ => (h φ).mono le

theorem const (b : B) : BitDegreeLE (fun _ : A => b) d := fun _ => .const _

theorem linear (f : A →ₗ[ZMod 2] B) : BitDegreeLE f 1 := fun φ => .coord (v := fun a (ψ : Form A) => ψ a) (φ ∘ₗ f)

theorem add {f g : A → B} (hf : BitDegreeLE f d) (hg : BitDegreeLE g d) : BitDegreeLE (fun a => f a + g a) d :=
  fun φ => ((hf φ).add (hg φ)).congr fun _ => (map_add ..).symm

theorem sum {s : Finset ι} {f : ι → A → B} (h : ∀ i ∈ s, BitDegreeLE (f i) d) :
    BitDegreeLE (fun a => ∑ i ∈ s, f i a) d :=
  fun φ => (HasDegreeLEIn.sum fun i hi => h i hi φ).congr fun _ => (map_sum ..).symm

theorem comp {g : B → C} {f : A → B} (hg : BitDegreeLE g d) (hf : BitDegreeLE f e) :
    BitDegreeLE (fun a => g (f a)) (d * e) :=
  fun φ => (hg φ).comp hf

theorem map {f : A → B} (h : BitDegreeLE f d) (g : B →ₗ[ZMod 2] C) : BitDegreeLE (fun a => g (f a)) d :=
  fun φ => h (φ ∘ₗ g)

/-- A polynomial sums to zero over a cube whose dimension exceeds its degree. -/
theorem sum_eq_zero {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (h : BitDegreeLE f d) (lt : d < n) : ∑ ν, f ν = 0 := by
  have low : HasDegreeLE f d := (bitDegreeLE_iff.1 h).comp_affine (g := fun ν => ν) fun ψ => ψ.hasDegreeLE
  exact low.sum_eq_zero (by simpa using lt)

variable [CommRing F] [Finite F] [Algebra (ZMod 2) F]

/-- Degrees add under multiplication, because every bit of a product is a bilinear form in the factors. -/
theorem mul {f g : A → F} (hf : BitDegreeLE f d) (hg : BitDegreeLE g e) : BitDegreeLE (fun a => f a * g a) (d + e) := by
  intro φ
  let b := Module.finBasis (ZMod 2) F
  refine (HasDegreeLEIn.sum (I := univ) fun i _ =>
    (hf (b.coord i)).mul (hg (φ ∘ₗ .mulLeft _ (b i)))).congr fun a => ?_
  conv_rhs => beta_reduce; rw [← b.sum_repr (f a), sum_mul, map_sum]
  simp

theorem prod {s : Finset ι} {f : ι → A → F} (h : ∀ i, BitDegreeLE (f i) 1) :
    BitDegreeLE (fun a => ∏ i ∈ s, f i a) #s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 1
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    exact (ih.mul (h i)).congr fun a => by rw [prod_insert hi, mul_comm]

/-- The degree over F₂ is at most the degree over the larger field. -/
theorem of_hasDegreeLE {Q : (ι → F) → F} (h : HasDegreeLE Q d) : BitDegreeLE Q d := by
  induction h using HasDegreeLEIn.induction with
  | const a d => exact const a
  | add f g d _ _ hf hg => exact hf.add hg
  | mul_coord f d i _ hf => exact hf.mul (linear (.proj (φ := fun _ => F) i))

/-- It can be much smaller. Squaring is linear, and every exponent up to 10 is a sum of at most three powers of two. -/
theorem pow_le_ten [CharP F 2] (hd : d ≤ 10) : BitDegreeLE (fun t : F => t ^ d) 3 := by
  have binary : ∀ d ≤ 10, #{e ∈ range 4 | Nat.testBit d e} ≤ 3 ∧ ∑ e ∈ range 4 with Nat.testBit d e, 2 ^ e = d := by
    decide
  have squares (e : ℕ) := linear ((iterateFrobenius F 2 e).toAddMonoidHom.toZModLinearMap 2)
  refine ((prod squares).mono (binary d hd).1).congr fun t => ?_
  conv_rhs => rw [← (binary d hd).2, ← prod_pow_eq_pow_sum]
  rfl

end BitDegreeLE

end MinimumBisection
