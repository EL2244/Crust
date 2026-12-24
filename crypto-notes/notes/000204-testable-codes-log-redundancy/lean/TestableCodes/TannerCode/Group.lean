import Tanner.Twists.Cosets
import Tanner.Twists.LocalCodes
import Tanner.Twists.Order

/-!
# The group (Section 3.1)

The coordinates of a label are the elements of a finite `2`-group `G` of periodic triangular matrices. It is generated
by three copies `Uᵢ` of the additive group of the alphabet, any two of which generate a Heisenberg group `Hₖ`.

The group comes from note 000203 on Tanner codes. The files of this folder restate what we use from that note.
-/

noncomputable section

namespace TestableCodes
open Tanner

/-! ## The alphabet -/

/-- The **alphabet** of the labels is a field with `q = 2 ^ e` elements, where `e ≥ 86`. -/
class Alphabet (F : Type) [Field F] [Fintype F] where
  /-- The number `e` of bits in a symbol. -/
  bits : ℕ
  card_eq : Fintype.card F = 2 ^ bits
  le_bits : 86 ≤ bits

export Alphabet (bits)

namespace Alphabet
variable (F : Type) [Field F] [Fintype F] [Alphabet F]

instance : NeZero (bits F) := ⟨by have := le_bits (F := F); omega⟩

instance (priority := mid) charP : CharP F 2 := charP_of_card_eq_prime_pow card_eq

instance (priority := low) algebra : Algebra (ZMod 2) F := ZMod.algebra F 2

theorem two_pow_le_card {k : ℕ} (hk : k ≤ 86) : 2 ^ k ≤ Fintype.card F :=
  card_eq (F := F) ▸ Nat.pow_le_pow_right Nat.two_pos (hk.trans le_bits)

theorem finrank_eq : Module.finrank (ZMod 2) F = bits F :=
  Nat.pow_right_injective le_rfl ((FiniteField.pow_finrank_eq_card 2 F).trans card_eq)

end Alphabet

/-! ## The group and its subgroups -/

/-- **The group `G`** (Definition 3.1), in which the entries of height greater than `3 ν` are discarded. -/
def G (F : Type) [Field F] (ν : ℕ) : Type := Twists.group F (3 * ν)

variable {F : Type} [Field F] {ν : ℕ}

instance : Group (G F ν) := inferInstanceAs (Group (Twists.group F (3 * ν)))

instance [Finite F] : Fintype (G F ν) := inferInstanceAs (Fintype (Twists.group F (3 * ν)))

/-- An element of `G` as a periodic matrix. -/
def mat : G F ν →* Twists.Periodic F (3 * ν) := Twists.mat

/-- The **step** of length `x` in the direction `i`, which is the element `1 + x E_{i-1, i}` of `Uᵢ`. -/
def u (i : ZMod 3) (x : F) : G F ν := Twists.u (3 * ν) i x

/-- The element of `Hₖ` with the coordinates `x`. -/
def heis (k : ZMod 3) (x : Fin 3 → F) : G F ν := Twists.heis (3 * ν) k x

theorem mat_injective : Function.Injective (mat : G F ν → _) := Twists.mat_injective

theorem mat_u (i : ZMod 3) (x : F) : mat (u i x : G F ν) = 1 + .single _ (i - 1) 1 x := Twists.mat_u i x

theorem mat_heis (k : ZMod 3) (x : Fin 3 → F) :
    mat (heis k x : G F ν) = 1 + .single _ k 1 (x 0) + .single _ (k + 1) 1 (x 1) + .single _ k 2 (x 2) :=
  Twists.mat_heis k x

@[simp] theorem u_zero (i : ZMod 3) : (u i 0 : G F ν) = 1 := Twists.u_zero i

theorem u_add (i : ZMod 3) (x y : F) : (u i (x + y) : G F ν) = u i x * u i y := Twists.u_add i x y

theorem u_neg (i : ZMod 3) (x : F) : (u i (-x) : G F ν) = (u i x)⁻¹ := Twists.u_neg i x

/-- In the coordinates on `Hₖ`, multiplication by a fixed element is an affine map. -/
theorem heis_mul (k : ZMod 3) (x y : Fin 3 → F) :
    (heis k x * heis k y : G F ν) = heis k ![x 0 + y 0, x 1 + y 1, x 2 + y 2 + x 0 * y 1] :=
  Twists.heis_mul k x y

theorem u_add_one (k : ZMod 3) (x : F) : (u (k + 1) x : G F ν) = heis k ![x, 0, 0] := Twists.u_add_one k x

theorem u_add_two (k : ZMod 3) (x : F) : (u (k + 2) x : G F ν) = heis k ![0, x, 0] := Twists.u_add_two k x

@[simp] theorem heis_zero (k : ZMod 3) : (heis k 0 : G F ν) = 1 := by
  rw [← u_zero (k + 1), u_add_one]
  exact congrArg _ (by ext i; fin_cases i <;> rfl)

theorem heis_inv (k : ZMod 3) (x : Fin 3 → F) : (heis k x : G F ν)⁻¹ = heis k ![-x 0, -x 1, x 0 * x 1 - x 2] :=
  inv_eq_of_mul_eq_one_right (by simp [heis_mul, ← u_add_one])

/-- `Hₖ` contains the two lines `Uᵢ` with `i ≠ k`. -/
theorem exists_u_eq_heis {i k : ZMod 3} (ne : i ≠ k) : ∃ v : Fin 3 → F, ∀ x, (u i x : G F ν) = heis k (x • v) := by
  obtain rfl | rfl := Twists.ne_iff_succ_or_succ_succ.1 ne
  · exact ⟨![1, 0, 0], fun x => by simp [u_add_one]⟩
  · exact ⟨![0, 1, 0], fun x => by simp [u_add_two]⟩

theorem heis_injective [NeZero ν] (k : ZMod 3) : Function.Injective (heis k : _ → G F ν) := fun x y same => by
  have eta (x : Fin 3 → F) : ![x 0, x 1, x 2] = x := FinVec.etaExpand_eq x
  have := Twists.ofEdge_injective (F := F) (m := 3 * ν) (g := 1) (k := k) (by have := NeZero.pos ν; omega)
    (a₁ := (x 0, x 1, x 2)) (a₂ := (y 0, y 1, y 2)) (by simp only [Twists.ofEdge, eta]; exact congrArg _ same)
  rw [← eta x, ← eta y]
  exact congrArg (fun e : F × F × F => ![e.1, e.2.1, e.2.2]) this

/-- Every element of `G` is reached from `1` by steps on the right. -/
@[elab_as_elim]
theorem G.induction {P : G F ν → Prop} (one : P 1) (step : ∀ g i x, P g → P (g * u i x)) (g : G F ν) : P g :=
  Twists.group_induction (P := P) one step g

/-- **Lemma 3.2: the order** of `G` is `q ^ (8 ν)`. -/
theorem G.card_eq [Fintype F] : Fintype.card (G F ν) = Fintype.card F ^ (8 * ν) := Twists.card_group ν

theorem G.isPGroup [Fintype F] [Alphabet F] : IsPGroup 2 (G F ν) :=
  .of_card (n := bits F * (8 * ν)) (by rw [Nat.card_eq_fintype_card, G.card_eq, Alphabet.card_eq, ← pow_mul])

end TestableCodes
