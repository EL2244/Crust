import TestableCodes.Central.Elementary
import TestableCodes.Central.Roots

/-!
# A bracket sees only the opposite entry (Appendix B, Step 1)

A commutator in a central extension depends only on the images of its two arguments in `G`. So an invariant functional
of degree `m` on the extension gives a function `β` on `G × G`. We call it a bracket, and compute with it in `G` alone.

By Lemma B.1, the bracket of an elementary matrix with any element depends only on the opposite entry of that element.
So the brackets with the steps vanish unless `3` divides `m`, and are then the values of three additive maps
`B₀, B₁, B₂`.
-/

noncomputable section

namespace TestableCodes.Central
open scoped commutatorElement

variable {F : Type} [Field F] {ν i j m : ℕ} {a b : ZMod 3} {g : G F ν} {β : G F ν → G F ν → ZMod 2}

/-- The rules of a **bracket** of degree `m`. Think of `β g h` as the value of an invariant functional of degree `m` on
the commutator of two lifts of `g` and `h`. That value has a meaning if `g` and `h` commute modulo `Gₘ`. -/
structure IsBracket (m : ℕ) (β : G F ν → G F ν → ZMod 2) : Prop where
  symm : ∀ {g h : G F ν}, ⁅g, h⁆ ∈ series _ m → β g h = β h g
  mul_left : ∀ {g g' h : G F ν}, ⁅g, h⁆ ∈ series _ m → ⁅g', h⁆ ∈ series _ m → β (g * g') h = β g h + β g' h
  mul_right : ∀ {g h h' : G F ν}, ⁅g, h⁆ ∈ series _ m → ⁅g, h'⁆ ∈ series _ m → β g (h * h') = β g h + β g h'
  deeper : ∀ {i j g h}, g ∈ series _ i → h ∈ series _ j → m < i + j → β g h = 0
  jacobi : ∀ {i j l} {g h k : G F ν}, g ∈ series _ i → h ∈ series _ j → k ∈ series _ l → i + j + l = m →
    β ⁅g, h⁆ k = β g ⁅h, k⁆ + β h ⁅k, g⁆
  invariant : ∀ (τ : Torus F) g h, β (τ • g) (τ • h) = β g h

/-- The **basic bracket** `Bᵢ (c) = [E_{i-1, i}, c E_{i, i-1+m}]`, where `i = a + 1`. -/
def basic (β : G F ν → G F ν → ZMod 2) (m : ℕ) (a : ZMod 3) (c : F) : ZMod 2 :=
  β (elem ν a 1 1) (elem ν (a + 1) (m - 1) c)

namespace IsBracket
variable (hβ : IsBracket m β)
include hβ

/-! ## Two elementary matrices -/

/-- On two families of elementary matrices, a bracket is a pairing as in Lemma B.1. -/
theorem isPairing (sum : m ≤ i + j) (a b : ZMod 3) :
    IsPairing a (a + i) b (b + j) fun x y => β (elem ν a i x) (elem ν b j y) := by
  have commute (x y : F) := commutator_mem_series (elem_mem (ν := ν) a i x) (elem_mem b j y) sum
  refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun τ x y => ?_⟩
  · rw [elem_add, hβ.mul_left (commute x y) (commute x' y)]
  · rw [elem_add, hβ.mul_right (commute x y) (commute x y')]
  · rw [← smul_elem, ← smul_elem, hβ.invariant]

theorem basic_add (a : ZMod 3) (x y : F) : basic β m a (x + y) = basic β m a x + basic β m a y :=
  (hβ.isPairing (i := 1) (j := m - 1) (by omega) a (a + 1)).add_right 1 x y

theorem basic_zero (a : ZMod 3) : basic β m a 0 = 0 := by simpa using hβ.basic_add a 0 0

/-- The bracket of a step with the opposite matrix depends only on the product of the two entries. -/
theorem step_eq_basic (three : 3 ∣ m) (sum : 1 + j = m) (x y : F) :
    β (elem ν a 1 x) (elem ν (a + 1) j y) = basic β m a (x * y) := by
  have pairing := hβ.isPairing sum.ge a (a + (1 : ℕ))
  rw [add_add_natCast_eq_self.2 (sum ▸ three)] at pairing
  rw [basic, show m - 1 = j by omega]
  simpa only [Nat.cast_one] using pairing.balanced (row_ne_column (by omega)) x y

variable [Fintype F] [Alphabet F]

/-- Elementary matrices that are not opposite have the bracket zero. -/
theorem eq_zero_of_unopposed (hi : ¬3 ∣ i) (sum : i + j = m) (unopposed : ¬(b = a + i ∧ 3 ∣ m)) (x y : F) :
    β (elem ν a i x) (elem ν b j y) = 0 := by
  refine (hβ.isPairing sum.ge a b).eq_zero (row_ne_column hi) ?_ x y
  rintro ⟨rfl, back⟩
  exact unopposed ⟨rfl, sum ▸ add_add_natCast_eq_self.1 back⟩

/-! ## An elementary matrix and any element -/

section
variable (hi : ¬3 ∣ i) (sum : i + j = m)
include hi sum

/-- The bracket with a diagonal element is zero. For the torus scales the elementary matrix, and changes the diagonal
element only by a factor that is too deep to matter. -/
theorem eq_zero_of_diagonal (diagonal : DiagonalBelow (j + 1) g) (commute : ∀ x : F, ⁅elem ν a i x, g⁆ ∈ series _ m)
    (x : F) : β (elem ν a i x) g = 0 := by
  refine eq_zero_of_scaling (f := fun x => β (elem ν a i x) g) (fun x y => ?_) (fun c hc x => ?_) x
  · rw [elem_add, hβ.mul_left (commute x) (commute y)]
  obtain ⟨τ, rfl⟩ := exists_root_eq (row_ne_column (a := a) hi) hc
  have deep : g⁻¹ * τ • g ∈ series _ (j + 1) := diagonal.inv_mul_smul_mem τ
  calc β (elem ν a i (root a (a + i) τ * x)) g
    _ = β (elem ν a i (root a (a + i) τ * x)) (g * (g⁻¹ * τ • g)) := by
      rw [hβ.mul_right (commute _) (commutator_mem_series (elem_mem a i _) deep),
        hβ.deeper (elem_mem a i _) deep (by omega), add_zero]
    _ = β (elem ν a i x) g := by rw [mul_inv_cancel_left, ← smul_elem, hβ.invariant]

/-- **A bracket with an elementary matrix sees only the opposite entry.** The element `g` may have diagonal entries of
smaller height, as long as it commutes with the elementary matrices modulo `Gₘ`. -/
theorem eq_opposite_entry (le : j ≤ 3 * ν) (column : a + i = b) (diagonal : DiagonalBelow j g)
    (commute : ∀ x : F, ⁅elem ν a i x, g⁆ ∈ series _ m) (x : F) :
    β (elem ν a i x) g = β (elem ν a i x) (elem ν b j (part j g b)) := by
  -- Three elementary matrices clear the entries of height j, and what is left has the bracket zero.
  let e (r : ZMod 3) := elem ν r j (part j g r)
  have one (x : F) (r : ZMod 3) : ⁅elem ν a i x, e r⁆ ∈ series _ m :=
    commutator_mem_series (elem_mem a i x) (elem_mem r j _)
  have two (x : F) := commutator_mul_mem_series (one x 2) (commute x)
  have three (x : F) := commutator_mul_mem_series (one x 1) (two x)
  have cleared : β (elem ν a i x) (e 0 * (e 1 * (e 2 * g))) = 0 :=
    hβ.eq_zero_of_diagonal hi sum (diagonal.clear le) (fun x => commutator_mul_mem_series (one x 0) (three x)) x
  rw [hβ.mul_right (one x 0) (three x), hβ.mul_right (one x 1) (two x), hβ.mul_right (one x 2) (commute x),
    ← add_assoc, ← add_assoc, CharTwo.add_eq_zero] at cleared
  calc β (elem ν a i x) g
    _ = ∑ r, β (elem ν a i x) (e r) := by rw [sum_rows, cleared]
    -- Only one of the three is opposite.
    _ = β (elem ν a i x) (e b) := Fintype.sum_eq_single b fun r ne =>
      hβ.eq_zero_of_unopposed hi sum (fun opposite => ne (opposite.1.trans column)) _ _

theorem eq_opposite_entry_of_mem (le : j ≤ 3 * ν) (column : a + i = b) (hg : g ∈ series _ j) (x : F) :
    β (elem ν a i x) g = β (elem ν a i x) (elem ν b j (part j g b)) :=
  hβ.eq_opposite_entry hi sum le column (.of_mem hg) (fun x => commutator_mem_series (elem_mem a i x) hg) x

end

/-- **The brackets with a step** vanish unless `3` divides `m`, and are then values of the maps `Bᵢ`. -/
theorem step_eq (sum : 1 + j = m) (le : j ≤ 3 * ν) (hg : g ∈ series _ j) (a : ZMod 3) (x : F) :
    β (elem ν a 1 x) g = if 3 ∣ m then basic β m a (x * part j g (a + 1)) else 0 := by
  rw [hβ.eq_opposite_entry_of_mem (b := a + 1) (by omega) sum le (by rw [Nat.cast_one]) hg]
  split_ifs with three
  · exact hβ.step_eq_basic three sum _ _
  · exact hβ.eq_zero_of_unopposed (by omega) sum (fun opposite => three opposite.2) _ _

end IsBracket

end TestableCodes.Central
