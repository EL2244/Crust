import FourSphere.KnotGroup.Membership
import FourSphere.KnotGroup.Dials

/-!
# The blocks, their couplings and the long relation (Sections 4.2 and 4.3)

The words of the paper are defined here for elements of an arbitrary group, so that we can speak of every group in which
the relations of `Π` hold. The blocks `Dᵢ` and the words `κᵢ`, `hᵢ`, `qᵢ`, `Tᵢ` are numbered from 0.
-/
namespace FourSphere

variable {G H : Type} [Group G] [Group H] {m : ℕ}

/-- The names of the blocks. -/
inductive Block (m : ℕ) | V | Z | A | B | C | D (i : Fin m) | E
deriving DecidableEq, Fintype

/-- The words `κᵢ`, the periods and the exponent `k`, with the conditions that the paper puts on them. -/
structure Parameters (m : ℕ) where
  κ : Fin m → FreeGroup Letter
  period : Block m → ℕ
  k : ℤ
  period_V : period .V = 3
  period_Z : period .Z = 3
  large : ∀ J, J ≠ .V → J ≠ .Z → 7 ≤ period J
  prime : ∀ J, (period J).Prime
  distinct : ∀ J J', J ≠ .V → J' ≠ .V → period J = period J' → J = J'
  k_odd : k % 2 = 1
  k_ZAB : ∀ J ∈ [Block.Z, .A, .B], (period J : ℤ) ∣ k - 1
  k_C : (period .C : ℤ) ∣ k - 6
  k_D : ∀ i, (period (.D i) : ℤ) ∣ k

/-- Values for the dials of the blocks, for `r = μ_Z` and for `μ_V`. The couplings determine the other meridians. -/
structure Blocks (m : ℕ) (G : Type) where
  dial : Block m → ℤ → G
  r : G
  μV : G

namespace Blocks

variable (c : Blocks m G) (p : Parameters m)

/-- The letter of a block. So `v = x V`, `z = x Z`, `α = x A`, `β = x B` and `dᵢ = x (D i)`. -/
def x (J : Block m) : G := letter (c.dial J)

/-- The first element of a dial. -/
def y (J : Block m) : G := c.dial J 0

/-- `s = r z`. -/
def s : G := c.r * c.x .Z

/-- `σ = r²`. -/
def σ : G := c.r * c.r

/-- The couplings: the value of each meridian. -/
def meridian : Block m → G
  | .V => c.μV
  | .Z | .C => c.r
  | .A | .D _ => c.s
  | .B | .E => c.σ

/-- The value of a word in `z`, `α`, `s` and `β`. -/
def value : FreeGroup Letter →* G := FreeGroup.lift fun | .z => c.x .Z | .α => c.x .A | .s => c.s | .β => c.x .B

/-- `hᵢ = r ^ᶜ κᵢ`. -/
def h (i : Fin m) : G := c.r ^ᶜ c.value (p.κ i)

/-- `e₀ = x_E`, and `eᵢ₊₁ = [eᵢ, dᵢ]`. -/
def e : Fin (m + 1) → G := Fin.induction (c.x .E) fun i e => bracket e (c.x (.D i))

/-- `qᵢ = κᵢ eᵢ⁻¹ y_Z y_A y_B`. -/
def q (i : Fin m) : G := c.value (p.κ i) * (c.e i.castSucc)⁻¹ * (c.y .Z * c.y .A * c.y .B)

/-- The factor of the long product that belongs to the dial `Dᵢ`. -/
def T (i : Fin m) : G := c.q p i * c.y (.D i) * (c.q p i)⁻¹

/-- The last factor of the long product. -/
def U : G := (c.y .B)⁻¹ * (c.y .Z * c.y .A) * c.y .B * (c.y .Z * c.y .A)⁻¹

/-- The long product `P = T₀ ⋯ Tₘ₋₁ U`. -/
def P : G := ((List.finRange m).map (c.T p)).prod * c.U

/-- The word `g`, which holds the whole encoding. -/
def g : G := c.P p * c.y .C * (c.P p)⁻¹ * c.r ^ ((1 - p.k) / 2)

/-- The commutator `[eₘ, w]`. For the word `w*` it is the test element `u_w`. -/
def test (w : FreeGroup Letter) : G := bracket (c.e (.last m)) (c.value w)

/-- **The relations of `Π`**: those of the coupled blocks, and the long relation `r = v (v ^ᶜ g)`. -/
structure Relations : Prop where
  block : ∀ J, IsBlock (p.period J) (c.dial J) (c.meridian J)
  long : c.r = c.x .V * c.x .V ^ᶜ c.g p

/-! ## Homomorphisms -/

@[simp] theorem e_zero : c.e 0 = c.x .E := rfl

@[simp] theorem e_succ (i : Fin m) : c.e i.succ = bracket (c.e i.castSucc) (c.x (.D i)) := rfl

/-- The homomorphism `φ` takes `c` to `c'`, except perhaps in the blocks `C` and `V`, which the encoding does not
involve. -/
structure MapsEncoding (φ : G →* H) (c : Blocks m G) (c' : Blocks m H) : Prop where
  r : φ c.r = c'.r
  dial : ∀ J, J ≠ .V → J ≠ .C → ∀ i, φ (c.dial J i) = c'.dial J i

namespace MapsEncoding

variable {c} {φ : G →* H} {c' : Blocks m H} (h : MapsEncoding φ c c')
include h

theorem x {J : Block m} (hV : J ≠ .V) (hC : J ≠ .C) : φ (c.x J) = c'.x J := by simp [Blocks.x, letter, h.dial J hV hC]

theorem meridian {J : Block m} (hV : J ≠ .V) : φ (c.meridian J) = c'.meridian J := by
  cases J <;> simp [Blocks.meridian, s, σ, h.r, h.x] at hV ⊢

theorem value (w : FreeGroup Letter) : φ (c.value w) = c'.value w :=
  FreeGroup.lift_unique (φ.comp c.value) fun l => by cases l <;> simp [Blocks.value, s, h.r, h.x]

theorem e (i : Fin (m + 1)) : φ (c.e i) = c'.e i := by induction i using Fin.induction <;> simp [h.x, *]

theorem P : φ (c.P p) = c'.P p := by
  have : φ ∘ c.T p = c'.T p := funext fun i => by simp [T, q, y, h.dial, h.value, h.e]
  simp [Blocks.P, U, y, h.dial, map_list_prod, this]

theorem test (w : FreeGroup Letter) : φ (c.test w) = c'.test w := by simp [Blocks.test, h.value, h.e]

end MapsEncoding

end Blocks

end FourSphere
