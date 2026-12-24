import Model
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Sort
/- The construction of Section 2, for g = k + 2. A polynomial of degree at most e is its list of
e + 1 coefficients. -/
open Finset
namespace Masks

variable {K : Type} [Field K] {N : ℕ}

/-- Alternating `k`-forms on `K^n`. -/
abbrev Form (K : Type) [Field K] (n k : ℕ) := (Fin n → K) [⋀^Fin k]→ₗ[K] K

/-- Sets of `g` members. -/
abbrev Sets (N g : ℕ) := {G : Finset (Fin N) // #G = g}

/-- `det [u_k(j)]` for `j ∈ G`, in increasing order. -/
noncomputable def det {g : ℕ} (G : Sets N g) : Form K N g :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft K K (G.1.orderEmbOfFin G.2))

/-- The form `W = ∑ w_G det_G`. -/
noncomputable def maskForm {g : ℕ} (w : Sets N g → K) : Form K N g := ∑ G, w G • det G

/-- The values of a polynomial at the members' points. -/
def values (x : Fin N → K) (n : ℕ) : (Fin n → K) →ₗ[K] (Fin N → K) where
  toFun a i := eval a (x i)
  map_add' a b := by ext i; simp [eval, mul_add, sum_add_distrib]
  map_smul' c a := by ext i; simp [eval, mul_sum, mul_left_comm]

/-- The Lagrange weight at zero of the point `x i` among all `N`. -/
noncomputable def weight (x : Fin N → K) (i : Fin N) : K := (Lagrange.basis univ x i).eval 0

/-- `top ∧ ω`, where `top` is the coefficient of `X^e` and `ω` reads the lower coefficients. -/
def topWedge (e k : ℕ) : Form K e k →ₗ[K] Form K (e + 1) (k + 1) where
  toFun ω := AlternatingMap.alternatizeUncurryFin ((LinearMap.proj (Fin.last e)).smulRight
    (ω.compLinearMap (LinearMap.funLeft K K Fin.castSucc)))
  map_add' a b := by ext v; simp [AlternatingMap.alternatizeUncurryFin_apply, sum_add_distrib]
  map_smul' c a := by ext v; simp [AlternatingMap.alternatizeUncurryFin_apply, mul_sum, mul_left_comm]

/-- `W(δ_i, ·, …, ·)` on the polynomials of degree at most `e`. -/
noncomputable def maskOf (x : Fin N → K) (e k : ℕ) (i : Fin N) :
    (Sets N (k + 2) → K) →ₗ[K] Form K (e + 1) (k + 1) where
  toFun w := ((maskForm w).curryLeft (Pi.single i 1)).compLinearMap (values x (e + 1))
  map_add' a b := by ext v; simp [maskForm, add_smul, sum_add_distrib]
  map_smul' c a := by ext v; simp [maskForm, mul_smul, ← smul_sum]

theorem det_single_of_notMem {g : ℕ} (G : Sets N g) (v : Fin g → Fin N → K) (a : Fin g) (i : Fin N)
    (hi : i ∉ G.1) (hv : v a = Pi.single i 1) : det G v = 0 := by
  refine AlternatingMap.map_coord_zero Matrix.detRowAlternating
    (m := fun a => LinearMap.funLeft K K (G.1.orderEmbOfFin G.2) (v a)) a ?_
  funext b
  have : G.1.orderEmbOfFin G.2 b ≠ i := fun h => hi (h ▸ orderEmbOfFin_mem _ _ _)
  simp [hv, LinearMap.funLeft_apply, Pi.single_eq_of_ne this]

theorem maskForm_apply {g : ℕ} (w : Sets N g → K) (v) : maskForm w v = ∑ G, w G * det G v := by
  unfold maskForm
  induction (univ : Finset (Sets N g)) using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [sum_cons, sum_cons, AlternatingMap.add_apply, ih]; rfl

/-- Member `i` answers `W(δ_i, ·, …, ·) + ℓ_i top ∧ f(i)`, with one mask for each set of `k + 2` members. -/
noncomputable def blind (x : Fin N → K) (inj : Function.Injective x) (ne : ∀ i, x i ≠ 0) (e k : ℕ)
    (Ctx : Type) : Scheme K (Form K e k) (Form K (e + 1) (k + 1)) Ctx (Sets N (k + 2)) N where
  x := x
  x_inj := inj
  x_ne := ne
  holders G := G.1
  onShare _ i := weight x i • topWedge e k
  onMasks _ i := maskOf x e k i
  own _ i w h := by
    ext v
    change maskForm w _ = 0
    rw [maskForm_apply]
    refine sum_eq_zero fun G _ => ?_
    by_cases hi : i ∈ G.1
    · rw [h G hi, zero_mul]
    · rw [det_single_of_notMem G _ 0 i hi rfl, mul_zero]

end Masks
