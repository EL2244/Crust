import DualDistance.Interpolation.Product
import DualDistance.Interpolation.Root
import DualDistance.Interpolation.Sums
import DualDistance.Interpolation.Truncation

/-!
# Arbitrary values over one position

Proposition 4.2, from which both systems take their multipliers. Any function `φ` of a matrix is a polynomial in its
entries, of some enormous degree. Take a still larger power `P` of `q = r²`, let `μ(x) = (x₁ ⋯ x_ℓ) ^ (P - 1)`, and let
`W(x)` be the product of matrices defined in `Product`. Computing modulo `P`th powers (`Truncation`), put

  `f(g, a)` = the coefficient of `μ(x)` in `φ(g W(x)) μ(a + x)`.

At `a = 0` this is `φ(g)`. Along a curve, the product `W` telescopes, so the series has weight `O(r² P)`
whatever the degree of `φ`. Taking the coefficient divides the weight by `P` (`Root`).
-/

noncomputable section
namespace DualDistance
open Filtration Finset MvPolynomial SquareField
variable {F : Type} {r : ℕ} [Field F] [Fintype F] [SquareField F r]

namespace Generators
variable {ι n R R' : Type} [Fintype ι] [Fintype n] [DecidableEq n]
  [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
  (G : Generators F ι n) (φ : MvPolynomial (n × n) F) (k P : ℕ) {d : ι → F}

/-- The series `φ(g W(y)) μ(y)`. It is used at `y = a + x`, where `W(y) = W(x)`. -/
def series (g : Matrix n n R) (y : ι → R) : R := aeval (fun ij => (g * G.W k y) ij.1 ij.2) φ * Jet.μ P y

theorem map_series (f : R →ₐ[F] R') (g : Matrix n n R) (y : ι → R) :
    f (G.series φ k P g y) = G.series φ k P (f.mapMatrix g) (f ∘ y) := by
  rw [series, series, ← map_W, ← map_mul f.mapMatrix, map_mul f, comp_aeval_apply]
  exact congrArg (_ * ·) (by simp [Jet.μ])

/-- The function `f(g, a)`. -/
def interpolant (top : Jet F ι P →ₗ[F] F) (g : Matrix n n F) (a : ι → F) : F :=
  top (G.series φ k P (g.map (algebraMap F _)) (algebraMap F _ ∘ a + Jet.x F P))

variable {k P} {top : Jet F ι P →ₗ[F] F}

/-- Step 1: over the origin, the interpolant has the prescribed values. -/
theorem interpolant_zero (h : Jet.IsTop top) (g : Matrix n n F) :
    G.interpolant φ k P top g 0 = eval (fun ij => g ij.1 ij.2) φ := by
  let gW : Matrix n n (MvPolynomial ι F) := g.map (algebraMap F _) * G.W k X
  have in_jets : G.interpolant φ k P top g 0 = top (Jet.cut (G.series φ k P (g.map (algebraMap F _)) X)) := by
    rw [interpolant, map_series]
    exact congrArg top <| congrArg₂ _ (Matrix.ext fun i j => (Jet.cut.commutes (g i j)).symm) (by ext; simp [Jet.x])
  have at_zero : (aeval (R := F) (0 : ι → F)).mapMatrix gW = g := by
    rw [map_mul, map_W, show aeval (R := F) (0 : ι → F) ∘ X = 0 by ext; simp, W_zero]
    ext
    simp
  rw [in_jets, series, h.mul_μ, ← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
  conv_rhs => rw [← at_zero]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, gW]

/-- Step 2: the weight of the series along a curve, if `ζ` is given the weight `-(2r² + r)`. -/
theorem series_mem {𝓕 : Filtration F R} {t w : R} {ζ : ι → R} (hP : P = (r ^ 2) ^ k) (hd : (G.steps F).IsDirection d)
    (h : 𝓕.HasPoint r 1 t w) (hζ : ∀ i, ζ i ∈ 𝓕 (-(2 * r ^ 2 + r))) (g : Matrix n n F) (a : ι → F) :
    G.series φ k P (g.map (algebraMap F R) * G.σ d (t ^ P) (w ^ P))
        (algebraMap F R ∘ a + (t • (algebraMap F R ∘ d) + ζ)) ∈
      𝓕 (φ.totalDegree * r ^ 2 + Fintype.card ι * (P * r)) := by
  rw [series, W_add, mul_assoc]
  refine 𝓕.mul_mem (𝓕.aeval_mem φ (fun ij => ?_) (by positivity)) ?_
  · subst hP
    exact mul_mem_of_le _ (𝓕.map_mem_matrix g) (G.σ_mul_W_mem hd h (by simpa using hζ) k) (by simp) ij.1 ij.2
  · refine 𝓕.mono (SetLike.prod_mem_graded 𝓕.level (fun _ => P * r) _ fun i _ => ?_) (by simp)
    refine 𝓕.mono (𝓕.pow_mem (i := r) ?_ _) (by gcongr; simp)
    exact add_mem (𝓕.algebraMap_mem _ (by positivity)) <| add_mem
      (𝓕.mul_mem_of_le h.t_mem (𝓕.algebraMap_mem _ le_rfl) (by simp)) (𝓕.mono (hζ i) (by nlinarith))

variable (F r) in
/-- Polynomials in `t`, `w` and `ζ`, which have the weights `r`, `r + 1` and `-(2r² + r)`. -/
def mixedWeight (t w : R) (ζ : ι → R) : Filtration F R :=
  ofMonomials F (fun s : ℕ × ℕ × (ι → ℕ) => t ^ s.1 * w ^ s.2.1 * ∏ i, ζ i ^ s.2.2 i)
    (fun s => r * s.1 + (r + 1) * s.2.1 - (2 * r ^ 2 + r) * (∑ i, s.2.2 i : ℕ)) (by simp) fun s s' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add, prod_mul_distrib, sum_add_distrib, Nat.cast_add]
      constructor <;> ring

/-- Steps 2 and 3 together: along every curve, the interpolant has low weight. -/
theorem interpolant_mem (h : Jet.IsTop top) (hP : P = (r ^ 2) ^ k) (large : φ.totalDegree * r ^ 2 < P)
    (hd : (G.steps F).IsDirection d) (g : Matrix n n F) (a : ι → F) :
    (fun p : Curve F r => G.interpolant φ k P top (g * (G.steps F).σ d p.t p.w) (a + p.t • d)) ∈
      Curve.weight F r ((2 * Fintype.card ι - 1) * r * (r + 1)) := by
  classical
  obtain ⟨ξ, ζ, coordinates, ξ_pow, monomials⟩ := h.exists_coordinates hP hd.ne_zero
  obtain ⟨w, onCurve, w_pow, divides⟩ := Curve.exists_root F hP ξ_pow
  -- One polynomial in `t`, `w` and `ζ` gives the series at all points of the curve.
  have weight := G.series_mem φ (𝓕 := mixedWeight F r (Curve.nearby ξ) w fun i _ => ζ i) (ζ := fun i _ => ζ i) hP hd
    ⟨onCurve, mem_ofMonomials (1, 0, 0) (by simp) (by simp), mem_ofMonomials (0, 1, 0) (by simp) (by simp)⟩
    (fun i => mem_ofMonomials (0, 0, fun j => if j = i then 1 else 0) (by simp) (by simp)) g a
  generalize hψ : G.series φ k P (R := Curve F r → Jet F ι P) _ _ = ψ at weight
  have values (p : Curve F r) : G.interpolant φ k P top (g * (G.steps F).σ d p.t p.w) (a + p.t • d) = top (ψ p) := by
    have t_pow : p.nearby ξ ^ P = algebraMap F _ p.t := by subst hP; exact Curve.nearby_pow ξ_pow p
    change _ = top (Pi.evalAlgHom F _ p ψ)
    rw [← hψ, map_series, map_mul, map_σ, interpolant, Matrix.map_mul]
    refine congrArg top (congrArg₂ _ (congrArg₂ (· * ·) rfl ?_) (funext fun i => ?_))
    · exact (G.map_σ (Algebra.ofId F _) d p.t p.w).trans (congrArg₂ _ t_pow.symm (w_pow p).symm)
    · change algebraMap F _ (a i + p.t * d i) + Jet.x F P i =
        algebraMap F _ (a i) + (p.nearby ξ * algebraMap F _ (d i) + ζ i)
      rw [coordinates, Curve.nearby, map_add, map_mul]
      ring
  rw [funext values]
  -- Take the coefficient one monomial `tⁱ wʲ ζᵐ` at a time.
  refine map_mem_of_monomials weight (top.compLeft _) fun ⟨i, j, m⟩ light => ?_
  rw [show (∏ l, (fun _ => ζ l) ^ m l : Curve F r → Jet F ι P) = fun _ => ∏ l, ζ l ^ m l by ext; simp]
  by_cases zero : ∏ l, ζ l ^ m l = 0
  · simp [zero, ← Pi.zero_def]
  obtain ⟨degree, low⟩ := monomials m zero
  have ℓ_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 (Function.ne_iff.1 hd.ne_zero).nonempty
  have degree : ((∑ l, m l : ℕ) : ℤ) + P ≤ Fintype.card ι * P := by
    obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.zero_lt_of_lt large)
    rw [Nat.succ_sub_one] at degree
    exact_mod_cast show ∑ l, m l + (P + 1) ≤ Fintype.card ι * (P + 1) by linarith
  have large : (φ.totalDegree * r ^ 2 : ℤ) < P := by exact_mod_cast large
  -- The degree in `ζ` is bounded, so the weight of `tⁱ wʲ` is at most the quantity (4.2).
  refine mono _ (divides (top ∘ₗ LinearMap.mulRight F (∏ l, ζ l ^ m l)) low
    (1 + Fintype.card ι * r + (Fintype.card ι - 1) * (2 * r ^ 2 + r)) _ (monomial_mem_ofPair (m := i) (n := j) ?_))
    (by linarith)
  linarith [mul_le_mul_of_nonneg_left degree (by positivity : (0 : ℤ) ≤ 2 * r ^ 2 + r)]

/-- Proposition 4.2 for matrices, with positions in `F ^ ℓ`. -/
theorem interpolate (φ : Matrix n n F → F) :
    ∃ f : Matrix n n F → (ι → F) → F, (∀ g, f g 0 = φ g) ∧ ∀ g a d, (G.steps F).IsDirection d →
      (fun p : Curve F r => f (g * (G.steps F).σ d p.t p.w) (a + p.t • d)) ∈
        Curve.weight F r ((2 * Fintype.card ι - 1) * r * (r + 1)) := by
  classical
  obtain ⟨Φ, -, hΦ⟩ := hasDegreeLE_card fun entries : n × n → F => φ (.of fun i j => entries (i, j))
  have hr := two_le F
  obtain ⟨k, large⟩ : ∃ k, Φ.totalDegree * r ^ 2 < (r ^ 2) ^ k := ⟨_, Nat.lt_pow_self (by nlinarith)⟩
  obtain ⟨top, h⟩ := Jet.exists_isTop F ι (Nat.zero_lt_of_lt large)
  exact ⟨G.interpolant Φ k _ top, fun g => (G.interpolant_zero Φ h g).trans (hΦ _).symm,
    fun g a d hd => G.interpolant_mem Φ h rfl large hd g a⟩

end Generators

variable {V 𝔸 : Type} [AddCommGroup V] [Module F V] [Ring 𝔸] [Algebra F 𝔸]

/-- **Proposition 4.2.** Any values `φ` over the position 0 extend to a function whose weight along every curve is at
most `(2ℓ - 1) r (r + 1)`, where `ℓ` is the dimension of the space of positions. The bound does not depend on `𝔸`.

The paper's matrices are replaced by any finite algebra, which acts on itself by matrices. -/
theorem Steps.interpolate [Finite V] [Finite 𝔸] (S : Steps F r V 𝔸) (φ : 𝔸 → F) :
    ∃ f : 𝔸 → V → F, (∀ g, f g 0 = φ g) ∧ ∀ g a d, S.IsDirection d →
      (fun p : Curve F r => f (g * S.σ d p.t p.w) (a + p.t • d)) ∈
        Curve.weight F r ((2 * Module.finrank F V - 1) * r * (r + 1)) := by
  let b := Module.finBasis F V
  let ρ := Algebra.leftMulMatrix (Module.finBasis F 𝔸)
  let G : Generators F _ _ := ⟨fun i => ρ (S.J (b i)), fun i => ρ (S.J' (b i)),
    fun _ _ => by rw [← map_mul, S.J_mul_J, map_zero], fun _ _ => by rw [← map_mul, S.J'_mul_J', map_zero]⟩
  have hJ (d : V) : (G.steps F).J (b.equivFun d) = ρ (S.J d) := by
    conv_rhs => rw [← b.sum_equivFun d]
    simp only [map_sum, S.J_smul, map_smul]
    rfl
  have hJ' (d : V) : (G.steps F).J' (b.equivFun d) = ρ (S.J' d) := by
    conv_rhs => rw [← b.sum_equivFun d]
    simp only [map_sum, S.J'_smul, map_smul]
    rfl
  obtain ⟨f, values, low⟩ := G.interpolate (Function.extend ρ φ 0)
  refine ⟨fun g a => f (ρ g) (b.equivFun a), fun g => ?_, fun g a d hd => ?_⟩
  · simp only [map_zero, values]
    exact (Algebra.leftMulMatrix_injective _).extend_apply ..
  · have := low (ρ g) (b.equivFun a) (b.equivFun d)
      ⟨b.equivFun.map_ne_zero_iff.2 hd.ne_zero, by rw [hJ, hJ', ← map_mul, hd.J_mul_J', map_zero]⟩
    simpa only [Steps.σ, hJ, hJ', map_mul, map_add, map_smul, map_one, Fintype.card_fin] using this

end DualDistance
