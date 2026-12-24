import ProjectedQuotients.SampleLawDefinitions
/-!
# Definitions for the staggered test
`K = B(ξ)` stands for `B[X]/M`, `M` the minimal polynomial of `ξ`; `PolyMultLevels.rep B ξ y` is the representative `{y}`.
-/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex rep)

noncomputable instance {B : Type} [Field B] [Fintype B] (e : ℕ) : Fintype (degreeLT B e) :=
  Fintype.ofEquiv _ (degreeLTEquiv B e).toEquiv.symm

section
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  (d : ℕ) (x : ι → B) (U : ι → W → B)

/-- `g₁` agrees at the column `p`: `g₁(x) = top(γ₀ q(x))`. -/
def Agrees1 (ξ : K) (ψ : W → K) (v γ₀ : K) (g₁ : B[X]) (p : ι) : Prop :=
  g₁.eval (x p) = (rep B ξ (γ₀ * ((∑ i, U p i • ψ i - v) / (algebraMap B K (x p) - ξ)))).coeff (finrank B K - 1)

/-- `Λ = {(D,P) : ∑ z_i P_i = D z₀}`. -/
noncomputable def Lam (z : W → B[X]) (z₀ : B[X]) : Submodule B[X] (Vec B W) := LinearMap.ker (defect z z₀)

variable (B) in
/-- `Λ` for `z_i = {γ₀ ψ_i}`, `z₀ = g₁ M + {γ₀ v}`. -/
noncomputable def Lam1 (ξ : K) (ψ : W → K) (v γ₀ : K) (g₁ : B[X]) : Submodule B[X] (Vec B W) :=
  Lam (fun i => rep B ξ (γ₀ * ψ i)) (g₁ * minpoly B ξ + rep B ξ (γ₀ * v))

/-- `J(T)`: the `γ₀` that put `Pl` in `Λ` for a `g₁` that agrees on `T`. -/
def JJ (ξ : K) (ψ : W → K) (v : K) (Pl : Submodule B[X] (Vec B W)) (T : Finset ι) (γ₀ : K) : Prop :=
  ∃ g₁ ∈ degreeLT B d, Pl ≤ Lam1 B ξ ψ v γ₀ g₁ ∧ ∀ p ∈ T, Agrees1 x U ξ ψ v γ₀ g₁ p

/-- `d + ‖a‖ < j`. -/
def Below (j : ℕ) (a : Vec B W) : Prop := (X ^ d * a.1 : B[X]).degree < (j : WithBot ℕ) ∧ ∀ i, (a.2 i).degree < j

/-- A plane of degree `lam`: a saturated module, not inside `D = 0`, with a reduced basis `a, a'` of norms
`N - d, N' - d` and `lam = d + ‖a‖ + ‖a'‖`. -/
def IsPlane (lam : ℕ) (Pl : Submodule B[X] (Vec B W)) : Prop :=
  ∃ (a a' : Vec B W) (N N' : ℕ), Pl = Submodule.span B[X] {a, a'} ∧ N + N' = lam + d ∧ (a.1 ≠ 0 ∨ a'.1 ≠ 0) ∧
    (∀ (f f' : B[X]) (j : ℕ), Below d j (f • a + f' • a') ↔
      (X ^ N * f : B[X]).degree < (j : WithBot ℕ) ∧ (X ^ N' * f' : B[X]).degree < (j : WithBot ℕ)) ∧
    ∀ (f : B[X]) c, f ≠ 0 → f • c ∈ Pl → c ∈ Pl

/-- `z` meets `Pl`. -/
def Meets {e : ℕ} (Pl : Submodule B[X] (Vec B W)) (z : W → degreeLT B e) : Prop :=
  ∃ z₀ ∈ degreeLT B (d + e), Pl ≤ Lam (fun i => (z i).1) z₀

/-- The conclusion of the staggered test. -/
def NamesStaggered (𝒜 : Finset K) (As r r₀ c' e' : ℕ) (ε₁ εγ₁ εγ₂ : ℝ) : Prop :=
  Pr (fun o : 𝒜 × (W → K) => ¬ ∀ v : K, Pr (fun γ₀ : K => ¬ ∀ g₁ : degreeLT B d,
    ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Cand d x U As r φ) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' c' → finrank B R' ≤ e' → ∀ (ψ' : W → R') (v' : R'),
      Pr (fun γ₂ : (AEval B K o.1.1 × R') × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B =>
        ¬ ∀ (g₂ : Fin 1 → degreeLT B d) (S : Finset ι), Tr x S → #S = As →
          (∀ p ∈ S, Agrees1 x U o.1.1 o.2 v γ₀ g₁ p ∧
            Agrees d x U ∅ (fun i => (AEval.of B K _ (o.2 i), ψ' i)) (AEval.of B K _ v, v') γ₂ g₂ p) →
          ∃ φ ∈ φs, (nrm d φ ≤ r₀ ∧ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ r) ∧ defect ψ' v' φ = 0 ∧
            NS d x U ∅ (fun i => (AEval.of B K o.1.1 (o.2 i), ψ' i)) (AEval.of B K _ v, v') S ≠ ⊥ ∧
            ∀ χ ∈ NS d x U ∅ (fun i => (AEval.of B K o.1.1 (o.2 i), ψ' i)) (AEval.of B K _ v, v') S,
              ∃ f : B[X], χ = f • φ) ≤ εγ₂) ≤ εγ₁) ≤ ε₁
end

/-! ## The numbers -/
/-- The maximum of `f` on `s` (0 if `s` is empty). -/
noncomputable def mx {α : Type} (s : Finset α) (f : α → ℝ) : ℝ := s.fold max 0 f

/-- A cell: types `ts` of norm at least `i` for the first member, types `ts'` with entries at most `i', ub` for the second;
`mode` 0, 1, 2, 3 is the price `𝗆₁`, `𝗆₂`, `𝗆₃` with `y = 0`, `𝗆₃` with `y = y₀`. -/
structure Cls where
  (i i' ub lam : ℕ)
  (ts ts' : Finset (ℕ × ℕ))
  (y₀ y₁ : ℕ)
  mode : Fin 4

/-- The cell holds the pairs of types `t, t'`, degree `lam` and `y` common points. -/
def Cls.Has (κ : Cls) (t t' : ℕ × ℕ) (lam y : ℕ) : Prop :=
  t ∈ κ.ts ∧ t' ∈ κ.ts' ∧ lam = κ.lam ∧ κ.y₀ ≤ y ∧ y ≤ κ.y₁

/-- `j = 2λ - i + 1`. -/
def Cls.j (κ : Cls) : ℕ := 2 * κ.lam + 1 - κ.i
/-- `j' = max(0, d + 1 + 2i' - λ - j)`. -/
def Cls.j' (κ : Cls) (d : ℕ) : ℕ := d + 1 + 2 * κ.i' - κ.lam - κ.j

/-- The low types and the cells are admissible, and the cells cover all pairs. -/
structure Sorted (d As r : ℕ) (low : Finset (ℕ × ℕ)) (cls : Finset Cls) : Prop where
  low_sub : ∀ t ∈ low, t.1 + t.2 ≤ r ∧ d + 1 + 2 * t.1 + t.2 ≤ As
  ts : ∀ κ ∈ cls, ∀ t ∈ κ.ts, t ∈ low ∧ κ.i ≤ t.1
  ts' : ∀ κ ∈ cls, ∀ t ∈ κ.ts', t ∈ low ∧ t.1 ≤ κ.i' ∧ t.2 ≤ κ.ub
  y₀ : ∀ κ ∈ cls, κ.y₀ ≤ d + 1
  j : ∀ κ ∈ cls, κ.mode ≤ 1 → κ.j + κ.ub + κ.y₁ ≤ As
  j' : ∀ κ ∈ cls, κ.mode = 1 → κ.j + κ.j' d + κ.ub ≤ As
  cover : ∀ t ∈ low, ∀ t' ∈ low, ∀ lam y, t.1 ≤ lam → t'.1 ≤ lam → y + lam ≤ d + t.1 + t'.1 →
    ∃ κ ∈ cls, κ.Has t t' lam y ∨ κ.Has t' t lam y

variable (Q n d As r e : ℕ) (ε' ε'' : ℝ) (low : Finset (ℕ × ℕ))

/-- `𝗐_s(i,u) = C(n,u) Q^(-s(i+u))`. -/
noncomputable def ws (s : ℕ) (t : ℕ × ℕ) : ℝ := n.choose t.2 / Q ^ (s * (t.1 + t.2))

/-- `𝗏 = min(1, 𝗐₁/ε')`. -/
noncomputable def vv (t : ℕ × ℕ) : ℝ := min 1 (ws Q n 1 t / ε')

/-- `𝖥(y)`, summed over the types in `ts`. -/
noncomputable def FF (ts : Finset (ℕ × ℕ)) (y : ℕ) : ℝ := ∑ t ∈ ts,
  vv Q n ε' t * (n.choose (d + 1 + 2 * t.1 - y) / (As - t.2 - y).choose (d + 1 + 2 * t.1 - y))

/-- `𝗆₁`. -/
noncomputable def m1 (κ : Cls) : ℝ :=
  FF Q n d As ε' κ.ts 0 * (n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j)

/-- `𝗆₂`. -/
noncomputable def m2 (κ : Cls) : ℝ := 2 * m1 Q n d As ε' κ * mx κ.ts' (vv Q n ε') *
  (n.choose (κ.j' d) / (As - κ.ub - κ.j).choose (κ.j' d))

/-- `𝗆₃`. -/
noncomputable def m3 (κ : Cls) (y : ℕ) : ℝ :=
  2 * n.choose y * FF Q n d As ε' κ.ts y * FF Q n d As ε' κ.ts' y

/-- `𝖯`, the sum of the prices. -/
noncomputable def PP (cls : Finset Cls) : ℝ := ∑ κ ∈ cls, 1 / Q ^ (e + min κ.lam e) *
  ![m1 Q n d As ε' κ, m2 Q n d As ε' κ, m3 Q n d As ε' κ 0, m3 Q n d As ε' κ κ.y₀] κ.mode

/-- `𝖢`. -/
noncomputable def CC : ℝ := ∑ t ∈ types r \ low,
  ws Q n 2 t * (n.choose (d + 1 + 2 * t.1 - e) / (As - t.2).choose (d + 1 + 2 * t.1 - e))

/-- `p₂`, with `a = |𝒜|`. -/
noncomputable def p2 (a : ℕ) : ℝ := (d + 2 * r : ℕ) / a + 1 / Q ^ e
/-- `p₃`. -/
noncomputable def p3 (a : ℕ) : ℝ := ((2 * d + 3 * (r + 1) : ℕ) / a + 1 / Q ^ e) / Q ^ e

/-- The first four terms of `ε₁`, with `es = ε_*`. -/
noncomputable def term1 (ρ₁ : ℕ) (es : ℝ) : ℝ :=
  (Q / (Q - 1)) ^ 2 / (es * Q ^ e) * ∑ ν ∈ costs d As r with ν < ρ₁, bb n d As (ν + 2)
noncomputable def term2 (a ρ₁ : ℕ) (es : ℝ) : ℝ := 2 * (Q / (Q - 1)) ^ 3 * p3 Q d r e a / es ^ 2 *
  ∑ ν' ∈ costs d As r, ∑ ν ∈ Icc ρ₁ ν', bb n d As (ν + 2) * bb n d As (ν' + 2) / Q ^ ν'
noncomputable def term3 (a : ℕ) (es : ℝ) : ℝ :=
  p3 Q d r e a / es ^ 3 * (∑ t ∈ types r \ low, LL Q n d As t.1 t.2 * ws Q n 2 t) ^ 3
noncomputable def term4 (a ν₀ ρ₂ : ℕ) (es : ℝ) : ℝ := p2 Q d r e a / es ^ 2 * (n.choose As *
  ∑ ν ∈ Ico ν₀ ρ₂, max 1 ((Q ^ (2 * ν + 2 - (As - d)) - 1) / (Q - 1) : ℝ) / Q ^ (ν + (As - d))) ^ 2

/-- `ε₁` of `staggered_test`. -/
noncomputable def epsStaggered (cls : Finset Cls) (a ρ₁ ν₀ ρ₂ : ℕ) : ℝ :=
  term1 Q n d As r e ρ₁ (ε' * ε'') + term2 Q n d As r e a ρ₁ (ε' * ε'') + term3 Q n d As r e low a (ε' * ε'') +
    term4 Q n d As r e a ν₀ ρ₂ (ε' * ε'') + PP Q n d As e ε' cls / ε''

/-- `ε_γ₁`. -/
noncomputable def epsStaggeredA (ρ₁ ν₀ ρ₂ : ℕ) : ℝ :=
  1 / Q ^ e + ws Q n 1 (0, ρ₁) + ws Q n 1 (0, ν₀) +
    ∑ u ∈ range (r + 1), mx {t ∈ types r \ low | t.2 = u} (ws Q n 1) + 5 * ε'' +
    (bb n d As (r + 1) / Q ^ (2 * (r + 1)) + (if ρ₂ ≤ r then n.choose As / Q ^ (ρ₂ + (As - d)) else 0 : ℝ) +
      CC Q n d As r e low) / ε'

/-- `ε_γ₂`. -/
noncomputable def epsStaggeredB (r₀ c' : ℕ) : ℝ := 3 * ε' + mx (types r \ low) (ws Q n 1) + 1 / Q ^ min (r₀ + 1) c'
end ProjQuotientTest
