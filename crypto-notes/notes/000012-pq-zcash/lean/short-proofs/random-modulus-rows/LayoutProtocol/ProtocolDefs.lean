import Mathlib
/-!
# Definitions for the protocol

Only definitions. W indexes the rows, U x is the column at the
point x, As is the threshold A, mm the cut-off 𝗆. A coin is a uniform element of a finite type.
-/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer

/-- Probability of E for a uniform element of the finite type α. -/
noncomputable def Pr {α : Type} [Fintype α] (E : α → Prop) : ℝ := #{a | E a} / Fintype.card α

/-- P holds off a bad set of density at most ε. The bad set can read only what is bound before it. -/
def Off {α : Type} [Fintype α] (ε : ℝ) (P : α → Prop) : Prop :=
  ∃ Bad : α → Prop, Pr Bad ≤ ε ∧ ∀ a, ¬ Bad a → P a

noncomputable instance finLin {B A G : Type} [Field B] [AddCommGroup A] [Module B A] [Finite A]
    [AddCommGroup G] [Module B G] [Finite G] : Fintype (A →ₗ[B] G) :=
  @Fintype.ofFinite _ (Finite.of_injective _ DFunLike.coe_injective)

/-- Pairs (D, P), read as the fractions P_i / D. -/
abbrev Vec (B W : Type) [Field B] := B[X] × (W → B[X])

/-! ## The test, in any ring R with an element t, the class of X -/
section Test
variable {B W R : Type} [Field B] [Fintype W] [CommRing R] [Algebra B R] (t : R) (ψ : W → R) (η : R)

/-- ψ·N in R. -/
noncomputable def dot (N : W → B[X]) : R := ∑ i, ψ i * aeval t (N i)

/-- x - X is a unit of R; for R = K[X]/𝓜 this says 𝓜(x) ≠ 0 (free_iff). -/
def Free (x : B) : Prop := IsUnit (algebraMap B R x - t)

/-- qu(x) = (x - X)⁻¹ (ψ·u - η) for the column u at x. -/
noncomputable def qu (x : B) (u : W → B) : R :=
  Ring.inverse (algebraMap B R x - t) * (∑ i, u i • ψ i - η)

/-- The test: the column u at x agrees with z. -/
def Agrees (m : B[X]) (R' : W → B[X]) (π : R →ₗ[B] B) (z : B[X]) (x : B) (u : W → B) : Prop :=
  Free t x ∧ z.eval x = ∑ i, (R' i).eval x * u i + m.eval x * π (qu t ψ η x u)

/-- D u = P at x. -/
def Fitted (φ : Vec B W) (x : B) (u : W → B) : Prop := ∀ i, φ.1.eval x * u i = (φ.2 i).eval x

/-- Ξ(x) = (x - X)⁻¹ (ψ·(P(x) - P) - (D(x) - D) η), a polynomial in x over R. -/
noncomputable def Xi (φ : Vec B W) : R[X] :=
  (∑ i, C (ψ i) * (φ.2 i).map (algebraMap B R) - C η * φ.1.map (algebraMap B R)) /ₘ (X - C t)

/-- π applied to each coefficient. -/
noncomputable def piX (π : R →ₗ[B] B) (H : R[X]) : B[X] := H.sum fun n c => monomial n (π c)

/-- The right side of the identity in Pins; for φ = (1, f) and η = ψ·f it is the honest z. -/
noncomputable def zOf (m : B[X]) (R' : W → B[X]) (π : R →ₗ[B] B) (φ : Vec B W) : B[X] :=
  ∑ i, R' i * φ.2 i + m * piX π (Xi t ψ η φ)

/-- What the last step of the proof gives for (D*, P*), with max(deg D*, deg P* - k) ≤ p. -/
structure Named (k p : ℕ) (φ : Vec B W) : Prop where
  monic : φ.1.Monic
  degD : φ.1.natDegree ≤ p
  degP : ∀ i, (φ.2 i).natDegree ≤ k + p
  zero : dot t ψ φ.2 = aeval t φ.1 * η
  ne : ∀ x u, Free t x → Fitted φ x u → φ.1.eval x ≠ 0

/-- For EVERY z of degree below d that agrees on As columns: φ* exists, the identity with zOf holds, and fewer than e
agreeing columns of the whole domain are unfitted. -/
def Pins (Dom : Finset B) (U : B → W → B) (d As e : ℕ) (φs : Option (Vec B W)) (m : B[X])
    (R' : W → B[X]) (π : R →ₗ[B] B) : Prop :=
  ∀ z : B[X], z.degree < d → As ≤ #{x ∈ Dom | Agrees t ψ η m R' π z x (U x)} →
    ∃ φ ∈ φs, φ.1 * z = zOf t ψ η m R' π φ ∧
      #{x ∈ Dom | Agrees t ψ η m R' π z x (U x) ∧ ¬ Fitted φ x (U x)} < e

/-! ### Objects of the proof -/
variable (U : B → W → B) (d : ℕ) (m : B[X])

/-- (D m, P_D), where P_D interpolates D m U on S. -/
noncomputable def frac (S : Finset B) (D : B[X]) : Vec B W :=
  (D * m, fun i => Lagrange.interpolate S id fun x => D.eval x * m.eval x * U x i)

/-- ∂D = ψ·P_D - D m η. -/
noncomputable def del (S : Finset B) : B[X] →ₗ[B] R where
  toFun D := dot t ψ (frac U m S D).2 - aeval t (frac U m S D).1 * η
  map_add' a b := by
    simp only [dot, frac, eval_add, add_mul, Lagrange.interpolate_apply, map_add, sum_add_distrib, mul_add]
    ring
  map_smul' c a := by
    simp only [dot, frac, smul_eq_C_mul, eval_mul, eval_C, Lagrange.interpolate_apply, map_mul, map_sum,
      aeval_C, RingHom.id_apply, Algebra.smul_def, mul_sub, mul_sum, mul_assoc, algebraMap_eq]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The rank of ∂ on V_S = B[X]_(<j), |S| = d + j. -/
noncomputable def cost (S : Finset B) : ℕ := finrank B ((degreeLT B (#S - d)).map (del t ψ η U m S))

/-- D ∈ ker S. -/
def Ker (S : Finset B) (D : B[X]) : Prop := D.degree < (#S - d : ℕ) ∧ del t ψ η U m S D = 0

/-- Equal fractions. -/
def Same (a b : Vec B W) : Prop := ∀ i, a.1 * b.2 i = b.1 * a.2 i

/-- Some z of degree below d agrees on S. -/
def Passes (R' : W → B[X]) (π : R →ₗ[B] B) (S : Finset B) : Prop :=
  ∃ z : B[X], z.degree < d ∧ ∀ x ∈ S, Agrees t ψ η m R' π z x (U x)
end Test

/-- What the proof uses of the family m_θ(σ): degree δ, factors of degree divisible by g, classes of at
most c elements, different classes coprime. -/
structure Mult {B Θ : Type} [Field B] [Fintype Θ] (m : Θ → B[X]) (δ g c : ℕ) : Prop where
  monic : ∀ θ, (m θ).Monic
  deg : ∀ θ, (m θ).natDegree = δ
  fac : ∀ θ p, Irreducible p → p ∣ m θ → g ∣ p.natDegree
  cop : ∀ θ θ', m θ = m θ' ∨ IsCoprime (m θ) (m θ')
  cls : ∀ θ, #{θ' | m θ' = m θ} ≤ c

/-! ## The decoder -/
section Decoder
variable {B W : Type} [Field B]

/-- Δ = k + 97 for p = 15, e = 34. -/
def Delta (k p e : ℕ) : ℕ := k + 2 * p + 2 * (e - 1) + 1

/-- A solution of D u = P on T for one row, with deg D ≤ b and deg P ≤ k + b. -/
def Sol (k b : ℕ) (T : Finset B) (u : B → B) (D P : B[X]) : Prop :=
  D ≠ 0 ∧ D.natDegree ≤ b ∧ P.natDegree ≤ k + b ∧ ∀ x ∈ T, D.eval x * u x = P.eval x

/-- Row by row, the system on the columns u|T at b = p + (e - 1) + ⌊(|T| - Δ)/2⌋ has a solution, and every
solution has polynomial part w i. For |T| = k + 97 this is b = 48. -/
def Decodes (k p e : ℕ) (T : Finset B) (u : B → W → B) (w : W → B[X]) : Prop :=
  ∀ i, (∃ D P, Sol k (p + (e - 1) + (#T - Delta k p e) / 2) T (fun x => u x i) D P) ∧
    ∀ D P, Sol k (p + (e - 1) + (#T - Delta k p e) / 2) T (fun x => u x i) D P → P / D = w i
end Decoder

/-! ## The numbers -/
/-- 𝖻(ν) = C(ℓ, d+ν) / C(A-ν, d). -/
noncomputable def bb (ℓ d As ν : ℕ) : ℝ := ℓ.choose (d + ν) / (As - ν).choose d

/-- The term col. -/
noncomputable def colN (q dd s J : ℕ) : ℝ := (dd / q : ℝ) ^ s + (J + s - 1).choose s / (q : ℝ) ^ s

/-- ε_1 for a given col. -/
noncomputable def epsLong (Q ℓ d As mm : ℕ) (ε' col : ℝ) : ℝ :=
  col * (Q * (∑ ν ∈ Icc 1 (mm + 1), bb ℓ d As ν) / ((Q - 1) * ε')) ^ 2

/-- The number of bad classes of θ: 1 + ⌊(𝗆+δ)/i_8⌋, i_8 = g⌈i_0/g⌉, i_0 = A - d - 𝗆. -/
def badCls (d δ As mm g : ℕ) : ℕ := 1 + (mm + δ) / (g * ((As - d - mm + g - 1) / g))

/-- ε_6. Here b = [B:F], g = [K:B], and nθ is the number of θ, or a lower bound.
For b = 16, g = 8 the constants are 242 and 128. -/
noncomputable def eps6 (Q q ℓ k₀ μ As mm b g : ℕ) (ε' nθ : ℝ) : ℝ :=
  bb ℓ (μ * k₀ + b * g * μ) As (mm + 1) / (Q : ℝ) ^ (mm + 1) + ε' + 1 / q +
    (max (k₀ + b * (2 * g - 1) + 2) (b * g * badCls (μ * k₀ + b * g * μ) (b * g * μ) As mm g) : ℕ) / nθ

/-- ε_7. -/
noncomputable def eps7 (ℓ As t : ℕ) : ℝ := ((As - 1 : ℕ) / ℓ : ℝ) ^ t

/-! ## Round 1 and the form π -/
section First
variable {B K : Type} [Field B] [Field K] [Algebra B K] {s : ℕ}

/-- The polynomial of degree below s with coefficients c. -/
noncomputable def pol {E : Type} [Field E] (c : Fin s → E) : E[X] := ∑ j, C (c j) * X ^ (j : ℕ)

/-- The monic 𝓜 of degree s with lower coefficients c. -/
noncomputable def Mod (c : Fin s → K) : K[X] := X ^ s + pol c

lemma Mod_monic (c : Fin s → K) : (Mod c).Monic := monic_X_pow_add (degree_sum_fin_lt c)

/-- 𝓡 = K[X]/𝓜. -/
abbrev Rg (c : Fin s → K) := AdjoinRoot (Mod c)

instance [Finite K] (c : Fin s → K) : Finite (Rg c) :=
  have := (AdjoinRoot.powerBasis' (Mod_monic c)).finite
  Module.finite_of_finite K

/-- The value of the monomial with exponents e. -/
noncomputable def monv {V : Type} (e : V →₀ ℕ) (a : V → K) : K := e.prod fun v n => a v ^ n

/-- Distinct nonconstant monomials of degree at most dd. -/
structure Monos {G V : Type} (mon : G → V →₀ ℕ) (dd : ℕ) : Prop where
  inj : Function.Injective mon
  ne : ∀ a, mon a ≠ 0
  deg : ∀ a, (mon a).sum (fun _ n => n) ≤ dd

/-- The data of round 1: rows numbered (a, l) with none for group 0, a basis κ, monomials, the X_j. -/
structure First (B K W L G V : Type) [Field B] [Field K] [Algebra B K] (s dd : ℕ) where
  num : W ↪ Option G × L
  κ : Basis L B K
  mon : G → V →₀ ℕ
  monos : Monos mon dd
  Xb : Fin s → B[X]
  Xb_deg : ∀ j, (Xb j).degree = (j : ℕ)

/-- The coin of round 1: 𝓜 and the vectors α_j. -/
abbrev Coin1 (K V : Type) (s : ℕ) := (Fin s → K) × (Fin s → V → K)

/-- ψ_(0,l) = κ_l and ψ_(a,l) = κ_l Σ_j mon_a(α_j) X_j. -/
noncomputable def First.ψ {W L G V : Type} {dd : ℕ} (x : First B K W L G V s dd) (o : Coin1 K V s) (i : W) :
    Rg o.1 :=
  AdjoinRoot.mk _ (C (x.κ (x.num i).2) * (x.num i).1.elim 1 fun a =>
    ∑ j, C (monv (x.mon a) (o.2 j)) * (x.Xb j).map (algebraMap B K))

/-- π = τ top(π_0 ·), top being the coefficient of X^(s-1) of the remainder modulo 𝓜. -/
noncomputable def piOf (τ : K →ₗ[B] B) (c π₀ : Fin s → K) : Rg c →ₗ[B] B :=
  τ ∘ₗ (lcoeff K (s - 1) ∘ₗ AdjoinRoot.modByMonicHom (Mod_monic c) ∘ₗ
    LinearMap.mulLeft K (AdjoinRoot.mk (Mod c) (pol π₀))).restrictScalars B

/-- 𝓜 has no root in B. -/
def NoRoot (B : Type) [Field B] [Algebra B K] (c : Fin s → K) : Prop :=
  ∀ x : B, (Mod c).eval (algebraMap B K x) ≠ 0

/-- The coordinates τ(κ_l Π) of Π = κ*_0 𝓜 + π_0 are coprime. -/
def CoprimeCoords {L : Type} (κ : Basis L B K) (τ : K →ₗ[B] B) (κs : K) (c π₀ : Fin s → K) : Prop :=
  ∀ p : B[X], (∀ l, p ∣ piX τ (C (κ l) * (C κs * Mod c + pol π₀))) → IsUnit p

/-- The oracle rows: masks in group 0, the f_i elsewhere. -/
noncomputable def First.rows {W L G V : Type} {dd k : ℕ} (x : First B K W L G V s dd) (f : W → B[X])
    (M : L → Fin k → B) (i : W) : B[X] := (x.num i).1.elim (pol (M (x.num i).2)) fun _ => f i

/-- η, z and the opened columns of an honest prover with rows f. -/
noncomputable def view {W R : Type} [Fintype W] [CommRing R] [Algebra B R] (t : R) (ψ : W → R) (m : B[X])
    (R' : W → B[X]) (π : R →ₗ[B] B) (T : Finset B) (f : W → B[X]) : R × B[X] × (T → W → B) :=
  (dot t ψ f, zOf t ψ (dot t ψ f) m R' π (1, f), fun x i => (f i).eval x.1)
end First

/-! ## Components, θ, and rounds 2 to 5 -/
section Rest
variable (F : Type) {B K : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]

/-- The θ of full degree. -/
abbrev Theta (K : Type) [Field K] [Algebra F K] := {θ : K // (minpoly F θ).natDegree = finrank F K}

/-- [y]_θ. -/
noncomputable def rep (θ y : K) : F[X] :=
  if h : ∃ g : F[X], g.degree < finrank F K ∧ aeval θ g = y then h.choose else 0

/-- σ, rd, the duals e*_u β_p (indexed by J), and the projection on degrees below k_0.
layout_exists builds it for the basis e_u X^p. -/
structure Layout (B J : Type) [Field B] [Algebra F B] (μ k₀ : ℕ) where
  σ : F[X]
  monic : σ.Monic
  deg : σ.natDegree = μ
  rd : B[X] →ₗ[F] F[X]
  rd_σ : ∀ f, rd (σ.map (algebraMap F B) * f) = X * rd f
  β : J → B[X]
  β_deg : ∀ j, (β j).degree < μ
  cmp_deg : ∀ j (f : B[X]) (n : ℕ), f.degree < (μ * n : ℕ) → (rd (β j * f)).degree < n
  pr : F[X] →ₗ[F] F[X]
  pr_deg : ∀ g, (pr g).degree < k₀
  pr_fix : ∀ g : F[X], g.degree < k₀ → pr g = g

variable {F} {W J : Type} [Fintype W] [Fintype J] {μ k₀ : ℕ} (y : Layout F B J μ k₀)
/-- g(σ) in B[X]. -/
noncomputable def Layout.lift (g : F[X]) : B[X] := (g.comp y.σ).map (algebraMap F B)
/-- Component j of f. -/
noncomputable def Layout.cmp (f : B[X]) (j : J) : F[X] := y.rd (y.β j * f)
/-- The bit rows of the polynomials w: components, projected on degrees below k_0. -/
noncomputable def Layout.pp (w : W → B[X]) (i : W) (j : J) : F[X] := y.pr (y.cmp (w i) j)
/-- m = m_θ(σ). -/
noncomputable def Layout.m (θ : K) : B[X] := y.lift (minpoly F θ)
/-- R'_i = R_i + 𝖺_i m, with 𝖺_i = 0 off 𝓘 and m added at the row iM. -/
noncomputable def Layout.R' (𝓘 : Finset W) (iM : W) (γ : W → J → K) (θ : K) (a : 𝓘 → B) (i : W) : B[X] :=
  ∑ j, y.β j * y.lift (rep F θ (γ i j)) +
    C ((if h : i ∈ 𝓘 then a ⟨i, h⟩ else 0) + if i = iM then 1 else 0) * y.m θ

/-- Σ γ_ij w_ij in K[Y]. -/
noncomputable def comb (γ : W → J → K) (w : W → J → F[X]) : K[X] :=
  ∑ i, ∑ j, C (γ i j) * (w i j).map (algebraMap F K)

/-- What the proof uses of Φ; arith_inner proves it for the Γ, S, Ψ of the arithmetisation. Equation ι is lhs ι w = y ι,
c0 is the grid sum of Ψ, γ and γ0 give w(r) and w⁰(r) (0 on free components and masks), fin is
the right side of the fourth check. -/
structure Inner (F K W J I V : Type) [Field F] [Field K] [Algebra F K] [Fintype W] [Fintype J]
    [Fintype I] (dl : ℕ) where
  D : Fin 3 → Finset K
  dg : Fin 3 → ℕ
  lam : I → V →₀ ℕ
  monos : Monos lam dl
  lhs : I → (W → J → F[X]) → K
  y : I → K
  c0 : (W → J → F[X]) → K
  Φ : (W → J → F[X]) → (V → K) → K → K → K → K
  γ : K × K × K → W → J → K
  γ0 : K × K × K → W → J → K
  fin : (V → K) → K × K × K → K[X] → K[X] → K
  deg0 : ∀ w l b c, ∃ P : K[X], P.natDegree ≤ dg 0 ∧ ∀ a, P.eval a = Φ w l a b c
  deg1 : ∀ w l a c, ∃ P : K[X], P.natDegree ≤ dg 1 ∧ ∀ b, P.eval b = Φ w l a b c
  deg2 : ∀ w l a b, ∃ P : K[X], P.natDegree ≤ dg 2 ∧ ∀ c, P.eval c = Φ w l a b c
  grid : ∀ w l, ∑ a ∈ D 0, ∑ b ∈ D 1, ∑ c ∈ D 2, Φ w l a b c = c0 w + ∑ ι, monv (lam ι) l * lhs ι w
  last : ∀ w l r, Φ w l r.1 r.2.1 r.2.2 = fin l r (comb (γ r) w) (comb (γ0 r) w)

variable {I V : Type} [Fintype I] {dl : ℕ} (n : Inner F K W J I V dl)
/-- The rows are a witness. -/
def Inner.Wit (w : W → J → F[X]) : Prop := ∀ ι, n.lhs ι w = n.y ι

/-- The checks of the verifier. -/
structure Checks (l : V → K) (P₁ P₂ P₃ : K[X]) (r : K × K × K) (v v₀ : K[X]) (θ ξ : K) (z : B[X]) :
    Prop where
  d1 : P₁.natDegree ≤ n.dg 0
  d2 : P₂.natDegree ≤ n.dg 1
  d3 : P₃.natDegree ≤ n.dg 2
  dv : v.degree < k₀
  dv0 : v₀.degree < k₀
  dz : z.degree < (μ * k₀ + finrank F K * μ : ℕ)
  c1 : ∑ a ∈ n.D 0, P₁.eval a = ∑ ι, monv (n.lam ι) l * n.y ι
  c2 : ∑ b ∈ n.D 1, P₂.eval b = P₁.eval r.1
  c2' : ∑ c ∈ n.D 2, P₃.eval c = P₂.eval r.2.1
  c3 : P₃.eval r.2.2 = n.fin l r v v₀
  c4 : aeval θ (y.rd z) = (v + C ξ * v₀).eval θ
end Rest

/-! ## The points -/
/-- A t-subset of the strata and a point of each stratum. -/
abbrev Coin7 (St Pt : Type) (t : ℕ) := {T : Finset St // #T = t} × (St → Pt)

/-- All opened points lie in G. -/
def Opens {B St Pt : Type} {t : ℕ} (pt : St × Pt ↪ B) (c : Coin7 St Pt t) (G : B → Prop) : Prop :=
  ∀ a ∈ c.1.1, G (pt (a, c.2 a))

/-- A draw whose law is at most fac times the uniform one. -/
def Near {Ω α : Type} [Fintype Ω] [Fintype α] (draw : Ω → α) (fac : ℝ) : Prop :=
  ∀ a, Pr (fun o => draw o = a) ≤ fac / Fintype.card α

/-! ## Column knowledge for the protocol -/
section Know
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [Fintype B] [Fintype K] [Fintype W] [Fintype V] [Fintype J] [Fintype I] [Fintype V']
  [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
  (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
  (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)

/-- The coin of round 6: θ, ξ, π_0 and 𝖺. -/
abbrev Coin6 (F B K : Type) [Field F] [Field K] [Algebra F K] {W : Type} (𝓘 : Finset W) (s : ℕ) :=
  (Theta F K × K × (Fin s → K)) × (𝓘 → B)

/-- The test for the prefix (o, η, r, c, z). -/
def Agr (o : Coin1 K V s) (η : Rg o.1) (r : K × K × K) (c : Coin6 F B K 𝓘 s) (z : B[X]) (a : B)
    (u : W → B) : Prop :=
  Agrees (AdjoinRoot.root _) (x.ψ o) η (y.m c.1.1.1)
    (y.R' 𝓘 iM (n.γ r + c.1.2.1 • n.γ0 r) c.1.1.1 c.2) (piOf τ o.1 c.1.2.2) z a u

/-- Column knowledge with errors ε 1, …, ε 7. For every oracle U, off bad sets that read only
earlier data, η names rows w, and for every z and EVERY set 𝒜 of columns: if the accepted last coins
that open only columns of 𝒜 have density above ε 7, then
* pp w is a witness, and at least As columns of 𝒜 agree;
* any agreeing columns u|T at points of the domain, among which those equal to U outnumber the others by
  Δ, decode to w (with u = U and T ⊆ 𝒜 this is column knowledge in its plain form);
* z div m = Y₀ + Σ 𝖺_i w_i, where Y₀ does not read 𝖺. -/
def Knows (As p e : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ U : B → W → B, Off (ε 1) fun o : Coin1 K V s =>
  ∀ η : Rg o.1, ∃ w : W → B[X], Off (ε 2) fun l : V' → K =>
  ∀ P₁ : K[X], Off (ε 3) fun r₁ : {r // r ∉ n.D 0} =>
  ∀ P₂ : K[X], Off (ε 4) fun r₂ : {r // r ∉ n.D 1} =>
  ∀ P₃ : K[X], Off (ε 5) fun r₃ : {r // r ∉ n.D 2} =>
  ∀ v v₀ : K[X], ∃ Y₀ : Theta F K × K × (Fin s → K) → B[X], Off (ε 6) fun c : Coin6 F B K 𝓘 s =>
  ∀ (z : B[X]) (𝒜 : Finset B),
    ε 7 < Pr (fun ω => Checks y n l P₁ P₂ P₃ (r₁, r₂, r₃) v v₀ c.1.1.1 c.1.2.1 z ∧
      Opens pt (draw ω) fun a => a ∈ 𝒜 ∧ Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a)) →
    n.Wit (y.pp w) ∧
    As ≤ #{a ∈ univ.map pt | a ∈ 𝒜 ∧ Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a)} ∧
    (∀ T ⊆ univ.map pt, ∀ u : B → W → B, (∀ a ∈ T, Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (u a)) →
      #{a ∈ T | u a ≠ U a} + Delta (μ * k₀) p e ≤ #{a ∈ T | u a = U a} → Decodes (μ * k₀) p e T u w) ∧
    z /ₘ y.m c.1.1.1 = Y₀ c.1 + ∑ i : 𝓘, c.2 i • w i

/-- The errors of the main theorem. -/
noncomputable def errs (Q q ℓ b g s dd dl μ k₀ t As mm : ℕ) (dg m : Fin 3 → ℕ) (ε' nθ fac : ℝ) : ℕ → ℝ
  | 1 => epsLong Q ℓ (μ * k₀ + b * g * μ) As mm ε' (colN q dd s (μ * k₀ + 2 * (b * g * μ) + 2 * mm))
  | 2 => dl / q
  | 3 => dg 0 / (q - m 0 : ℝ)
  | 4 => dg 1 / (q - m 1 : ℝ)
  | 5 => dg 2 / (q - m 2 : ℝ)
  | 6 => eps6 Q q ℓ k₀ μ As mm b g ε' nθ
  | 7 => fac * eps7 ℓ As t
  | _ => 0
end Know

/-- The size conditions: i_0 ≥ 2g (16), Δ ≤ A, and C(ℓ,e) Q^(-e) ≤ 2/q (e = 34). -/
structure Sizes (Q q ℓ b g μ k₀ As mm e : ℕ) : Prop where
  hg : 2 ≤ g
  hμ : 1 ≤ μ
  i0 : μ * k₀ + b * g * μ + mm + 2 * g ≤ As
  hΔ : Delta (μ * k₀) (2 * g - 1) e ≤ As
  he : ℓ.choose e * q ≤ 2 * Q ^ e

/-- A parameter set over F_2 ⊂ F_(2^16) ⊂ F_(2^128) on ℓ points. ε' = ep / 2^140; the bits of ε_1, ε_6, ε_7
are in thousandths; the draw of points is within a factor 1 + 2^(-fb) of uniform. -/
structure Row where
  (μ k₀ dd t As ρ s ep b1 b6 b7 ℓ fb : ℕ)

/-- 2^(-b/1000). -/
noncomputable def bits (b : ℕ) : ℝ := 2 ^ (-(b / 1000 : ℝ))

/-- The inequalities of a row; ε_7 carries the factor 1 + 2^(-fb) of the draw. -/
structure Row.Holds (r : Row) : Prop where
  sizes : Sizes (2 ^ 16) (2 ^ 128) r.ℓ 16 8 r.μ r.k₀ r.As (r.ρ - 1) 34
  pos : 0 < r.ρ ∧ 0 < r.ep ∧ 0 < r.s
  hide : 2 * r.s + r.t ≤ r.μ * r.k₀
  e1 : epsLong (2 ^ 16) r.ℓ (r.μ * r.k₀ + 16 * 8 * r.μ) r.As (r.ρ - 1) (r.ep / 2 ^ 140)
    (colN (2 ^ 128) r.dd r.s (r.μ * r.k₀ + 2 * (16 * 8 * r.μ) + 2 * (r.ρ - 1))) ≤ bits r.b1
  e6 : eps6 (2 ^ 16) (2 ^ 128) r.ℓ r.k₀ r.μ r.As (r.ρ - 1) 16 8 (r.ep / 2 ^ 140) (2 ^ 128 - 2 ^ 64) ≤
    bits r.b6
  e7 : (1 + 1 / 2 ^ r.fb) * eps7 r.ℓ r.As r.t ≤ bits r.b7

/-- The errors of a row. -/
noncomputable def Row.errs (r : Row) (dg m : Fin 3 → ℕ) : ℕ → ℝ
  | 1 => bits r.b1
  | 2 => 1 / 2 ^ 125
  | 3 => dg 0 / (2 ^ 128 - m 0 : ℝ)
  | 4 => dg 1 / (2 ^ 128 - m 1 : ℝ)
  | 5 => dg 2 / (2 ^ 128 - m 2 : ℝ)
  | 6 => bits r.b6
  | 7 => bits r.b7
  | _ => 0
end ClaimLayer
