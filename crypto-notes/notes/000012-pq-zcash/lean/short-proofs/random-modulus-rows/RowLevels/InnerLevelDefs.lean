import FoldTower.TowerDefinitions
/-!
# Definitions for the inner levels

Pr, Proto, RBR, Complete, Split, cubeRounds, eqw, poly are the shared protocol definitions; Code, Tab,
fold, slope, fit, Has, move, rest, Kills, JJ, cc, eta those of the folding definitions. The error of a round is the
label of its coin; RBR gives each coin a bad set that reads only the prefix. Signs are written for any
characteristic.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds
open PolyMultLevels FoldTowerTests

section Switch
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

/-- Σ_(i<n) s_i^(q_0^i). -/
def tot (q₀ n : ℕ) (s : ℕ → F) : F := ∑ i ∈ range n, s i ^ q₀ ^ i

/-- The switch for n = 2^m: the weights s_i on the table, the value v. With a^(q_0^n) = a, the power q_0^(-2i)
is q_0^(n-2i). It ends in one linear claim. -/
noncomputable def switch : (m q₀ : ℕ) → (ℕ → Dual F V) → F → Proto (Dual F V × F)
  | 0, _, s, v => .done (s 0, v)
  | m + 1, q₀, s, v => .send F fun v₁ => .coin (1 / Fintype.card F) F fun ς =>
      switch m (q₀ ^ 2) (fun i => s (2 * i) + ς ^ q₀ ^ (2 ^ (m + 1) - 2 * i) • s (2 * i + 1))
        (v - v₁ ^ q₀ + ς * v₁)

/-- The first weights: s_i = ⟨Σ_j e*_j Ψ_j^(q_0^(-i)), φ⟩. -/
noncomputable def firstW {X J : Type} [Fintype X] [Fintype J] (q₀ n : ℕ) (es : J → F) (Ψ : J → X → F)
    (i : ℕ) : Dual F (X → F) := ∑ x, (∑ j, es j * Ψ j x ^ q₀ ^ (n - i)) • LinearMap.proj x
end Switch

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

/-- The data of an inner level. c.Dom is the set of found columns; co reads the row of a polynomial;
Z is F°, or any set of generators. -/
structure Lvl (B F : Type) [Field B] [Field F] [Algebra B F] where
  c : Code B F
  (ν μ H e τ' : ℕ)
  σ : Split B B (Fin ν → Bool) μ
  hk : c.k = μ * H
  co : F[X] →ₗ[F] c.Row
  hco : ∀ g, co (c.poly g) = g
  Z : Finset F
  hZ : ∀ ζ ∈ Z, IsGenerator B ζ

/-- a^(Q^i). -/
def conj (B : Type) [Fintype B] (i : ℕ) (a : F) : F := a ^ Fintype.card B ^ i

/-- m = Π_i (Y - ζ^(Q^i)). -/
noncomputable def mz (B : Type) [Field B] [Algebra B F] [Fintype B] (ζ : F) : F[X] :=
  ∏ i ∈ range (finrank B F), (X - C (conj B i ζ))

/-- Tr on coefficients. -/
noncomputable def trX (B : Type) [Field B] [Algebra B F] (P : F[X]) : B[X] :=
  P.sum fun n a => monomial n (Algebra.trace B F a)

namespace Lvl
variable (l : Lvl B F) {τ : ℕ}

/-- Λ = m̂(σ)/m̂(ζ) + m(σ) Z, m̂ = m/(Y - ζ). -/
noncomputable def Lam (ζ : F) (Z : Fin l.e → F) : F[X] :=
  (C ((mz B ζ /ₘ (X - C ζ)).eval ζ)⁻¹ * (mz B ζ /ₘ (X - C ζ))).comp (l.σ.sg.map (algebraMap B F)) +
    (mz B ζ).comp (l.σ.sg.map (algebraMap B F)) * poly Z

/-- N_1 = k + 4μ + e - 1. -/
noncomputable def N₁ : ℕ := l.c.k + finrank B F * l.μ + l.e - 1

/-- The part g ↦ ω(X_u g(σ)) of a claim ω on rows. -/
noncomputable def part (ω : Dual F l.c.Row) (u : Fin l.ν → Bool) : Dual F F[X] :=
  ω ∘ₗ l.co ∘ₗ LinearMap.mulLeft F ((l.σ.b u : B[X]).map (algebraMap B F)) ∘ₗ
    (aeval (l.σ.sg.map (algebraMap B F))).toLinearMap

/-- The value of a row at the cell coordinates z, as a linear form. -/
def extD (z : Fin l.c.ν → F) : Dual F l.c.Row := (∑ b, eqw z b • LinearMap.proj b) ∘ₗ l.c.cells

structure End where
  claim : Dual F l.c.Row × F
  χ : Fin l.τ' → F
  p : Fin l.τ' → ℕ → F
  out : (Fin l.ν → F) × Dual F F[X] × F
  h : F[X]
  ζ : F
  Z : Fin l.e → F

/-- After the last fold: p; independent weights that merge the moved values with the claim; ν sum rounds;
h; then ζ and Z in one draw. -/
noncomputable def tail (ε₈ : ℝ≥0) (z : Fin τ → Fin l.c.ν → F) (vals : Fin τ → F)
    (claim : Dual F l.c.Row × F) (χ : Fin l.τ' → l.Z) : Proto l.End :=
  .send (Fin l.τ' → ℕ → F) fun p => .coin (1 / Fintype.card F) (Fin τ → F) fun γ =>
  (cubeRounds l.ν (l.part (claim.1 + ∑ t, γ t • l.extD (z t))) (claim.2 + ∑ t, γ t * vals t)).bind fun o =>
  .send (degreeLT F l.H) fun h => .coin ε₈ (l.Z × (Fin l.e → F)) fun a =>
  .done ⟨claim, fun j => χ j, p, o, h, a.1, a.2⟩

/-- Folds with slopes. The claim on the folded row may be any function of the last fold coin that is fixed
before it; χ is drawn with that coin. -/
noncomputable def folds (εf εχ ε₈ : ℝ≥0) : {h : ℕ} → l.c.Pts τ (h + 1) → (v s : Fin τ → F) →
    Proto ((Fin (h + 1) → F) × l.End)
  | 0, z, v, s => .send (F → Dual F l.c.Row × F) fun cl =>
      .coin (εf + εχ) (F × (Fin l.τ' → l.Z)) fun a =>
      (l.tail ε₈ (fun t => (z t).2) (l.c.move z v s a.1) (cl a.1) a.2).bind fun o => .done (![a.1], o)
  | _ + 1, z, v, s => .coin εf F fun y => .send (Fin τ → F) fun s' =>
      (folds εf εχ ε₈ (l.c.rest z) (l.c.move z v s y) s').bind fun o => .done (Fin.cons y o.1, o.2)

variable {l}
/-- The found columns that pass: G(x) = Tr(Λ(x) W(x)). -/
noncomputable def End.pass (o : l.End) (W : l.c.Dom → F) (G : B[X]) : Finset l.c.Dom :=
  {x | G.eval x.1 = Algebra.trace B F (ev (l.Lam o.ζ o.Z) x * W x)}

/-- The test on h. -/
def End.Test (o : l.End) : Prop := o.out.2.1 o.h = o.out.2.2

/-- The final equations at Φ and at the χ_j; Q^(-i) is Q^(4-i). -/
def End.Eqs (o : l.End) (G : B[X]) : Prop :=
  G.degree < l.N₁ ∧ ∑ u, eqw o.out.1 u * aeval o.ζ (l.σ.cmp G u) = o.h.eval o.ζ ∧
  ∀ j, aeval (o.χ j) G = ∑ i ∈ range (finrank B F),
    conj B (finrank B F - i) ((l.Lam o.ζ o.Z).eval (conj B i (o.χ j)) * o.p j i)

variable (l)
/-- Λ_0: the tables that fit a columns and have the values and the first slopes. -/
def Lam0 {h : ℕ} (a : ℕ) (U : l.c.Oracle (h + 1)) (z : l.c.Pts τ (h + 1)) (v s : Fin τ → F) :
    Set (Tab (h + 1) l.c.Row) :=
  {φ | a ≤ #(l.c.fit φ U) ∧ l.c.Has z v φ ∧ l.c.Has (l.c.rest z) s (slope l.c.lag φ)}
end Lvl

/-- The integer conditions on an inner level; c = [F:B] = 4. -/
structure Cond (Q q c ℓ k μ e R As a j j₁ D : ℕ) : Prop where
  hc : 2 ≤ c
  he : c ≤ e
  hD : 1 ≤ D ∧ D ≤ q
  hℓ : As ≤ ℓ
  ha : a + (j₁ + R * j) ≤ As
  hk : k + 2 * (j₁ + R * j) ≤ As
  hN : k + c * μ + e - 1 ≤ As
  hJ : q * ℓ.choose e ≤ Q ^ e * (j₁ + 1).choose e
  J0 : ℓ * (k - 1) < a ^ 2
  J1 : ℓ * (k + c * μ + e - 1 - 1) < As ^ 2
  J2 : ℓ * (k + c * μ + 2 * (c - 1) - 1) < (As - j₁) ^ 2

/-- η + η_1, for samples that kill a nonzero table with chance κ. -/
noncomputable def errS (q ℓ k R a D : ℕ) (κ : ℝ≥0) : ℝ≥0 :=
  eta q (JJ ℓ k a) D R κ + ((q * JJ ℓ k a : ℝ≥0) / D) ^ 3 * κ
/-- (D + c)/q + η. -/
noncomputable def errF (q ℓ k R a j D : ℕ) (κ : ℝ≥0) : ℝ≥0 :=
  (D + cc ℓ (a + j) j : ℕ) / q + eta q (JJ ℓ k a) D R κ
/-- The error for χ; nZ = |F°|. -/
noncomputable def errX (q c nZ ℓ k μ e τ' As j₁ : ℕ) (ε' ε'' : ℝ≥0) : ℝ≥0 :=
  ((k + c * μ + e - 1 + c * (c * μ + e) : ℕ) / nZ) ^ τ' *
    ((q * JJ ℓ (k + c * μ + 2 * (c - 1)) (As - j₁)) ^ 2 + (JJ ℓ (k + c * μ + e - 1) As / ε') ^ (c + 1) / ε'')
/-- The error of the rounds before the final equations. -/
noncomputable def errRounds (q c nZ H τ' : ℕ) (ε' ε'' : ℝ≥0) : ℝ≥0 :=
  ε' + ε'' + 2 / q + (c * τ' + H + 2 * c - 2 : ℕ) / nZ
end BlockRowFolds
