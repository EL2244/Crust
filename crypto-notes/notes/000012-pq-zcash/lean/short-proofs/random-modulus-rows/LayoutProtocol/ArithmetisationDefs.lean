import LayoutProtocol.ProtocolDefs
/-!
# Definitions: the arithmetisation; the test of the verifier; draws
-/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer

/-! ## The arithmetisation -/
/-- Coordinate i of a point of K³. -/
def co {K : Type} (r : K × K × K) : Fin 3 → K := ![r.1, r.2.1, r.2.2]

/-- Cells range over D_1 × D_2 × D', D_3 = D' ∪ {ν}. A bit row is a component (i, j) of an oracle row;
cell a names the row of the cell a (none: fixed to 0). wN, wQ0, wQ i e name the bit rows of the wide rows
N, Q⁰, Q^(i,e+1). ent n and ent0 i d read entries of a vector, given as a polynomial in Y: any K-linear
forms. S are the symbols, c the public rows, Γ ι a and y ι the equations. -/
structure Arith (K W J I V N N' Sy Bx : Type) [Field K] (dl : ℕ) where
  D : Fin 3 → Finset K
  three : ∀ i, 3 ≤ #(D i)
  ν : K
  hν : ν ∈ D 2
  o : Fin 3 → K
  ho : ∀ i, o i ∈ D i
  cell : K × K × K → Option (W × J)
  ζ : Bx → K
  wN : Bx → W × J
  wQ0 : Bx → W × J
  wQ : Fin 3 → Fin 5 → Bx → W × J
  ent : N → K[X] →ₗ[K] K
  ent0 : Fin 3 → ℕ → K[X] →ₗ[K] K
  S : Sy → MvPolynomial (N ⊕ N') K
  S_deg : ∀ s, (S s).totalDegree ≤ 4
  c : K × K × K → N' → K
  Γ : I → K × K × K → Sy → K
  y : I → K
  lam : I → V →₀ ℕ
  monos : Monos lam dl

namespace Arith
variable {F K W J I V N N' Sy Bx : Type} [Field F] [Field K] [Algebra F K] [Fintype W] [Fintype J]
  [Fintype I] [Fintype Sy] [Fintype Bx] {dl : ℕ} (a : Arith K W J I V N N' Sy Bx dl)

/-- D_1 × D_2 × D'. -/
noncomputable def cells : Finset (K × K × K) := a.D 0 ×ˢ a.D 1 ×ˢ (a.D 2).erase a.ν
/-- L_x(z) on D_i. -/
noncomputable def Lg (i : Fin 3) (x z : K) : K := (Lagrange.basis (a.D i) id x).eval z
/-- ∏ L_(p_i)(Z_i). -/
noncomputable def L3 (p r : K × K × K) : K := ∏ i, a.Lg i (co p i) (co r i)
/-- A bit row, read over K. -/
noncomputable def row (K : Type) [Field K] [Algebra F K] (w : W → J → F[X]) (p : W × J) : K[X] :=
  (w p.1 p.2).map (algebraMap F K)
/-- w_p. -/
noncomputable def cellRow (w : W → J → F[X]) (p : K × K × K) : K[X] := (a.cell p).elim 0 (row K w)
/-- The wide row Σ ζ_b N_b. -/
noncomputable def wide (w : W → J → F[X]) (p : Bx → W × J) : K[X] := ∑ b, a.ζ b • row K w (p b)
/-- w(Z). -/
noncomputable def wZ (w : W → J → F[X]) (r : K × K × K) : K[X] :=
  ∑ p ∈ a.cells, a.L3 p r • a.cellRow w p + a.Lg 2 a.ν (co r 2) • a.wide w a.wN
/-- w⁰(Z). -/
noncomputable def w0Z (w : W → J → F[X]) (r : K × K × K) : K[X] :=
  a.wide w a.wQ0 + ∑ i, ∑ e : Fin 5, co r i ^ ((e : ℕ) + 1) • a.wide w (a.wQ i e)
/-- Ψ(Z; v). -/
noncomputable def Ψ (r : K × K × K) (v : K[X]) : K :=
  ∑ i, (∏ i' ∈ univ.erase i, a.Lg i' (a.o i') (co r i')) *
    ∑ d ∈ range (#(a.D i) - 1), co r i ^ (5 * d) * a.ent0 i d v
/-- S(v, c). -/
noncomputable def sym (v : K[X]) (c : N' → K) (s : Sy) : K :=
  MvPolynomial.eval (Sum.elim (fun n => a.ent n v) c) (a.S s)
/-- Γ(Z). -/
noncomputable def ΓZ (l : V → K) (r : K × K × K) (s : Sy) : K :=
  ∑ p ∈ a.cells, a.L3 p r * ∑ ι, monv (a.lam ι) l * a.Γ ι p s
/-- c(Z). -/
noncomputable def cZ (r : K × K × K) (n : N') : K := ∑ p ∈ a.cells, a.L3 p r * a.c p n
/-- The right side of the final check: ⟨Γ(r), S(v, c(r))⟩ + Ψ(r; v_0). -/
noncomputable def fin (l : V → K) (r : K × K × K) (v v₀ : K[X]) : K :=
  ∑ s, a.ΓZ l r s * a.sym v (a.cZ r) s + a.Ψ r v₀
/-- The left side of equation ι: Σ_p ⟨Γ^ι_p, S(w_p, c_p)⟩. -/
noncomputable def lhs (ι : I) (w : W → J → F[X]) : K :=
  ∑ p ∈ a.cells, ∑ s, a.Γ ι p s * a.sym (a.cellRow w p) (a.c p) s
/-- The coefficient of the bit row (i, j) in a wide row. -/
noncomputable def γw (p : Bx → W × J) (i : W) (j : J) : K := ∑ b, if p b = (i, j) then a.ζ b else 0
/-- The coefficient of the bit row (i, j) in w(r); 0 if it is free. -/
noncomputable def γ (r : K × K × K) (i : W) (j : J) : K :=
  ∑ p ∈ a.cells, (if a.cell p = some (i, j) then a.L3 p r else 0) + a.Lg 2 a.ν (co r 2) * a.γw a.wN i j
/-- The coefficient of the bit row (i, j) in w⁰(r). -/
noncomputable def γ0 (r : K × K × K) (i : W) (j : J) : K :=
  a.γw a.wQ0 i j + ∑ i', ∑ e : Fin 5, co r i' ^ ((e : ℕ) + 1) * a.γw (a.wQ i' e) i j

/-- n is the inner argument of a, with d_i = 5(m_i - 1). -/
structure Gives (n : Inner F K W J I V dl) : Prop where
  D : n.D = a.D
  dg : ∀ i, n.dg i = 5 * (#(a.D i) - 1)
  lam : n.lam = a.lam
  y : n.y = a.y
  lhs : n.lhs = a.lhs
  γ : n.γ = a.γ
  γ0 : n.γ0 = a.γ0
  fin : n.fin = a.fin
  Φ : ∀ w l r, n.Φ w l r.1 r.2.1 r.2.2 = a.fin l r (a.wZ w r) (a.w0Z w r)
  c0 : ∀ w, n.c0 w = ∑ r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2, a.Ψ r (a.w0Z w r)
end Arith

/-! ## The test (signs as in any characteristic) -/
section Spec
variable {B K W L G V : Type} [Field B] [Field K] [Algebra B K] [Fintype W] {s dd : ℕ}

/-- Σ c_j X_j for a family X_j over B. -/
noncomputable def grad (Xs : Fin s → B[X]) (c : Fin s → K) : K[X] := ∑ j, C (c j) * (Xs j).map (algebraMap B K)

/-- psi_a, which is 1 for group 0. -/
noncomputable def First.psi (x : First B K W L G V s dd) (o : Coin1 K V s) (a : Option G) : K[X] :=
  a.elim 1 fun a => grad x.Xb fun j => monv (x.mon a) (o.2 j)

/-- The test at the point a on the column u. hi is division by N, Sh is S^, gam = hi(M S^),
varpi_g = hi(psi_g S^), beta = gam(a)/M(a), W_g = psi_g(a) beta - varpi_g(a), and
om = Σ_g W_g U^_g - beta y(a), the sum being written row by row. -/
def SpecTest (x : First B K W L G V s dd) (o : Coin1 K V s) (τ : K →ₗ[B] B) (N Sh y : K[X]) (m : B[X])
    (R' : W → B[X]) (z : B[X]) (a : B) (u : W → B) : Prop :=
  let ev : K[X] → K := eval (algebraMap B K a)
  let β := ev (Mod o.1 * Sh /ₘ N) / ev (Mod o.1)
  let Wg := fun g => ev (x.psi o g) * β - ev (x.psi o g * Sh /ₘ N)
  ev (Mod o.1) ≠ 0 ∧ z.eval a = ∑ i, (R' i).eval a * u i +
    m.eval a * τ (∑ i, Wg (x.num i).1 * (u i • x.κ (x.num i).2) - β * ev y)

/-- The shift m τ pp(y π_0 / 𝓜). -/
noncomputable def shift (τ : K →ₗ[B] B) (c π₀ : Fin s → K) (y : K[X]) (m : B[X]) : B[X] :=
  m * piX τ (pol π₀ * y /ₘ Mod c)
end Spec

/-! ## Drawing the unopened strata -/
section Draw
variable {St Wd : Type} [Fintype St] [Fintype Wd]

/-- u strata chosen one after the other, a word each; a step may read the earlier choices. -/
def chosen (step : List St → Wd → St) : (u : ℕ) → (Fin u → Wd) → List St
  | 0, _ => []
  | u + 1, w => step (chosen step u (Fin.tail w)) (w 0) :: chosen step u (Fin.tail w)

/-- Each step picks a new stratum, none with more than f times the uniform chance. -/
def Picks (step : List St → Wd → St) (f : ℝ) : Prop :=
  ∀ h : List St, h.Nodup → h.length < Fintype.card St →
    (∀ w, step h w ∉ h) ∧ ∀ a, Pr (fun w => step h w = a) ≤ f / (Fintype.card St - h.length : ℕ)

/-- en h lists the strata that are not in h, in any order (Fisher-Yates keeps such a list). -/
def Lists (en : List St → ℕ → St) : Prop :=
  ∀ h : List St, h.Nodup → Set.InjOn (en h) {i | i < Fintype.card St - h.length} ∧
    ∀ i < Fintype.card St - h.length, en h i ∉ h
end Draw
end ClaimLayer
