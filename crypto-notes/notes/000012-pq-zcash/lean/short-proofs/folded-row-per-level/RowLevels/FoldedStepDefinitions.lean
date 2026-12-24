import FoldTower.TowerDefinitions
/-! Definitions for folded_step_sound. In the intended instance B = K, θ = (1, 𝗒, 𝗒²), τ = word 0, Z = F°. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep
open PolyMultLevels
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype F] [AddCommGroup Rd] [Module F Rd] {ν μ : ℕ}

/-- What the opening rounds leave. -/
structure End (F Rd : Type) [Field F] [AddCommGroup Rd] [Module F Rd] (ν : ℕ) where
  χ : Fin 5 → F
  π : Fin 3 → Fin 5 → F
  out : (Fin ν → F) × Dual F (F[X] × Rd) × F
  h : F[X]
  ζ : F
  Z : Fin 4 → F

/-- χ; π; ν sum rounds for the claim Σ_u ω_u(f_u, p_u) = c, where p is the public table of the older riders;
h; then ζ and Z in one draw. -/
noncomputable def stepH (H : ℕ) (Z : Finset F) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (c : F) (ε₁ ε₂ : ℝ≥0) :
    Proto (End F Rd ν) :=
  .coin ε₁ (Fin 5 → Z) fun χ => .send (Fin 3 → Fin 5 → F) fun π => (cubeRounds ν ω c).bind fun o =>
  .send (degreeLT F H) fun h => .coin ε₂ (Z × (Fin 4 → F)) fun a => .done ⟨fun j => χ j, π, o, h, a.1, a.2⟩

/-- ψ_a = [θ_a](σ) + m z_a, z_a = Σ_l τ(Z_l θ_a) X_l. -/
noncomputable def psi (σ : Split B B (Fin ν → Bool) μ) (θ : Fin 3 → F) (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X])
    (ζ : F) (Z : Fin 4 → F) (a : Fin 3) : B[X] :=
  aeval σ.sg (rep B ζ (θ a)) + aeval σ.sg (minpoly B ζ) * ∑ l, C (τ (Z l * θ a)) * Xs l

variable {Dom : Finset B} (σ : Split B B (Fin ν → Bool) μ) (θ : Basis (Fin 3) B F) (τ : F →ₗ[B] B)
  (Xs : Fin 4 → B[X]) (V : Dom → F) (p : (Fin ν → Bool) → Rd)

/-- G is valid: it survives, Φ(G) = h(ζ), and the old claim holds on h and the older riders. -/
def End.Valid (o : End F Rd ν) (N As : ℕ) (G : B[X]) : Prop :=
  Survives (fun a x => θ.repr (V x) a) N As o.χ o.π (psi σ θ τ Xs o.ζ o.Z) G ∧
    ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u) = o.h.eval o.ζ ∧
    o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) = o.out.2.2

/-- The data of the next-table test. The next table T has an entry in B[Y] for each b of a cube, G = Σ_b cell_b(T_b); cellF and Φ
are cell and Φ over F; (val, v) is the value that names G (0, 0 if none); the old claim rides as Σ_b ra_b(rp_b), with
public entries rp_b in a module Rn: one product of two tables for Rn = F, several products for Rn = F^J. -/
structure Next (Rn : Type) [AddCommGroup Rn] [Module F Rn] (o : End F Rd ν) (n : ℕ) where
  cell : (Fin n → Bool) → B[X] → B[X]
  cellF : (Fin n → Bool) → F[X] →ₗ[F] F[X]
  cell_map : ∀ b g, cellF b (g.map (algebraMap B F)) = (cell b g).map (algebraMap B F)
  Φ : Dual F F[X]
  Φ_map : ∀ G : B[X], Φ (G.map (algebraMap B F)) = ∑ u, eqw o.out.1 u * aeval o.ζ (σ.cmp G u)
  val : Dual F F[X]
  v : F
  ra : (Fin n → Bool) → Dual F Rn
  rp : (Fin n → Bool) → Rn
  ride : ∑ b, ra b (rp b) = o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u)

variable {σ p} {Rn : Type} [AddCommGroup Rn] [Module F Rn] {o : End F Rd ν} {n t : ℕ} (x : Next σ p Rn o n)
/-- The next-table test: points and γ in one draw; the value, the pins, the points and h(ζ) join c with the weights
γ, γ², …, γ^(t+7); then sum rounds on the cube, the riders beside the table. -/
noncomputable def Next.test {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) (ε : ℝ≥0) :
    Proto ((Fin n → F) × Dual F (F[X] × Rn) × F) :=
  .coin ε (Q × F) fun c =>
  let q := c.1
  let γ := c.2
  let ψ := psi σ θ τ Xs o.ζ o.Z
  let W : Dual F F[X] := γ • x.val + ∑ j : Fin 5, γ ^ (2 + j : ℕ) • leval (o.χ j) +
    ∑ s : Fin t, γ ^ (7 + s : ℕ) • leval (algebraMap B F (pts q s)) + γ ^ (7 + t) • x.Φ
  cubeRounds n (fun b => (W ∘ₗ x.cellF b).coprod (x.ra b))
    (o.out.2.2 + γ * x.v + ∑ j : Fin 5, γ ^ (2 + j : ℕ) * ∑ a, aeval (o.χ j) (ψ a) * o.π a j +
      ∑ s : Fin t, γ ^ (7 + s : ℕ) * algebraMap B F (∑ a, ev (ψ a) (pts q s) * θ.repr (V (pts q s)) a) +
      γ ^ (7 + t) * o.h.eval o.ζ)
end FoldedRowStep
