import LayoutProtocol.ArithmetisationDefs
/-! # The honest prover of the protocol: rows, coins and the view -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer
/-- An oracle row holds cells, or wide rows, or is f', a mask of group 0, or zero. -/
inductive Kind | cell | wide | prime | mask | zero

variable {F B K W L G V J I V' N N' Sy Bx E : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype Sy] [Fintype Bx] [Fintype E] {s dd dl μ k₀ t' : ℕ}

/-- The places of the wide rows N, Q⁰, Q^(i,e+1). -/
def Arith.slot (a : Arith K W J I V' N N' Sy Bx dl) : Option (Option (Fin 3 × Fin 5)) × Bx → W × J
  | (none, b) => a.wN b
  | (some none, b) => a.wQ0 b
  | (some (some q), b) => a.wQ q.1 q.2 b

/-- The layout of the honest rows. b j is e_u X^p, dual to the components; ph0 u is (u, 0); H is the set of
entries below t'; bs i d is the basis element of entry (i, d); N_0 = N_(b₀) sits alone in f', at a place
whose β is constant (p = μ - 1). -/
structure Plan (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (a : Arith K W J I V' N N' Sy Bx dl)
    (E : Type) (t' : ℕ) where
  e : Basis E F B
  b : J → B[X]
  b_deg : ∀ j, (b j).degree < μ
  dual : ∀ j j', y.cmp (b j) j' = if j = j' then 1 else 0
  ph0 : E → J
  b_ph0 : ∀ u, b (ph0 u) = C (e u)
  ζ : Basis Bx F K
  hζ : a.ζ = ζ
  b₀ : Bx
  kind : W → Kind
  mask : ∀ i, kind i = .mask ↔ (x.num i).1 = none
  masks : ∀ l, ∃ i, x.num i = (none, l)
  prime : ∀ i, kind i = .prime ↔ i = (a.wN b₀).1
  top : (y.β (a.wN b₀).2).natDegree = 0
  cells : ∀ p q, a.cell p = some q → kind q.1 = .cell
  own : Function.Injective a.slot
  wide : ∀ q ≠ (none, b₀), kind (a.slot q).1 = .wide
  phase : ∀ q u, (a.slot q).2 ≠ ph0 u
  ht : t' ≤ k₀
  noH : ∀ n (v : K[X]), v.degree < t' → a.ent n v = 0
  bs : Fin 3 → ℕ → F[X]
  bs_deg : ∀ i, ∀ d < #(a.D i) - 1, (bs i d).degree < k₀
  bs_dual : ∀ i, ∀ d < #(a.D i) - 1, ∀ i', ∀ d' < #(a.D i') - 1,
    a.ent0 i d ((bs i' d').map (algebraMap F K)) = if i' = i ∧ d' = d then 1 else 0

variable {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {a : Arith K W J I V' N N' Sy Bx dl}
  (P : Plan x y a E t')

/-- The vectors on range i. -/
noncomputable def Plan.range (i : Fin 3) : Submodule F F[X] := Submodule.span F (P.bs i '' {d | d < #(a.D i) - 1})

/-- The honest coins, as rows: H in all components of rows with cells; N, f', masks and phases 0 of wide rows
free; Q^(i,e) on range i, Q⁰ on all ranges; other bits 0; the grid sum of Ψ is 0. -/
structure Plan.Coin (g : W → B[X]) : Prop where
  cell : ∀ i j, P.kind i = .cell → (y.cmp (g i) j).degree < t'
  zero : ∀ i, P.kind i = .zero → g i = 0
  other : ∀ i j, P.kind i = .wide → (∀ u, j ≠ P.ph0 u) → (∀ q, a.slot q ≠ (i, j)) → y.cmp (g i) j = 0
  q0 : ∀ b, y.cmp (g (a.wQ0 b).1) (a.wQ0 b).2 ∈ ⨆ i, P.range i
  q : ∀ i e b, y.cmp (g (a.wQ i e b).1) (a.wQ i e b).2 ∈ P.range i
  sum : ∑ r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2, a.Ψ r (a.w0Z (fun i => y.cmp (g i)) r) = 0

/-- The prover's tape: uniform among rows of degree below k that are coins. -/
abbrev Plan.Tape := {M : W → Fin (μ * k₀) → B // P.Coin fun i => pol (M i)}

/-- f holds a witness, in the rows with cells. -/
structure Plan.Holds (n : Inner F K W J I V' dl) (f : W → B[X]) : Prop where
  deg : ∀ i, (f i).degree < (μ * k₀ : ℕ)
  off : ∀ i, P.kind i ≠ .cell → f i = 0
  wit : n.Wit (y.pp f)

/-- Rows from which the simulator starts, given λ and r: no witness is asked, only v_0 = 0 and one check. -/
structure Plan.Starts (n : Inner F K W J I V' dl) (l : V' → K) (r : K × K × K) (f : W → B[X]) : Prop where
  deg : ∀ i, (f i).degree < (μ * k₀ : ℕ)
  off : ∀ i, P.kind i = .zero → f i = 0
  v0 : comb (n.γ0 r) (y.pp f) = 0
  sum : n.c0 (y.pp f) + ∑ ι, monv (n.lam ι) l * n.lhs ι (y.pp f) = ∑ ι, monv (n.lam ι) l * n.y ι

/-- All honest messages and the columns opened on T, for the oracle rows f: P_1, P_2, P_3 (as functions on K),
v, v_0, and η, z, columns. -/
noncomputable def fullView (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
    (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (o : Coin1 K V s) (l : V' → K) (r : K × K × K)
    (c : Coin6 F B K 𝓘 s) (T : Finset B) (f : W → B[X]) :
    ((K → K) × (K → K) × (K → K)) × (K[X] × K[X]) × (Rg o.1 × B[X] × (T → W → B)) :=
  ((fun z => ∑ z₂ ∈ n.D 1, ∑ z₃ ∈ n.D 2, n.Φ (y.pp f) l z z₂ z₃, fun z => ∑ z₃ ∈ n.D 2, n.Φ (y.pp f) l r.1 z z₃,
      fun z => n.Φ (y.pp f) l r.1 r.2.1 z),
    (comb (n.γ r) (y.pp f), comb (n.γ0 r) (y.pp f)),
    view (AdjoinRoot.root _) (x.ψ o) (y.m c.1.1.1) (y.R' 𝓘 iM (n.γ r + c.1.2.1 • n.γ0 r) c.1.1.1 c.2)
      (piOf τ o.1 c.1.2.2) T f)
end ClaimLayer
