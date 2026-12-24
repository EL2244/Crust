import Mathlib
/-!
# Definitions for the test, the challenge and block generators

Only definitions; the theorems are stated separately.
`W` indexes the rows (w = |W|) and `M` the coordinates of a row (m = |M|). `As` is the threshold A.
A random object is a function of a uniform element of a finite type.
-/
open Polynomial Finset Matrix
open scoped Classical
namespace PolyMultLevels

/-- Probability of the event `E` for a uniform element of the finite type `α`. -/
noncomputable def Pr {α : Type} [Fintype α] (E : α → Prop) : ℝ := #{a | E a} / Fintype.card α

/-- Mean of `f` over a uniform element of the finite type `α`. -/
noncomputable def Ex {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

variable {B K E : Type} [Field B] [Field K] [Field E] [Algebra B K] [Algebra B E]
variable {Dom : Finset B} {W M : Type} [Fintype W] {s e : ℕ}

/-! ## The test -/

/-- The value at a point `x` of the domain `Dom ⊆ B` of a polynomial over an extension `E` of `B`. -/
noncomputable def ev (P : E[X]) (x : Dom) : E := P.eval (algebraMap B E x)

/-- `V ∈ C_d(S)`: the word `V : Dom → E^M` is given on `S` by polynomials of degree below `d`. -/
def Fits (d : ℕ) (S : Finset Dom) (V : M → Dom → E) : Prop :=
  ∃ P : M → E[X], ∀ c, (P c).degree < d ∧ ∀ x ∈ S, V c x = ev (P c) x

/-- `S(g)`: the points where `g^(a) = U_0^(a) + ∑_i z_i^(a) U_i` for every repetition `a`. -/
noncomputable def agree (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (z : Fin s → W → K[X])
    (g : Fin s → M → K[X]) : Finset Dom :=
  {x | ∀ a c, ev (g a c) x = U₀ a c x + ∑ i, ev (z a i) x * algebraMap B K (U i c x)}

/-- For EVERY response `g` of degree below `N` and every `S ⊆ S(g)` with `|S| ≥ A`, `Concl S` holds. -/
def ForAllResponses (N As : ℕ) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B)
    (z : Fin s → W → K[X]) (Concl : Finset Dom → Prop) : Prop :=
  ∀ g : Fin s → M → K[X], (∀ a c, (g a c).degree < N) →
    ∀ S ⊆ agree U₀ U z g, As ≤ #S → Concl S

/-- `D V = P` on `S`, with `D ≠ 0`, `deg D ≤ r` and `deg P < k + r`, for a word `V : Dom → E^M`. -/
structure Frac (k r : ℕ) (S : Finset Dom) (V : M → Dom → E) (D : E[X]) (P : M → E[X]) : Prop where
  ne : D ≠ 0
  degD : D.natDegree ≤ r
  degP : ∀ c, (P c).degree < (k + r : ℕ)
  eq : ∀ c, ∀ x ∈ S, ev D x * V c x = ev (P c) x

/-- `D` is a denominator of the word `V` on `S`. -/
def Denom (k r : ℕ) (S : Finset Dom) (V : M → Dom → E) (D : E[X]) : Prop := ∃ P, Frac k r S V D P

/-- Every combination `∑ a_i U_i` with `a ∈ E^W` has a denominator on `S`. -/
def EachDenom (E : Type) [Field E] [Algebra B E] (k r : ℕ) (U : W → M → Dom → B) (S : Finset Dom) :
    Prop := ∀ a : W → E, ∃ D : E[X], Denom k r S (fun c x => ∑ i, a i * algebraMap B E (U i c x)) D

/-- One polynomial `D` over `B` is a denominator of all rows on `S`, with numerators over `B`. -/
def CommonDenom (k r : ℕ) (U : W → M → Dom → B) (S : Finset Dom) : Prop :=
  ∃ D : B[X], ∀ i, Denom k r S (U i) D

/-- The fractions `P_i / D` are the same for every common denominator. -/
def UniqueFrac (k r : ℕ) (U : W → M → Dom → B) (S : Finset Dom) : Prop :=
  ∀ (D D' : B[X]) (P P' : W → M → B[X]), (∀ i, Frac k r S (U i) D (P i)) →
    (∀ i, Frac k r S (U i) D' (P' i)) → ∀ i c, D * P' i c = D' * P i c

/-- `S` is consistent (one response, scalar rows): `S ⊆ S(g)` for some `g` of degree below `N`. -/
def Consistent (N : ℕ) (U₀ : Dom → K) (U : W → Dom → B) (z : W → K[X]) (S : Finset Dom) : Prop :=
  ∃ g : K[X], g.degree < N ∧ ∀ x ∈ S, ev g x = U₀ x + ∑ i, ev (z i) x * algebraMap B K (U i x)

/-- The conclusion of the basic theorem (one response, scalar rows), written out. For every response
`g` and every `S ⊆ S(g)` with `|S| ≥ A`, each `λ · U` has a denominator on `S`; and, if `hyp`,
`D U_i = P_i` on `S` for one denominator `D`, all over `B`, and the fractions are unique. -/
def Basic (E : Type) [Field E] [Algebra B E] (k r As : ℕ) (U₀ : Dom → K) (U : W → Dom → B)
    (z : W → K[X]) (hyp : Prop) : Prop :=
  ∀ g : K[X], g.degree < (k + r : ℕ) → ∀ S : Finset Dom, As ≤ #S →
    (∀ x ∈ S, ev g x = U₀ x + ∑ i, ev (z i) x * algebraMap B K (U i x)) →
    (∀ l : W → E, ∃ D P : E[X], D ≠ 0 ∧ D.natDegree ≤ r ∧ P.degree < (k + r : ℕ) ∧
      ∀ x ∈ S, ev D x * ∑ i, l i * algebraMap B E (U i x) = ev P x) ∧
    (hyp → ∃ D P, Frac k r S U D P ∧ ∀ D' P', Frac k r S U D' P' → ∀ i, D * P' i = D' * P i)

/-! ## What is asked of the challenge -/

/-- `X_0, …, X_(e-1)` is a basis of the polynomials of degree below `e`. -/
def IsBasis (Xb : Fin e → K[X]) : Prop := LinearIndependent K Xb ∧ ∀ j, (Xb j).degree < e

/-- `X_0, …, X_(e-1)` is the Lagrange basis of `e` distinct nodes of `K`. -/
def IsLagrange (Xb : Fin e → K[X]) : Prop :=
  ∃ node : Fin e → K, node.Injective ∧ ∀ j, Xb j = Lagrange.basis univ node j

/-- The group `𝒳_γ` of a splitting: the span of the basis polynomials `X_j` of class `γ`. -/
noncomputable def grp (Xb : Fin e → K[X]) {Γ : Type} (cls : Fin e → Γ) (γ : Γ) : Submodule K K[X] :=
  Submodule.span K (Xb '' {j | cls j = γ})

/-- The linear map on `E[X]_{<e}^W` whose matrix in the monomial basis is `L`, with entries in `B`. -/
noncomputable def act {R : Type} (L : Matrix R (W × Fin e) B) (ψ : W → E[X]) (x : R) : E :=
  ∑ p, L x p • (ψ p.1).coeff p.2

/-- `L` has spread `ν`: `L ψ_1, …, L ψ_ν` are independent, `ψ_ι ∈ 𝒳_(g ι)^W`, and at most `κ d_γ` of
them are taken from group `γ`. -/
def HasSpread (Xb : Fin e → K[X]) {Γ : Type} (cls : Fin e → Γ) (κ : ℕ) {R : Type}
    (L : Matrix R (W × Fin e) B) (ν : ℕ) : Prop :=
  ∃ (ψ : Fin ν → W → K[X]) (g : Fin ν → Γ), (∀ ι i, ψ ι i ∈ grp Xb cls (g ι)) ∧
    (∀ γ, #{ι | g ι = γ} ≤ κ * #{j | cls j = γ}) ∧ LinearIndependent K fun ι => act L (ψ ι)

/-- `p ≥ 𝗉(ν)`: `Pr[L z^(a) = v^(a) for all a] ≤ p` for all `v` and all `L` over `B` of spread `ν`. -/
def SpreadBound (B : Type) [Field B] [Algebra B K] {Ch : Type} [Fintype Ch]
    (z : Ch → Fin s → W → K[X]) (Xb : Fin e → K[X]) {Γ : Type} (cls : Fin e → Γ) (κ ν : ℕ) (p : ℝ) :
    Prop :=
  0 ≤ p ∧ ∀ (R : ℕ) (L : Matrix (Fin R) (W × Fin e) B), HasSpread Xb cls κ L ν →
    ∀ v : Fin s → Fin R → K, Pr (fun χ => ∀ a, act L (z χ a) = v a) ≤ p

/-- The splitting is coprime: `𝒳_γ = (∏_(γ' ≠ γ) Z_γ') · K[X]_{<d_γ}` with `deg Z_γ = d_γ`. -/
def IsCoprimeSplitting (Xb : Fin e → K[X]) {Γ : Type} [Fintype Γ] (cls : Fin e → Γ) : Prop :=
  ∃ Z : Γ → K[X], (∀ γ γ', γ ≠ γ' → IsCoprime (Z γ) (Z γ')) ∧ ∀ γ, (Z γ).natDegree = #{j | cls j = γ} ∧
    ∀ p, p ∈ grp Xb cls γ ↔ ∃ q : K[X], q.degree < #{j | cls j = γ} ∧ p = (∏ γ' ∈ univ.erase γ, Z γ') * q

/-- What the proof uses of a coprime splitting: for every union `J` of groups the `X_j`, `j ∈ J`, lie
in `Z · K[X]_{<|J|}` for one `Z` of degree at most `e - |J|`. (One group may sit at infinity.) -/
def Nested (Xb : Fin e → K[X]) {Cls : Type} (cls : Fin e → Cls) : Prop :=
  ∀ J : Finset (Fin e), (∀ j ∈ J, ∀ j', cls j = cls j' → j' ∈ J) →
    ∃ Z : K[X], Z.natDegree + #J ≤ e ∧ ∀ j ∈ J, ∃ q : K[X], q.degree < #J ∧ Xb j = Z * q

/-- `𝖻(d, ν) = C(n, d + ν) / C(A - ν, d)`. -/
noncomputable def bin (n As d ν : ℕ) : ℝ := n.choose (d + ν) / (As - ν).choose d

/-- `ε₁ = 𝖻(N, ρ) 𝗉(ρ) + ∑_(ω = 0..r-e) 𝖻(k + ω, 2ω + 1) 𝗉(e + ω)` with `N = k + e - 1`, `ρ = r + 1`. -/
noncomputable def epsLong (n As k e r : ℕ) (p : ℕ → ℝ) : ℝ :=
  bin n As (k + e - 1) (r + 1) * p (r + 1) +
    ∑ ω ∈ range (r + 1 - e), bin n As (k + ω) (2 * ω + 1) * p (e + ω)

/-- The number of `j`-sets of points with a choice of one candidate column at each point. -/
noncomputable def choices {Col : Type} (cand : Dom → Finset Col) (j : ℕ) : ℕ :=
  ∑ T ∈ powersetCard j univ, ∏ x ∈ T, #(cand x)

/-- `ε₁` with `cnt j` in place of `C(n, j)`. -/
noncomputable def eps1c (cnt : ℕ → ℝ) (As k e r : ℕ) (p : ℕ → ℝ) : ℝ :=
  cnt (k + e - 1 + (r + 1)) / (As - (r + 1)).choose (k + e - 1) * p (r + 1) + ∑ ω ∈ range (r + 1 - e),
    cnt (k + ω + (2 * ω + 1)) / (As - (2 * ω + 1)).choose (k + ω) * p (e + ω)

/-! ## Block generators -/

/-- The multipliers `z_i^(a) = ∑_j c^(a)_(j,i) X_j` with coefficients `c`. -/
noncomputable def mult (Xb : Fin e → K[X]) (c : Fin s × Fin e → W → K) (a : Fin s) (i : W) : K[X] :=
  ∑ j, C (c (a, j) i) * Xb j

/-- A block with coordinates `I`: a random matrix `G` and a shift, functions of a uniform seed. -/
structure Gen (K I : Type) where
  Seed : Type
  [finSeed : Fintype Seed]
  [neSeed : Nonempty Seed]
  L : Type
  [finL : Fintype L]
  G : Seed → Matrix I L K
  shift : Seed → I → K
attribute [instance] Gen.finSeed Gen.neSeed Gen.finL

namespace Gen
variable {I : Type} [Fintype I] (γ : Gen K I) (Y : Finset K)

/-- The coins of one generated vector: a seed for `G` and `y ∈ Y^L`. -/
abbrev Coins : Type := γ.Seed × (γ.L → Y)

/-- The generated vector `c = shift + G y`. -/
def vec {Y : Finset K} (κ : γ.Coins Y) : I → K := γ.shift κ.1 + γ.G κ.1 *ᵥ fun t => κ.2 t

/-- `δ ≥ δ_l`: `Pr[φ G = 0] ≤ δ` for every nonzero row vector `φ`. -/
def Delta (δ : ℝ) : Prop := ∀ φ : I → K, φ ≠ 0 → Pr (fun σ : γ.Seed => φ ᵥ* γ.G σ = 0) ≤ δ

/-- `η ≥ η_l(d)`: `E |Y|^(-rank(π G)) ≤ η` for every matrix `π` of rank `d` with `d` rows. -/
def Eta (d : ℕ) (η : ℝ) : Prop := ∀ π : Matrix (Fin d) I K, π.rank = d →
  Ex (fun σ : γ.Seed => (1 / #Y : ℝ) ^ (π * γ.G σ).rank) ≤ η

/-- Uniform: `G = I`. -/
noncomputable abbrev uniform (K I : Type) [Field K] [Fintype I] : Gen K I :=
  { Seed := Unit, L := I, G := fun _ => 1, shift := 0 }

/-- Powers: `G = (1, a, …, a^(w-1))ᵀ` with `a` uniform in `Al`. -/
abbrev powers (w : ℕ) (Al : Finset K) [Nonempty Al] : Gen K (Fin w) :=
  { Seed := Al, L := Unit, G := fun a i _ => (a : K) ^ (i : ℕ), shift := 0 }

/-- Two-factor tensor: `G = u ⊗ I` with `u` uniform in `Al^(I₁)`, so that `c = u ⊗ y`. -/
noncomputable abbrev tensor (I₁ I₂ : Type) [Fintype I₁] [Fintype I₂] (Al : Finset K) [Nonempty Al] :
    Gen K (I₁ × I₂) :=
  { Seed := I₁ → Al, L := I₂, G := fun u i t => if i.2 = t then (u i.1 : K) else 0, shift := 0 }

/-- Multilinear: `G` is the tensor product of the vectors `(1, a_i)`, with `a_i` uniform in `Al`. -/
abbrev multilinear (l : ℕ) (Al : Finset K) [Nonempty Al] : Gen K (Fin l → Bool) :=
  { Seed := Fin l → Al, L := Unit, G := fun a b _ => ∏ i, if b i then (a i : K) else 1, shift := 0 }

/-- A generator over an extension field `L` of `K`, each entry mapped to `K^D` by a `K`-linear map
`pr`. Its scalars `y ∈ L` are written in a basis `b` of `L` over `K`. -/
noncomputable abbrev restrict {L D D' : Type} [Field L] [Algebra K L] [Fintype D'] (γ : Gen L I)
    (b : Module.Basis D' K L) (pr : L →ₗ[K] D → K) : Gen K (D × I) :=
  { Seed := γ.Seed, L := D' × γ.L, G := fun σ p q => pr (γ.G σ p.2 q.2 * b q.1) p.1
    shift := fun σ p => pr (γ.shift σ p.2) p.1 }

/-- One matrix `G` shared by the repetitions `a ∈ A`, each with its own `y`. -/
noncomputable abbrev shared (A : Type) [Fintype A] : Gen K (A × I) :=
  { Seed := γ.Seed, L := A × γ.L, G := fun σ p q => if p.1 = q.1 then γ.G σ p.2 q.2 else 0
    shift := fun σ p => γ.shift σ p.2 }
end Gen

/-- Any random vector `c`: `Pr[π c = v] ≤ η` for every `v` and every `π` of rank `d` with `d` rows. -/
def Hit {Z I : Type} [Fintype Z] [Fintype I] (c : Z → I → K) (d : ℕ) (η : ℝ) : Prop :=
  ∀ π : Matrix (Fin d) I K, π.rank = d → ∀ v, Pr (fun z => π *ᵥ c z = v) ≤ η

/-- Every nontrivial additive character has mean at most `δ` on the random vector `c`. -/
def Bias {Z I : Type} [Fintype Z] (c : Z → I → K) (δ : ℝ) : Prop :=
  ∀ ψ : AddChar (I → K) ℂ, ψ ≠ 0 → ‖∑ z, ψ (c z)‖ / Fintype.card Z ≤ δ

/-- A vector `c` whose coordinate `x` is added to the coefficient `pos x = ((a, j), i)`. -/
noncomputable def place {I J : Type} [Fintype I] (pos : I → J × W) (c : I → K) (q : J) (i : W) : K :=
  ∑ x with pos x = (q, i), c x

/-- A block placed by `pos` covers repetition `a` and group `γ`. -/
def Covers {I Γ : Type} (pos : I → (Fin s × Fin e) × W) (cls : Fin e → Γ) (a : Fin s) (γ : Γ) : Prop :=
  ∀ j i, cls j = γ → ∃ x, pos x = ((a, j), i)

/-- The indices `(a, j)` in block `β` of the partition given by `blk`. -/
abbrev Block {J Blk : Type} (blk : J → Blk) (β : Blk) : Type := {j // blk j = β}

/-- The coefficients when block `β` is produced by the generator `γ β` from its own coins `χ β`. -/
def coeffs {J Blk : Type} {blk : J → Blk} (γ : ∀ β, Gen K (Block blk β × W)) {Y : Finset K}
    (χ : ∀ β, (γ β).Coins Y) (j : J) (i : W) : K := (γ (blk j)).vec (χ (blk j)) (⟨j, rfl⟩, i)

end PolyMultLevels
