import Lueck.Definitions.Approximation
import Lueck.Definitions.Construction
import Lueck.Definitions.Covers
import Lueck.Definitions.Graphs

/-!
# What is proved

First come the theorem and its consequences, which mention standard notions only. Then come two facts about every
matrix, the statements about the explicit one, and last the example with 64 rows and 64 columns and the surfaces that
explain it.
-/

universe u v

open Filter Topology

namespace Lueck

/-! ## The theorem and its consequences -/

/-- **Theorem 1.2.** Over a field of characteristic `p > 0` there is a matrix over the group algebra of a finitely
generated free group whose normalized nullities behave in three ways. Along one residual chain they are all at least 1,
and so is their limit. Along another they tend to 0. Along others they have arbitrarily small positive limits. In all
these chains the indices are powers of `p`. -/
def MainTheorem : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [CharP k p], 0 < p →
    ∃ (r a b : ℕ) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra k (FreeGroup (Fin r)))),
      (∃ c L, HasLimit M c L ∧ c.IsPChain p ∧ 1 ≤ L ∧ ∀ n, 1 ≤ normalizedNullity M (c.term n)) ∧
      (∃ c, HasLimit M c 0 ∧ c.IsPChain p) ∧
      ∀ ε > 0, ∃ c L, HasLimit M c L ∧ c.IsPChain p ∧ 0 < L ∧ L < ε

/-- Over every field of positive characteristic, part (b) of Conjecture 1.1 is false, and the limit need not be an
integer. -/
def ConjectureFails : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [CharP k p], 0 < p → ¬LimitIndependentOfChain k ∧ ¬LimitIsInteger k

/-- **Corollary 6.1.** There is a finite connected simplicial complex, whose largest faces are tetrahedra and whose
fundamental group is free, such that the second Betti number over `Fₚ` of its covers, divided by the number of sheets,
has different limits along two residual chains. So does the third. The choice of the covers does not matter, as
`Sanity/Covers.lean` shows. -/
def BettiGrowthDependsOnChain : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (m : ℕ) (X : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (x : X.space),
    X.faces.Finite ∧ PathConnectedSpace X.space ∧ IsGreatest (Finset.card '' X.faces) 4 ∧
    (∃ r, Nonempty (FundamentalGroup X.space x ≃* FreeGroup (Fin r))) ∧
    ∃ (c c' : ResidualChain (FundamentalGroup X.space x)) (E : ∀ n, Cover (c.term n)) (E' : ∀ n, Cover (c'.term n)),
      ∀ i ∈ [2, 3], ∃ L L' : ℝ, L ≠ L' ∧
        Tendsto (fun n => (E n).normalizedBetti (ZMod p) i) atTop (𝓝 L) ∧
        Tendsto (fun n => (E' n).normalizedBetti (ZMod p) i) atTop (𝓝 L')

/-- **Corollary 6.2.** The rank over `F₂` is not a local quantity of graphs of bounded degree. -/
def RankIsNotLocal : Prop :=
  ∃ G G' : ℕ → FiniteGraph, BoundedDegree G ∧ BoundedDegree G' ∧ SameLocalLimit G G' ∧ ∃ L L' : ℝ, L ≠ L' ∧
    Tendsto (fun n => (G n).normalizedRank) atTop (𝓝 L) ∧ Tendsto (fun n => (G' n).normalizedRank) atTop (𝓝 L')

/-- **Abért's question** has a negative answer for every prime. There is a locally convergent sequence of graphs of
bounded degree, with bounded integers on their edges, whose normalized rank modulo `p` has no limit. -/
def RankNeedNotConverge : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ G : ℕ → WeightedGraph,
    BoundedDegree (fun n => (G n).toFiniteGraph) ∧ BoundedWeight G ∧ ConvergesLocally G ∧
    ¬∃ L : ℝ, Tendsto (fun n => (G n).normalizedRank p) atTop (𝓝 L)

/-- **The form of part (a) for sofic approximations** is false. If every nontrivial element of the free group is
eventually left out of `N n`, the quotients form a sofic approximation. The sequence need not descend, and the
normalized nullities need not converge. -/
def SoficLimitNeedNotExist : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [CharP k p], 0 < p →
    ∃ (r a b : ℕ) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra k (FreeGroup (Fin r))))
      (N : ℕ → Subgroup (FreeGroup (Fin r))) (_ : ∀ n, (N n).Normal), (∀ n, (N n).FiniteIndex) ∧
      (∀ g ≠ 1, ∀ᶠ n in atTop, g ∉ N n) ∧ ¬∃ L : ℝ, Tendsto (fun n => normalizedNullity M (N n)) atTop (𝓝 L)

/-! ## What does hold for every matrix -/

/-- **Lemma 3.2,** for any group and any matrix. In characteristic `p`, the normalized nullity does not increase from
`N` to `N'` if `[N : N']` is a power of `p`. -/
def Monotonicity : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (Γ : Type v) [Group Γ] (I J : Type) [Fintype J]
    (M : Matrix I J (MonoidAlgebra k Γ)) (N N' : Subgroup Γ) [N.Normal] [N'.Normal] [N'.FiniteIndex],
    N' ≤ N → (∃ e, N'.relIndex N = p ^ e) → normalizedNullity M N' ≤ normalizedNullity M N

/-- In characteristic `p` the limit exists along every chain whose indices are powers of `p`, and among these chains it
is smallest for the cofinal ones. -/
def LimitsAlongPChains : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (Γ : Type v) [Group Γ] (I J : Type) [Fintype J]
    (M : Matrix I J (MonoidAlgebra k Γ)) (c : ResidualChain Γ), c.IsPChain p →
    ∃ L, HasLimit M c L ∧ ∀ c' : ResidualChain Γ, c'.IsCofinal p → ∃ L', HasLimit M c' L' ∧ 0 ≤ L' ∧ L' ≤ L

/-! ## The explicit matrix -/

/-- Every prime has a setting, and there is one with `h = 8`. So none of the statements below is empty. -/
def SettingsExist : Prop := (∀ p : ℕ, p.Prime → ∃ S : Setting, S.p = p) ∧ ∃ S : Setting, S.h = 8

/-- **Section 3.** The free product `G` embeds in `SL₂(F[z])`. Its subgroup `H` is free on the rectangles `γ a b` with
`a, b ≠ 0`, and is the congruence subgroup `N₂`. -/
def GroupStructure : Prop :=
  ∀ S : Setting, Function.Injective S.toMatrix ∧
    Function.Bijective (FreeGroup.lift fun x : {a : S.F // a ≠ 0} × {b : S.F // b ≠ 0} => S.γ x.1 x.2) ∧ S.N 2 = S.H

/-- **Lemma 3.1.** The number of solutions per sheet is the normalized nullity of the matrix. -/
def SolutionsAreKernel : Prop :=
  ∀ (S : Setting) (N : Subgroup S.G) [N.Normal] [N.FiniteIndex], N ≤ S.H →
    S.ν N = normalizedNullity S.M (N.subgroupOf S.H)

/-- **Proposition 4.1.** A cover with many blocks has few solutions. -/
def FewSolutions : Prop :=
  ∀ (S : Setting) (N : Subgroup S.G) [N.Normal] [N.FiniteIndex] (j : ℕ), N ≤ S.H → N ≤ S.K j →
    S.ν N ≤ (S.q : ℝ) ^ 2 / (S.K j).index

/-- **Proposition 5.1.** On a congruence cover a solution can take any values at the points above the origin. -/
def ManySolutions : Prop :=
  ∀ (S : Setting) (m : ℕ), 2 ≤ m →
    (∀ φ : S.H ⧸ (S.N m).subgroupOf S.H → S.F, ∃ f ∈ S.solutions (S.N m), ∀ g : S.H, f g.val = φ g) ∧ 1 ≤ S.ν (S.N m)

/-- **The chains of Theorem 1.2.** As `m` runs through `2, 3, …`, the groups `Nₘ` form a residual chain in `H`, and so
do `Nₘ ∩ Kₘ` and, with `j` fixed, `Nₘ ∩ Kⱼ`. These are the limits of the explicit matrix. The numbers `[G : Kⱼ]` tend to
infinity. -/
def ExplicitChains : Prop :=
  ∀ S : Setting,
    (∃ c L, HasLimit S.M c L ∧ c.IsPChain S.p ∧ (∀ n, c.term n = (S.N (n + 2)).subgroupOf S.H) ∧ 1 ≤ L) ∧
    (∃ c, HasLimit S.M c 0 ∧ c.IsPChain S.p ∧ ∀ n, c.term n = (S.N (n + 2) ⊓ S.K (n + 2)).subgroupOf S.H) ∧
    (∀ j, ∃ c L, HasLimit S.M c L ∧ c.IsPChain S.p ∧ (∀ n, c.term n = (S.N (n + 2) ⊓ S.K j).subgroupOf S.H) ∧
      1 / ((S.K j).index : ℝ) ≤ L ∧ L ≤ (S.q : ℝ) ^ 2 / (S.K j).index) ∧
    Tendsto (fun j => (S.K j).index) atTop atTop

/-- There are cofinal chains, and along all of them the explicit matrix has the limit 0. -/
def CofinalChains : Prop :=
  ∀ S : Setting, (∃ c : ResidualChain S.H, c.IsCofinal S.p) ∧
    ∀ c : ResidualChain S.H, c.IsCofinal S.p → HasLimit S.M c 0

/-! ## The example of Section 2, with `h = 8`, `q = 64` and `d = 16` -/

/-- The system has 4096 equations in 2176 unknowns, over a free group of rank 3969. On the grid itself it has `17²`
independent solutions. -/
def GridExample : Prop :=
  ∀ S : Setting, S.h = 8 → Nat.card S.Equation = 4096 ∧ Nat.card S.Unknown = 2176 ∧
    Nonempty (S.H ≃* FreeGroup (Fin 3969)) ∧ nullity S.M ⊤ = 17 ^ 2

open Classical in
/-- **Ring covers.** Split the field into two halves, of which `A` is the one without 0. A rectangle goes once around
the ring of blocks if its far corner lies in `A × A`, and otherwise not at all. Counting turns modulo `n` defines a
cover with `n` sheets. It has at most 1024 independent solutions, and every further cover has at most `1024 / n` per
sheet. -/
def RingExample : Prop :=
  ∀ S : Setting, S.h = 8 → ∀ A : Finset S.F, A.card = 32 → 0 ∉ A → ∀ n > 0, ∃ turns : S.H →* Multiplicative (ZMod n),
    (∀ a b, (turns (S.γ a b)).toAdd = if a ∈ A ∧ b ∈ A then 1 else 0) ∧
    turns.ker.index = n ∧ nullity S.M turns.ker ≤ 1024 ∧
    ∀ (N : Subgroup S.H) [N.Normal] [N.FiniteIndex], N ≤ turns.ker → normalizedNullity S.M N ≤ 1024 / n

/-! ## The covers of the plane -/

open Polynomial in
/-- **The surface (2.1),** in every setting: the equation `w ^ q - w = x ^ h (y ^ q - y)` defines an irreducible finite
étale cover of the plane with `q` sheets. So in characteristic `p` the plane is not simply connected, in the étale
sense. -/
def SurfaceCoversPlane : Prop :=
  ∀ (S : Setting) (K : Type) [Field K] [IsAlgClosed K] [CharP K S.p],
    let Plane := MvPolynomial (Fin 2) K
    let x : Plane := .X 0
    let y : Plane := .X 1
    let Surface := AdjoinRoot (X ^ S.q - X - C (x ^ S.h * (y ^ S.q - y)))
    IsDomain Surface ∧ Module.Finite Plane Surface ∧ Algebra.Etale Plane Surface ∧ Module.finrank Plane Surface = S.q

/-- **The lines on the surface (2.1).** It has 64 points above every point of the plane. Above a row of the grid it
falls apart into level lines, and above the column `x = a` into lines of slope `a ^ 8`. -/
def SurfaceSplits : Prop :=
  ∀ S : Setting, S.h = 8 → ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : S.F →+* K),
    let above (x y : K) : Set K := {w | w ^ 64 - w = x ^ 8 * (y ^ 64 - y)}
    (∀ x y, Nat.card (above x y) = 64) ∧ (∀ x b, above x (ι b) = Set.range ι) ∧
      ∀ a y, above (ι a) y = Set.range fun c => ι c + ι a ^ 8 * y

/-- **The cover that these lines form** is the congruence cover for `m = 3`: its points have coordinates `(x, y, w)` in
which the rows are level and the column above `x` has slope `x ^ 8`. It has 64 sheets and at least 6400 independent
solutions. -/
def SurfaceExample : Prop :=
  ∀ S : Setting, S.h = 8 →
    (∃ point : S.F × S.F × S.F ≃ S.G ⧸ S.N 3, ∀ x y w t,
      point (x, y, w) * S.u₁ t = point (x + t, y, w) ∧ point (x, y, w) * S.u₂ t = point (x, y + t, w + x ^ 8 * t)) ∧
    (S.N 3).relIndex S.H = 64 ∧ 6400 ≤ Module.finrank S.F (S.solutions (S.N 3))

/-- **The surfaces (2.2).** Let `u₁(t) = I + t ^ h E₁` and `u₂(t) = I + t E₂`, for matrices of any size with
`E₁² = E₂² = 0`. Lang's equation `w = w^(q) u₁(x - x ^ q) u₂(y - y ^ q)`, in an invertible matrix `w`, defines a finite
étale cover of the plane. Here `w^(q)` is `w` with its entries raised to the power `q`, and `Surface` is the ring of
functions on the solutions, with `det w` inverted. -/
def LangSurfacesCoverPlane : Prop :=
  ∀ (S : Setting) (n : ℕ) (E₁ E₂ : Matrix (Fin n) (Fin n) S.F), E₁ * E₁ = 0 → E₂ * E₂ = 0 →
    ∀ (K : Type) [Field K] [Algebra S.F K],
      let Plane := MvPolynomial (Fin 2) K
      let u₁ (x : Plane) := 1 + x ^ S.h • E₁.map (algebraMap S.F Plane)
      let u₂ (y : Plane) := 1 + y • E₂.map (algebraMap S.F Plane)
      let B := u₁ (.X 0 - .X 0 ^ S.q) * u₂ (.X 1 - .X 1 ^ S.q)
      let w := Matrix.mvPolynomialX (Fin n) (Fin n) Plane
      let difference := w - w.map (· ^ S.q) * B.map MvPolynomial.C
      let equations := Ideal.span (Set.range fun (i, j) => difference i j)
      let Surface := Localization.Away (Ideal.Quotient.mk equations w.det)
      Nontrivial Surface ∧ Module.Finite Plane Surface ∧ Algebra.Etale Plane Surface

/-- **The lines on the surfaces (2.2).** Such a surface has `|GLₙ(F)|` points above every point of the plane. It falls
apart into the lines `g u₁(x)` above a row and `g u₂(y)` above a column, where `g` runs through `GLₙ(F)`. -/
def LangSurfacesSplit : Prop :=
  ∀ (S : Setting) (n : ℕ) (E₁ E₂ : Matrix (Fin n) (Fin n) S.F), E₁ * E₁ = 0 → E₂ * E₂ = 0 →
    ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : S.F →+* K),
      let u₁ (x : K) := 1 + x ^ S.h • E₁.map ι
      let u₂ (y : K) := 1 + y • E₂.map ι
      let above (x y : K) := {w | IsUnit w ∧ w = Matrix.map w (· ^ S.q) * (u₁ (x - x ^ S.q) * u₂ (y - y ^ S.q))}
      (∀ x y, Nat.card (above x y) = Nat.card (GL (Fin n) S.F)) ∧
      (∀ x b, above x (ι b) = Set.range fun g : GL (Fin n) S.F => g.val.map ι * u₁ x) ∧
      ∀ a y, above (ι a) y = Set.range fun g : GL (Fin n) S.F => g.val.map ι * u₂ y

/-- **Every congruence cover lies on a surface (2.2).** The group `G / Nₘ` is a group of `2m × 2m` matrices over `F`
whose steps have the form above. By `LangSurfacesSplit`, the points of their surface above the grid are the triples
`(x, y, w)` over `F` with `w` invertible. These make up disjoint copies of the cover, in which each row is a line
`g u₁(x)` and each column a line `g u₂(y)`. -/
def TowerLiesOnSurfaces : Prop :=
  ∀ (S : Setting) (m : ℕ), 2 ≤ m →
    ∃ (ρ : S.G →* GL (Fin (2 * m)) S.F) (E₁ E₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) S.F),
      ρ.ker = S.N m ∧ E₁ * E₁ = 0 ∧ E₂ * E₂ = 0 ∧
      (∀ t, (ρ (S.u₁ t)).val = 1 + t ^ S.h • E₁ ∧ (ρ (S.u₂ t)).val = 1 + t • E₂) ∧
      ∃ (Copy : Type) (point : Copy × (S.G ⧸ S.N m) ≃ S.F × S.F × GL (Fin (2 * m)) S.F), ∀ c z, ∃ a b g g', ∀ t,
        point (c, z * S.u₁ t) = (a + t, b, g * ρ (S.u₁ (a + t))) ∧
        point (c, z * S.u₂ t) = (a, b + t, g' * ρ (S.u₂ (b + t)))

end Lueck
