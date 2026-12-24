import PolyMultipliers.ProtocolDefinitions
/-!
# Definitions: claims, fractions, the test and the numbers

Only definitions; the theorems are stated separately.
`Pr` and `Ex` (uniform element of a finite type) and `Proto` are the shared probability and protocol definitions.
`W` indexes the rows. `ι` indexes the columns: column `p` is the pair `(x p, U p)`. In the main theorem, `ι` is
the domain and `x` the inclusion. `d = k - 1`, and `As` is the threshold A.
-/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)

/-- Vectors `(D, P) ∈ B[X]^(1+w)`. -/
abbrev Vec (B W : Type) [Field B] := B[X] × (W → B[X])

/-! ## Claims -/
section Claims
variable (B : Type) [Field B] {W : Type} [Fintype W]
  (R : Type) [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]

/-- Gap `c`: all irreducible factors of the minimal polynomial of `X` on `R` have degree at least `c`. -/
def Gap (c : ℕ) : Prop :=
  ∀ p : B[X], Irreducible p → p ∣ minpoly B (Algebra.lsmul B B R (X : B[X])) → c ≤ p.natDegree

variable {R}
/-- The order: the least degree of a monic `G` with `G v = 0`. -/
noncomputable def ord (v : R) : ℕ := sInf {m | ∃ G : B[X], G.Monic ∧ G • v = 0 ∧ G.natDegree = m}

variable {B}
/-- The inverse of multiplication by `Z` on `R`. -/
noncomputable def inv (Z : B[X]) : R →ₗ[B[X]] R := Ring.inverse (algebraMap B[X] (End B[X] R) Z)

/-- The defect `∂(D, P) = ∑ P_i ψ_i - D v`. -/
noncomputable def defect (ψ : W → R) (v : R) : Vec B W →ₗ[B[X]] R where
  toFun φ := ∑ i, φ.2 i • ψ i - φ.1 • v
  map_add' a b := by simp [add_smul, sum_add_distrib]; abel
  map_smul' c a := by simp [smul_sub, smul_sum, mul_smul]

/-- The quotient word at the column `(a, u)`: `(a - X)⁻¹ ∂(1, u)`. -/
noncomputable def quo (ψ : W → R) (v : R) (a : B) (u : W → B) : R :=
  inv (C a - X) (defect ψ v (1, fun i => C (u i)))
end Claims

/-! ## Fractions -/
section Fractions
variable {B W ι : Type} [Field B] [Fintype W] [Fintype ι] (d : ℕ) (x : ι → B) (U : ι → W → B)

/-- A "set" of columns has distinct abscissas. -/
def Tr (S : Finset ι) : Prop := Set.InjOn x S

/-- `Z_S`. -/
noncomputable def Z (S : Finset ι) : B[X] := ∏ p ∈ S, (X - C (x p))

/-- The norm `max(deg D, deg P - d)`, for `D ≠ 0`. -/
noncomputable def nrm (φ : Vec B W) : ℕ := max φ.1.natDegree (univ.sup fun i => (φ.2 i).natDegree - d)

/-- `D` is monic and there is no common factor. -/
def IsFrac (φ : Vec B W) : Prop := φ.1.Monic ∧ ∀ g : B[X], g ∣ φ.1 → (∀ i, g ∣ φ.2 i) → IsUnit g

/-- `D(x) U(x) = P(x)`. -/
def Fits (φ : Vec B W) (p : ι) : Prop := ∀ i, φ.1.eval (x p) * U p i = (φ.2 i).eval (x p)

/-- The second entry of the type: the least `u ≥ 0` with `A - u` points (abscissas) fitted. -/
noncomputable def miss (As : ℕ) (φ : Vec B W) : ℕ := As - #(({p | Fits x U φ p} : Finset ι).image x)

/-- A candidate: a fraction of type `(i, u)` with `i + u ≤ r`. -/
def Cand (As r : ℕ) (φ : Vec B W) : Prop := IsFrac φ ∧ nrm d φ + miss x U As φ ≤ r

/-- The `(D, P)` of norm below `j` with `P = D U` on `S`. -/
def Lev (S : Finset ι) (j : ℕ) : Submodule B (Vec B W) where
  carrier := {φ | φ.1.degree < j ∧ (∀ i, (φ.2 i).degree < (d + j : ℕ)) ∧ ∀ p ∈ S, Fits x U φ p}
  zero_mem' := by simp [Fits, ← Nat.cast_add, - Nat.cast_add]
  add_mem' := fun ha hb => ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1),
    fun i => (degree_add_le _ _).trans_lt (max_lt (ha.2.1 i) (hb.2.1 i)),
    fun p h i => by simp [add_mul, ha.2.2 p h i, hb.2.2 p h i]⟩
  smul_mem' := fun c a ha => ⟨(degree_smul_le _ _).trans_lt ha.1,
    fun i => (degree_smul_le _ _).trans_lt (ha.2.1 i), fun p h i => by simp [mul_assoc, ha.2.2 p h i]⟩

/-- `𝒱_S`, for `|S| = d + j`. -/
def VS (S : Finset ι) : Submodule B (Vec B W) := Lev d x U S (#S - d)

/-- Rank at least 2 (over `B[X]`, which is the rank over `B(X)`). -/
def Rank2 (𝒦 : Submodule B (Vec B W)) : Prop :=
  ∃ a ∈ 𝒦, ∃ b ∈ 𝒦, LinearIndependent B[X] ![a, b]

/-- `b = (D₁ P₂ - D₂ P₁) / Z_T`. -/
noncomputable def bvec (T : Finset ι) (φ₁ φ₂ : Vec B W) (i : W) : B[X] :=
  (φ₁.1 * φ₂.2 i - φ₂.1 * φ₁.2 i) /ₘ Z x T

/-! ## The test. `M` is `ℛ ⊕ ℛ'` with the two claims side by side; `O` is the set of mask rows. -/
variable {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M]
  (O : Finset W) (ψ : W → M) (v : M)

/-- The kernel of `∂` on a space `𝒲`. -/
noncomputable def kerOn (𝒲 : Submodule B (Vec B W)) : Submodule B (Vec B W) :=
  𝒲 ⊓ (LinearMap.ker (defect ψ v)).restrictScalars B

/-- The word that `γ` projects: the quotient words and the values of the mask rows. -/
noncomputable def word (p : ι) : M × (O → B) := (quo ψ v (x p) (U p), fun i => U p i)

/-- The response `g` agrees at the column `p`. -/
def Agrees {s : ℕ} (γ : M × (O → B) →ₗ[B] Fin s → B) (g : Fin s → degreeLT B d) (p : ι) : Prop :=
  ∀ a, (g a).1.eval (x p) = γ (word x U O ψ v p) a

/-- `𝒩(S)`: the part of `𝒱_S` with `∂ = ∂' = 0` and `deg P_i < |S| - 1` for the mask rows. -/
noncomputable def NS (S : Finset ι) : Submodule B (Vec B W) :=
  kerOn ψ v (VS d x U S) ⊓
    ⨅ i : O, (degreeLT B (#S - 1)).comap (LinearMap.proj i.1 ∘ₗ LinearMap.snd B B[X] (W → B[X]))

/-- `Z_S⁻¹ (∂, ∂')`, and the top coefficients of the mask rows (with the sign of Lagrange's formula). -/
noncomputable def syn (S : Finset ι) : Vec B W →ₗ[B] M × (O → B) where
  toFun φ := (inv (Z x S) (defect ψ v φ), fun i => - (φ.2 i).coeff (#S - 1))
  map_add' a b := by ext <;> simp; ring
  map_smul' c a := by
    ext
    · simp only [RingHom.id_apply, Prod.smul_fst]
      rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    · simp

/-- `I(S)`. -/
noncomputable def IS (S : Finset ι) : Submodule B (M × (O → B)) := (VS d x U S).map (syn x O ψ v S)

/-- `cost S = dim I(S)`. -/
noncomputable def cost (S : Finset ι) : ℕ := finrank B (IS d x U O ψ v S)
end Fractions

noncomputable instance finLin {B A G : Type} [Field B] [AddCommGroup A] [Module B A] [Finite A]
    [AddCommGroup G] [Module B G] [Finite G] : Fintype (A →ₗ[B] G) :=
  @Fintype.ofFinite _ (Finite.of_injective _ DFunLike.coe_injective)

/-! ## The numbers -/
section Numbers
variable (Q n d s As r : ℕ)

/-- `𝗐₀ = exp(n / Q^s)`. -/
noncomputable def w0 : ℝ := Real.exp (n / Q ^ s)

/-- `𝖻(ν) = C(n, d+ν) / C(A-ν, d)`. -/
noncomputable def bb (ν : ℕ) : ℝ := n.choose (d + ν) / (As - ν).choose d

/-- `𝗐(i,u) = Q^(-s(i+u)) 𝗐₀ n^u / u!`. -/
noncomputable def wt (i u : ℕ) : ℝ := w0 Q n s * n ^ u / u.factorial / Q ^ (s * (i + u))

/-- The term of `𝖫(i,u)` at `j`. -/
noncomputable def Lj (i u j : ℕ) : ℝ :=
  (Q ^ (2 * i + 2 - j) - 1) / (Q - 1) * (n.choose (d + j) / (As - u).choose (d + j))

/-- `𝖫(i,u)`: the minimum over `i < j ≤ min(2i+1, Ā-u)`. -/
noncomputable def LL (i u : ℕ) : ℝ := sInf (Lj Q n d As i u '' Set.Ioc i (min (2 * i + 1) (As - d - u)))

/-- The types `(i,u)` with `i + u ≤ r`. -/
def types : Finset (ℕ × ℕ) := {t ∈ range (r + 1) ×ˢ range (r + 1) | t.1 + t.2 ≤ r}

/-- The costs `ν ≤ min(r, Ā-2)`. -/
def costs : Finset ℕ := {ν ∈ range (r + 1) | d + ν + 2 ≤ As}

/-- `(𝖫 ŵ)(i,u)` with the cap `cap`. -/
noncomputable def Lw (cap : ℝ) (t : ℕ × ℕ) : ℝ := LL Q n d As t.1 t.2 * min cap (wt Q n s t.1 t.2)

/-- `ε₁` of Theorem 1; `a = |𝒜|`. -/
noncomputable def epsLong (ε' ε'' : ℝ) (a : ℕ) (δ : ℝ) : ℝ :=
  (∑ t ∈ types r, Lw Q n d s As ε' t) ^ 2 / ε' ^ 2 * ((d + 2 * r : ℕ) / a + δ) +
    δ / ε'' * (Q / (Q - 1)) ^ 2 * ∑ ν ∈ costs d As r, Q ^ (2 * ν) / Q ^ (s * ν) * bb n d As (ν + 2)

/-- `ε_γ`. -/
noncomputable def epsG (r₀ c' : ℕ) (ε' ε'' : ℝ) : ℝ :=
  bb n d As (r + 1) / Q ^ (s * (r + 1)) + ε' + ε'' + w0 Q n s / Q ^ (s * min (r₀ + 1) c')

/-- `ε₁` of Theorem 1G; `col d̄ = 𝖼(d̄, ω)`, `j ν = j_ν` and `sp ν = 𝗌𝗉(j_ν, ν)`. -/
noncomputable def epsLongG (ε' ε'' cap : ℝ) (col : ℕ → ℝ) (j : ℕ → ℕ) (sp : ℕ → ℝ) : ℝ :=
  ∑ t ∈ types r, ∑ t' ∈ types r,
      Lw Q n d s As cap t * Lw Q n d s As cap t' / ε' ^ 2 * col (d + t.1 + t'.1) +
    ∑ ν ∈ costs d As r,
      sp ν / (ε'' * Q ^ (s * ν)) * (n.choose (d + j ν) / (As - ν - 2).choose (As - d - j ν))

/-- `ω = Q^(-s) (𝗐₀ / cap)^(1/c)`. -/
noncomputable def omega (c : ℕ) (cap : ℝ) : ℝ := (w0 Q n s / cap) ^ (1 / c : ℝ) / Q ^ s
end Numbers

/-! ## Samples and the conclusion of Theorems 1 and 1G -/
section Samples
variable {B W ι Ω : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  (d : ℕ) (x : ι → B) (U : ι → W → B) (ψ : ∀ o, W → R o)

variable (B) in
/-- `col ≥ 𝖼(d̄, ω)`: it bounds `E ω^(ord ∑ b_i ψ_i)` for all `b ≠ 0` of degree at most `d̄`. -/
def Col (db : ℕ) (ω col : ℝ) : Prop :=
  0 ≤ col ∧ ∀ b : W → B[X], b ≠ 0 → (∀ i, (b i).natDegree ≤ db) →
    Ex (fun o => ω ^ ord B (∑ i, b i • ψ o i)) ≤ col

/-- `sp ≥ 𝗌𝗉(j, ν)`: for each `T` of size `d + j` it bounds the probability that for some `v` the kernel
of `∂` on `𝒱_T` has codimension at most `ν` and rank at least 2. -/
def Sp (j ν : ℕ) (sp : ℝ) : Prop :=
  0 ≤ sp ∧ ∀ T, Tr x T → #T = d + j → Pr (fun o => ∃ v : R o,
    finrank B (VS d x U T) ≤ finrank B (kerOn (ψ o) v (VS d x U T)) + ν ∧
      Rank2 (kerOn (ψ o) v (VS d x U T))) ≤ sp

/-- What `γ` must give for the named fraction `φs` (an option: at most one): if a response agrees on a
set `S` of `A` points, then `φ*` exists, has norm at most `r₀`, its norm plus the number of points of `S`
that it does not fit is at most `m`, `∂'φ* = 0`, and `𝒩(S)` is nonzero and consists of multiples of `φ*`. -/
def Found {R R' : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
    [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] {s : ℕ}
    (As m r₀ : ℕ) (O : Finset W) (ψ : W → R) (v : R) (ψ' : W → R') (v' : R') (φs : Option (Vec B W))
    (γ : (R × R') × (O → B) →ₗ[B] Fin s → B) : Prop :=
  ∀ (g : Fin s → degreeLT B d) (S : Finset ι), Tr x S → #S = As →
    (∀ p ∈ S, Agrees d x U O (fun i => (ψ i, ψ' i)) (v, v') γ g p) →
    ∃ φ ∈ φs, (nrm d φ ≤ r₀ ∧ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ m) ∧ defect ψ' v' φ = 0 ∧
      NS d x U O (fun i => (ψ i, ψ' i)) (v, v') S ≠ ⊥ ∧
      ∀ χ ∈ NS d x U O (fun i => (ψ i, ψ' i)) (v, v') S, ∃ f : B[X], χ = f • φ

/-- Except with probability `ε₁` over the sample, each `v` names at most one candidate `φ*`, such that
for every final claim of gap `c'`, `Found` holds except with probability `εγ` over `γ`. -/
def NamesFit (s As r m r₀ c' : ℕ) (O : Finset W) (ε₁ εγ : ℝ) : Prop :=
  Pr (fun o => ¬ ∀ v : R o, ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Cand d x U As r φ) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R']
      [Finite R'], Gap B R' c' → ∀ (ψ' : W → R') (v' : R'),
      Pr (fun γ : (R o × R') × (O → B) →ₗ[B] Fin s → B =>
        ¬ Found d x U As m r₀ O (ψ o) v ψ' v' φs γ) ≤ εγ) ≤ ε₁

/-- The conclusion of Theorems 1 and 1G: `m = r`. -/
abbrev Names (s As r r₀ c' : ℕ) (O : Finset W) (ε₁ εγ : ℝ) : Prop := NamesFit d x U ψ s As r r r₀ c' O ε₁ εγ
end Samples
end ProjQuotientTest
