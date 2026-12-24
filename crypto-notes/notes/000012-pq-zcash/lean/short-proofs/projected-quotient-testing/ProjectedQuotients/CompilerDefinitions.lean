import ProjectedQuotients.SampleLawDefinitions
import PolyMultipliers.FractionSubstitution
/-!
# Definitions for the compiler and the block fold
`Proto`, `RBR`, `Knowledge`, `LastRound` (the bound on `q(Θ)`) and `Split` are the shared protocol definitions.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Outcome Split)

/-! ## The residue form -/
/-- `top(v)`: the coefficient of `X^(deg M - 1)` in the representative `{v}` of degree below `deg M`. -/
noncomputable def top {K : Type} [Field K] {M : K[X]} (hM : M.Monic) (v : AdjoinRoot M) : K :=
  (AdjoinRoot.modByMonicHom hM v).coeff (M.natDegree - 1)

/-! ## The compiled IOP -/
section
variable {B W ι Ω Out St Wit Or Qs : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]

/-- How a run `o` of `Π` ends: clear checks, and a final claim `(ℛ', ψ', v')`. -/
structure Ends (W : Type) {Out : Type} (R' : Out → Type) where
  ok : Out → Prop
  ψ : ∀ o, W → R' o
  v : ∀ o, R' o

/-- Sound for fixed fractions: for each fraction of norm at most `r₀` that reads to no witness, off the
bad sets a check fails or `∂'φ ≠ 0`. -/
def SoundFF (d r₀ : ℕ) (E : Ends W R') (Rd : Vec B W → Option Wit) (Rel : Wit → Prop) (π : Proto Out) :
    Prop := ∀ φ, IsFrac φ → nrm d φ ≤ r₀ → (¬ ∃ w ∈ Rd φ, Rel w) →
  π.RBR fun o => ¬ E.ok o ∨ defect (E.ψ o) (E.v o) φ ≠ 0

/-- The state before the points are drawn: statement, clear checks, abscissas, the columns at which
`g` agrees, and the spaces `𝒩(S)`. -/
structure State (B W ι St : Type) [Field B] where
  st : St
  ok : Prop
  x : ι → B
  agree : Finset ι
  N : Finset ι → Submodule B (Vec B W)

/-- The state for the columns `(x, U)`, the sample `(ψ, v)`, the end `o'` of `Π`, `γ` and `g`. -/
noncomputable def state {d s : ℕ} {O : Finset W} (x : ι → B) (U : ι → W → B) (ψ : ∀ o, W → R o)
    (E : Ends W R') {o : Ω} (v : R o) (st : St) {o' : Out} (γ : (R o × R' o') × (O → B) →ₗ[B] Fin s → B)
    (g : Fin s → degreeLT B d) : State B W ι St :=
  ⟨st, E.ok o', x, {p | Agrees d x U O (fun i => (ψ o i, E.ψ o' i)) (v, E.v o') γ g p},
    NS d x U O (fun i => (ψ o i, E.ψ o' i)) (v, E.v o')⟩

/-- After `v` and the statement: `Π`; `γ`; `g`. -/
noncomputable def opening (d s : ℕ) (O : Finset W) (x : ι → B) (U : ι → W → B) (ψ : ∀ o, W → R o)
    (E : Ends W R') (π : Proto Out) (εγ : ℝ≥0) {o : Ω} (v : R o) (st : St) : Proto (State B W ι St) :=
  π.bind fun o' =>
  .coin εγ ((R o × R' o') × (O → B) →ₗ[B] Fin s → B) fun γ =>
  .send (Fin s → degreeLT B d) fun g =>
  .done (state x U ψ E v st γ g)

/-- Oracle `(x, U)`; sample; `v` and the statement; then `opening`. -/
noncomputable def commit (d s : ℕ) (O : Finset W) (x : Or → ι → B) (U : Or → ι → W → B)
    (ψ : ∀ o, W → R o) (E : Ends W R') (π : ∀ o, R o → St → Proto Out) (ε₁ εγ : ℝ≥0) :
    Proto (State B W ι St) :=
  .send Or fun a =>
  .coin ε₁ Ω fun o =>
  .send (R o × St) fun m =>
  opening d s O (x a) (U a) ψ E (π o m.1 m.2) εγ m.1 m.2

/-- The verifier accepts the points `T` with columns from `𝒟'`: the checks hold, and at each point a
column is opened at which `g` agrees. -/
def State.accepts (p : State B W ι St) (𝒟' : Finset ι) (T : Set Dom) : Prop :=
  p.ok ∧ ∀ a ∈ T, ∃ c ∈ 𝒟', c ∈ p.agree ∧ p.x c = a

/-- `φ` is a nonzero element of `𝒩(S)` divided by its common factor, for a set `S ⊆ 𝒟'` of `A`
agreeing points. -/
def State.Yields (p : State B W ι St) (As : ℕ) (𝒟' : Finset ι) (φ : Vec B W) : Prop :=
  IsFrac φ ∧ ∃ S ⊆ 𝒟' ∩ p.agree, Tr p.x S ∧ #S = As ∧ ∃ f : B[X], f ≠ 0 ∧ f • φ ∈ p.N S

/-- The conclusion on the columns: for every `𝒟'`, if the accepted tuples inside `𝒟'` have probability
above `εq`, there are `A` agreeing points; for any such `S`, `𝒩(S) ≠ 0`; and every fraction obtained
reads to a witness. -/
def State.Columns (p : State B W ι St) (As : ℕ) (Rd : Vec B W → Option Wit) (Rel : St → Wit → Prop)
    (εq : ℝ) (pts : Qs → Set Dom) : Prop :=
  ∀ 𝒟' : Finset ι, εq < Pr (fun q => p.accepts 𝒟' (pts q)) →
    (∃ S ⊆ 𝒟' ∩ p.agree, Tr p.x S ∧ #S = As) ∧
    (∀ S ⊆ 𝒟' ∩ p.agree, Tr p.x S → #S = As → p.N S ≠ ⊥ ∧
      ∀ χ ∈ p.N S, χ ≠ 0 → ∃ (f : B[X]) (φ : Vec B W), IsFrac φ ∧ χ = f • φ) ∧
    ∀ φ, p.Yields As 𝒟' φ → ∃ w ∈ Rd φ, Rel p.st w

/-- The extractor reads some fraction that the state yields. -/
noncomputable def State.extract (p : State B W ι St) (As : ℕ) (Rd : Vec B W → Option Wit) : Option Wit :=
  if h : ∃ φ, p.Yields As univ φ then Rd h.choose else none

/-- The last round. -/
noncomputable def points (As : ℕ) (Rd : Vec B W → Option Wit) (εq : ℝ≥0) (pts : Qs → Set Dom)
    (p : State B W ι St) : Proto (Outcome St Wit) :=
  .coin εq Qs fun q => .done ⟨p.st, p.accepts univ (pts q), p.extract As Rd⟩

/-- The clear part of a transcript. -/
structure Transcript (B : Type) [Field B] (d s : ℕ) (O : Finset W) (R : Ω → Type) (R' : Out → Type)
    [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)]
    (St Qs : Type) where
  o : Ω
  v : R o
  st : St
  o' : Out
  γ : (R o × R' o') × (O → B) →ₗ[B] Fin s → B
  g : Fin s → degreeLT B d
  q : Qs

/-- The compiled IOP without its oracle. -/
noncomputable def clear (B : Type) [Field B] [Fintype B] (d s : ℕ) (O : Finset W) [∀ o, Module B (R o)]
    (R' : Out → Type) [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Finite (R' o)]
    (π : ∀ o, R o → St → Proto Out) (ε₁ εγ εq : ℝ≥0) (Qs : Type) [Fintype Qs] :
    Proto (Transcript B d s O R R' St Qs) :=
  .coin ε₁ Ω fun o =>
  .send (R o × St) fun m =>
  (π o m.1 m.2).bind fun o' =>
  .coin εγ ((R o × R' o') × (O → B) →ₗ[B] Fin s → B) fun γ =>
  .send (Fin s → degreeLT B d) fun g =>
  .coin εq Qs fun q => .done ⟨o, m.1, m.2, o', γ, g, q⟩
end

/-! ## The block fold -/
section
variable {B₀ B F I W : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ B] [Fintype I] [Fintype W] {μ : ℕ} (σ : Split B₀ B I μ)

/-- `Δ ∈ B₀[Y]`: the characteristic polynomial of `σ` on `B[X]/(D)`, a space over `B₀`. -/
noncomputable def Delta {D : B[X]} (hD : D.Monic) : B₀[X] :=
  haveI := (AdjoinRoot.powerBasis hD.ne_zero).finite
  haveI : Module.Finite B₀ (AdjoinRoot D) := Module.Finite.trans B _
  (Algebra.lmul B₀ (AdjoinRoot D) (AdjoinRoot.mk D σ.sg)).charpoly

/-- The components `P̃_(i,u)` of `P̃_i = Δ(σ) P_i / D`. -/
noncomputable def Ptil {φ : Vec B W} (hD : φ.1.Monic) (j : W × I) : B₀[X] :=
  σ.cmp (aeval σ.sg (Delta σ hD) * φ.2 j.1 /ₘ φ.1) j.2

/-- `Ψ = h Δ - ∑ y_(i,u) P̃_(i,u) ∈ F[Y]`. -/
noncomputable def Psi {φ : Vec B W} (hD : φ.1.Monic) (h : F[X]) (y : W × I → F[X]) : F[X] :=
  h * (Delta σ hD).map (algebraMap B₀ F) - ∑ j, y j * (Ptil σ hD j).map (algebraMap B₀ F)

/-- `ℛ' = B[X] / m_ζ(σ)`. -/
abbrev FoldMod (ζ : F) : Type := B[X] ⧸ Ideal.span {aeval σ.sg (minpoly B₀ ζ)}

/-- `Φ` is additive, `Φ(f(σ) f') = f(ζ) Φ(f')` and `Φ(M_i X_u) = y_(i,u)(ζ)`. -/
structure Folding (ζ : F) (y : W × I → F[X]) (Φ : B[X] → F) (Mu : W → B[X]) : Prop where
  add : ∀ p p', Φ (p + p') = Φ p + Φ p'
  semi : ∀ (f : B₀[X]) p, Φ (aeval σ.sg f * p) = aeval ζ f * Φ p
  weight : ∀ i u, Φ (Mu i * σ.b u) = (y (i, u)).eval ζ

instance [Finite B] [Finite F] (ζ : F) : Finite (FoldMod σ ζ) :=
  haveI := (AdjoinRoot.powerBasis (σ.aeval_ne (minpoly.ne_zero (IsIntegral.of_finite B₀ ζ)))).finite
  Module.finite_of_finite B (M := AdjoinRoot (aeval σ.sg (minpoly B₀ ζ)))

variable {O : Type} (Zs : Finset F)
/-- `Π` with the block fold: `Π₀` (which fixes `h` and `y`); `ζ ∈ F°`; the class `v'`. -/
def foldRound (π₀ : Proto O) (εζ : ℝ≥0) : Proto (Σ t : O × Zs, FoldMod σ t.2.1) :=
  π₀.bind fun o => .coin εζ Zs fun ζ => .send (FoldMod σ ζ.1) fun v' => .done ⟨(o, ζ), v'⟩

/-- The check `Φ(v') = h(ζ)` beside the checks of `Π₀`, and the final claim `(ℛ', (M_i), v')`. -/
noncomputable def foldEnds (ok : O → Prop) (h : O → F[X]) (Φ : O → F → B[X] → F) (Mu : O → F → W → B[X]) :
    Ends W fun t : Σ t : O × Zs, FoldMod σ t.2.1 => FoldMod σ t.1.2.1 where
  ok t := ok t.1.1 ∧ Φ t.1.1 t.1.2 t.2.out = (h t.1.1).eval t.1.2.1
  ψ t i := Ideal.Quotient.mk _ (Mu t.1.1 t.1.2 i)
  v t := t.2

/-- The first reading: the polynomial part of `P̃_(i,u) / Δ` modulo `Y^H`. -/
noncomputable def readPart (H : ℕ) (φ : Vec B W) : Option (W × I → B₀[X]) :=
  if h : φ.1.Monic then some fun j => (Ptil σ h j /ₘ Delta σ h) %ₘ X ^ H else none

/-- The second reading: `P̃_(i,u) / Δ` modulo `M₀`. -/
noncomputable def readMod (M₀ : B₀[X]) (φ : Vec B W) : Option (W × I → AdjoinRoot M₀) :=
  if h : φ.1.Monic then some fun j => .mk M₀ (Ptil σ h j) * Ring.inverse (.mk M₀ (Delta σ h)) else none
end

/-! ## The polynomial commitment -/
section
variable (B : Type) {F : Type} (W : Type) [Field B] [Field F] [Algebra B F] [Finite F] [Fintype W]
  (μ H : ℕ) [NeZero μ]

/-- `σ = X^μ` with the basis `X^u`. -/
noncomputable def monomials : Split B B (Fin μ) μ :=
  ⟨X ^ μ, monic_X_pow μ, natDegree_X_pow μ, NeZero.pos μ, degreeLT.basis B μ⟩

/-- `ℛ' = F[X] / (X^μ - ζ)`. -/
abbrev OpenMod (ζ : F) : Type := AEval B (AdjoinRoot (X ^ μ - C ζ)) (AdjoinRoot.root (X ^ μ - C ζ))

instance (ζ : F) : Finite (AdjoinRoot (X ^ μ - C ζ)) :=
  haveI := (AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (NeZero.pos μ) ζ)).finite
  Module.finite_of_finite F

/-- A statement `(y', χ, z)`: the claim `∑ y'_i f_i(χ) = z`. -/
abbrev Claim (F W : Type) : Type := (W → F) × F × F

variable (Zs : Finset F) {W}
/-- *Open*: `h`; `ζ`, with `H - 1 + r₀` bad values; `v'`. -/
noncomputable def openRound (r₀ : ℕ) (st : Claim F W) :
    Proto (Σ t : (Claim F W × degreeLT F H) × Zs, OpenMod B μ t.2.1) :=
  .send (degreeLT F H) fun h => .coin ((H - 1 + r₀ : ℕ) / #Zs) Zs fun ζ =>
  .send (OpenMod B μ ζ.1) fun v' => .done ⟨((st, h), ζ), v'⟩

/-- The checks `h(χ^μ) = z` and `{v'}(χ) = h(ζ)`, and the claim `v' = ∑ y'_i f_i`. -/
noncomputable def openEnds : Ends W
    fun t : Σ t : (Claim F W × degreeLT F H) × Zs, OpenMod B μ t.2.1 => OpenMod B μ t.1.2.1 where
  ok := fun ⟨(((_, χ, z), h), ζ), v'⟩ => h.1.eval (χ ^ μ) = z ∧
    (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C ζ.1 (NeZero.ne μ)) ((AEval.of B _ _).symm v')).eval χ =
      h.1.eval ζ.1
  ψ t i := AEval.of B _ _ (AdjoinRoot.of _ (t.1.1.1.1 i))
  v t := t.2

variable {B μ}
/-- The array `(f_(i,u))` has degrees below `H`, and `f_i = ∑_u X^u f_(i,u)(X^μ)` meets the claim. -/
def Opens (st : Claim F W) (f : W × Fin μ → B[X]) : Prop :=
  (∀ j, (f j).degree < H) ∧
    ∑ i, st.1 i * aeval st.2.1 (∑ u : Fin μ, X ^ (u : ℕ) * (f (i, u)).comp (X ^ μ)) = st.2.2

variable [Fintype B] {Ω Qs : Type} [Fintype Ω] [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]

variable (μ) in
/-- Commit and open: rows on `Dom`, no masks, the first reading. -/
noncomputable def pcs (d s As r₀ : ℕ) (ψ : ∀ o, W → R o) (ε₁ εγ εq : ℝ≥0) (pts : Qs → Set Dom) :
    Proto (Outcome (Claim F W) (W × Fin μ → B[X])) :=
  (commit d s ∅ (fun _ : Dom → W → B => Subtype.val) id ψ (openEnds B μ H Zs)
    (fun _ _ => openRound B μ H Zs r₀) ε₁ εγ).bind (points As (readPart (monomials B μ) H) εq pts)

/-- The running example (`w = 211`, `k = 414 = 18 · 23`, `s = 1`, `A = 729`, `r₀ = 3`, 13 points): round-by-round
knowledge with errors `2^-128`, at most `2^-123`, `2^-125`, `2^-108`; every prover fails to be extracted
with probability at most `2^-107`; every true claim is accepted. -/
def Example [Fintype F] (ψ : ∀ o, Fin 211 → R o) : Prop :=
  let Zs : Finset F := {ζ | PolyMultLevels.IsGenerator B ζ}
  let π := pcs 18 23 Zs 413 1 729 3 ψ (1 / 2 ^ 128) (1 / 2 ^ 125) (1 / 2 ^ 108)
    fun x : Fin 13 → Dom => Set.range x
  π.Knowledge (Opens 23) ∧ ((23 - 1 + 3 : ℕ) : ℝ) / #Zs ≤ 1 / 2 ^ 123 ∧
    (∀ P, π.failure (fun o => o.accept → ∃ f ∈ o.extracted, Opens 23 o.st f) P ≤ 1 / 2 ^ 107) ∧
    ∀ st (f : Fin 211 × Fin 18 → B[X]), Opens 23 st f → π.Complete fun o => o.st = st ∧ o.accept
end
end ProjQuotientTest
