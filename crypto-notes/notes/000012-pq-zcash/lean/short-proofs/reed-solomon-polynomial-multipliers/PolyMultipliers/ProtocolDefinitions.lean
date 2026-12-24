import PolyMultipliers.TestDefinitions
/-!
# Definitions for protocols, the compiler, the second polynomial and the inner protocols

Only definitions. `R` indexes scalar rows; in the compiler `R = W × M`, and m = 1 is `M = Unit`.
`I` indexes the basis `(b_u)`.
-/
open Polynomial Finset
open scoped Classical NNReal
namespace PolyMultLevels

/-- A polynomial seen as a fraction. -/
noncomputable abbrev rat {E : Type} [Field E] (p : E[X]) : RatFunc E := algebraMap E[X] (RatFunc E) p

/-- `φ(t)` for a fraction `φ ∈ B₀(Y)` and an element `t` of a field over `B₀`. -/
noncomputable def subst {B₀ L : Type} [Field B₀] [Field L] [Algebra B₀ L] (φ : RatFunc B₀) (t : L) : L :=
  aeval t φ.num / aeval t φ.denom

/-! ## Public-coin protocols and round-by-round knowledge -/

/-- A public-coin protocol as a tree: the prover sends a message, or the verifier draws a uniform
challenge, or the run ends with an output. Each challenge is labelled with its claimed error `ε`. -/
inductive Proto (Out : Type) : Type 1
  | done (o : Out)
  | send (Msg : Type) (next : Msg → Proto Out)
  | coin (ε : ℝ≥0) (Ch : Type) [Fintype Ch] (next : Ch → Proto Out)

namespace Proto
variable {Out Out' : Type}

/-- Run `π`, then `f` on its output. -/
def bind : Proto Out → (Out → Proto Out') → Proto Out'
  | done o, f => f o
  | send Msg next, f => send Msg fun m => (next m).bind f
  | @coin _ ε Ch _ next, f => coin ε Ch fun c => (next c).bind f

/-- Round by round: every prefix has a bad set of challenges, of density at most the label, and
`good` holds at the end of every transcript that avoids all bad sets. -/
def RBR (good : Out → Prop) : Proto Out → Prop
  | done o => good o
  | send _ next => ∀ m, RBR good (next m)
  | @coin _ ε Ch _ next => ∃ bad : Ch → Prop, Pr bad ≤ ε ∧ ∀ c, ¬ bad c → RBR good (next c)

/-- `good` holds at the end of every transcript. -/
def All (good : Out → Prop) : Proto Out → Prop
  | done o => good o
  | send _ next => ∀ m, All good (next m)
  | @coin _ _ _ _ next => ∀ c, All good (next c)

/-- Some prover makes `good` hold for all challenges. -/
def Complete (good : Out → Prop) : Proto Out → Prop
  | done o => good o
  | send _ next => ∃ m, Complete good (next m)
  | @coin _ _ _ _ next => ∀ c, Complete good (next c)

/-- Three protocols of the same shape; the labels of the third are the sums. -/
inductive Sum : Proto Out → Proto Out → Proto Out → Prop
  | done (o : Out) : Sum (.done o) (.done o) (.done o)
  | send {Msg : Type} {n n' n'' : Msg → Proto Out} : (∀ m, Sum (n m) (n' m) (n'' m)) →
      Sum (.send Msg n) (.send Msg n') (.send Msg n'')
  | coin {ε ε' : ℝ≥0} {Ch : Type} [Fintype Ch] {n n' n'' : Ch → Proto Out} :
      (∀ c, Sum (n c) (n' c) (n'' c)) → Sum (.coin ε Ch n) (.coin ε' Ch n') (.coin (ε + ε') Ch n'')

/-- A deterministic prover. -/
def Prover : Proto Out → Type
  | done _ => Unit
  | send Msg next => Σ m : Msg, Prover (next m)
  | @coin _ _ Ch _ next => ∀ c : Ch, Prover (next c)

/-- The probability that `good` fails at the end of a run with the given prover. -/
noncomputable def failure (good : Out → Prop) : (π : Proto Out) → π.Prover → ℝ
  | done o, _ => if good o then 0 else 1
  | send _ next, p => failure good (next p.1) p.2
  | @coin _ _ Ch _ next, p => (∑ c, failure good (next c) (p c)) / Fintype.card Ch

/-- The labels along every path add up to at most `e`. -/
def Total : Proto Out → ℝ → Prop
  | done _, e => 0 ≤ e
  | send _ next, e => ∀ m, Total (next m) e
  | @coin _ ε _ _ next, e => ε ≤ e ∧ ∀ c, Total (next c) (e - ε)
end Proto

/-- The end of a run: the statement, the verifier's decision and the extractor's output. -/
structure Outcome (St Wit : Type) where
  st : St
  accept : Prop
  extracted : Option Wit

/-- Round-by-round knowledge soundness: off the bad sets, acceptance implies that the extractor's
output is a witness for the statement. -/
def Proto.Knowledge {St Wit : Type} (Rel : St → Wit → Prop) (π : Proto (Outcome St Wit)) : Prop :=
  π.RBR fun o => o.accept → ∃ w ∈ o.extracted, Rel o.st w

/-- Round-by-round knowledge soundness with doomed prefixes: a doomed complete transcript is rejected; and before a challenge,
either the prefix already fixes a statement and an extracted witness, or the next prefix is doomed
except with probability at most the label. -/
def Proto.Doomed {St Wit : Type} (Rel : St → Wit → Prop) : Proto (Outcome St Wit) → Prop
  | done o => ¬ o.accept
  | send _ next => ∀ m, Doomed Rel (next m)
  | @coin _ ε _ _ next =>
    (∃ st w, Rel st w ∧ ∀ c, (next c).All fun o => o.st = st ∧ o.extracted = some w) ∨
      Pr (fun c => ¬ Doomed Rel (next c)) ≤ ε

/-! ## The compiler -/
section Compile
variable {B K L W M R Ch Q St Wit : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s : ℕ}

/-- The first-round property for the multipliers `z`, all rows and all offsets in `Off`.
`Concl` is `EachDenom Ω k r` (a denominator for each combination) or `CommonDenom k r` (one common denominator). -/
def FirstRound (Off : Set (Fin s → M → Dom → K)) (z : Ch → Fin s → W → K[X]) (N As : ℕ)
    (Concl : (W → M → Dom → B) → Finset Dom → Prop) (ε : ℝ) : Prop :=
  ∀ U₀ ∈ Off, ∀ U, Pr (fun χ => ¬ ForAllResponses N As U₀ U (z χ) (Concl U)) ≤ ε

/-- The points `pts q` all fall in a given set of at most `Θ` points with probability at most `ε`. -/
def LastRound (pts : Q → Set Dom) (Θ : ℕ) (ε : ℝ) : Prop :=
  ∀ T : Finset Dom, #T ≤ Θ → Pr (fun q => pts q ⊆ T) ≤ ε

/-- One point in each stratum. -/
def stratified {t : ℕ} (str : Fin t → Finset Dom) (x : ∀ q, str q) : Set Dom :=
  Set.range fun q => (x q : Dom)

/-- Tuples `φ = (P_i / D)` with `deg D ≤ r` and `deg P_i < k + r`. -/
def IsFr (k r : ℕ) (φ : R → RatFunc B) : Prop :=
  ∃ (D : B[X]) (P : R → B[X]), D ≠ 0 ∧ D.natDegree ≤ r ∧
    ∀ i, (P i).degree < (k + r : ℕ) ∧ φ i = rat (P i) / rat D

/-- Any algorithm that solves the linear system `D U_i = P_i` on `S` when it has a solution. -/
structure Solver (k r : ℕ) (Dom : Finset B) (W M : Type) where
  D : (W → M → Dom → B) → Finset Dom → B[X]
  P : (W → M → Dom → B) → Finset Dom → W × M → B[X]
  spec : ∀ U S, CommonDenom k r U S → Frac k r S (fun i => U i.1 i.2) (D U S) (P U S)

/-- The fractions `φ(U, S)` that the extractor computes. -/
noncomputable def Solver.fracs {k r : ℕ} (A : Solver k r Dom W M) (U : W → M → Dom → B)
    (S : Finset Dom) (i : W × M) : RatFunc B := rat (A.P U S i) / rat (A.D U S)

/-- What the inner verifier ends with: its clear checks, and polynomials `E_l(X, V_1, …, V_w)`. -/
structure Final (R L : Type) [Field L] where
  ok : Prop
  eqs : Set (MvPolynomial R L[X])

/-- `E(x, v)` at a point `x` of the domain and a column `v`. -/
noncomputable def atPoint (E : MvPolynomial R L[X]) (x : Dom) (v : R → B) : L :=
  ev (MvPolynomial.aeval (fun i => C (algebraMap B L (v i))) E) x

/-- `E(X, φ) ∈ L(X)`. -/
noncomputable def atFracs (E : MvPolynomial R L[X]) (φ : R → RatFunc B) : RatFunc L :=
  MvPolynomial.aeval (fun i => subst (φ i) (rat X)) E

/-- `wt(E)`: the maximum over monomials `X^a V^b` of `a + |b|(k+r-1) + (e-|b|) r`, `e = deg_V E`. -/
noncomputable def wt (k r : ℕ) (E : MvPolynomial R L[X]) : ℕ :=
  E.support.sup fun b =>
    (E.coeff b).natDegree + (∑ i, b i) * (k + r - 1) + (E.totalDegree - ∑ i, b i) * r

/-- Sound for fixed fractions, through equations of weight at most `Θ`. -/
def SoundForFractions (k r Θ : ℕ) (Rd : (R → RatFunc B) → Option Wit) (Rel : Wit → Prop)
    (π : Proto (Final R L)) : Prop :=
  ∀ φ, IsFr k r φ → (¬ ∃ w ∈ Rd φ, Rel w) →
    π.RBR fun o => ¬ o.ok ∨ ∃ E ∈ o.eqs, wt k r E ≤ Θ ∧ atFracs E φ ≠ 0

/-- The state before the points are drawn: statement, rows, the set `S(g)`, the end of `π`. -/
structure State (St W M L : Type) [Field L] (Dom : Finset B) where
  st : St
  U : W → M → Dom → B
  S : Finset Dom
  fin : Final (W × M) L

/-- The verifier accepts the points `T`: the clear checks hold, and every point lies in `S(g)` and
satisfies all equations. -/
def State.accepts (p : State St W M L Dom) (T : Set Dom) : Prop :=
  p.fin.ok ∧ ∀ x ∈ T, x ∈ p.S ∧ ∀ E ∈ p.fin.eqs, atPoint E x (fun i => p.U i.1 i.2 x) = 0

/-- After the first challenge: the response `g`, the statement, the inner protocol `π`. -/
noncomputable def respond (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (z : Fin s → W → K[X])
    (N : ℕ) (π : St → Proto (Final (W × M) L)) : Proto (State St W M L Dom) :=
  .send (Fin s → M → degreeLT K N) fun g =>
  .send St fun st =>
  (π st).bind fun o =>
  .done ⟨st, U, agree U₀ U z fun a c => g a c, o⟩

/-- All rounds before the points: the oracle `(U₀, U)`; the challenge `z`; then `respond`. -/
noncomputable def commit (Off : Set (Fin s → M → Dom → K)) (ε₁ : ℝ≥0) (z : Ch → Fin s → W → K[X])
    (N : ℕ) (π : Ch → St → Proto (Final (W × M) L)) : Proto (State St W M L Dom) :=
  .send (Off × (W → M → Dom → B)) fun U =>
  .coin ε₁ Ch fun χ =>
  respond U.1.1 U.2 (z χ) N (π χ)

/-- The last round. The extractor `ext` reads the rows and the set `S(g)` only. -/
noncomputable def points (εq : ℝ≥0) (pts : Q → Set Dom)
    (ext : (W → M → Dom → B) → Finset Dom → Option Wit) (p : State St W M L Dom) :
    Proto (Outcome St Wit) :=
  .coin εq Q fun q => .done ⟨p.st, p.accepts (pts q), ext p.U p.S⟩

/-- The compiled oracle proof. -/
noncomputable def compile (Off : Set (Fin s → M → Dom → K)) (ε₁ : ℝ≥0) (z : Ch → Fin s → W → K[X])
    (N : ℕ) (π : Ch → St → Proto (Final (W × M) L)) (εq : ℝ≥0) (pts : Q → Set Dom)
    (ext : (W → M → Dom → B) → Finset Dom → Option Wit) : Proto (Outcome St Wit) :=
  (commit Off ε₁ z N π).bind (points εq pts ext)

/-- Several provers (the coordinates `M`) share `z`; a subset `J`, chosen after `z`, answers. -/
noncomputable def compileSubset (ε₁ : ℝ≥0) (z : Ch → Fin s → W → K[X]) (N : ℕ)
    (π : ∀ J : Finset M, St → Proto (Final (W × J) L)) (εq : ℝ≥0) (pts : Q → Set Dom)
    (ext : ∀ J : Finset M, (W → J → Dom → B) → Finset Dom → Option Wit) : Proto (Outcome St Wit) :=
  .send ((Fin s → M → Dom → K) × (W → M → Dom → B)) fun U =>
  .coin ε₁ Ch fun χ =>
  .send (Finset M) fun J =>
  (respond (fun a (c : J) => U.1 a c) (fun i (c : J) => U.2 i c) (z χ) N (π J)).bind
    (points εq pts (ext J))

/-- For every set `𝒜` of columns, if the accepted last challenges with all
points in `𝒜` have density above `εq`, then the system `D U_i = P_i` on `S(g) ∩ 𝒜` has a solution
and every solution gives a witness. -/
def State.Columns (p : State St W M L Dom) (k r : ℕ) (Rd : (W × M → RatFunc B) → Option Wit)
    (Rel : St → Wit → Prop) (εq : ℝ) (pts : Q → Set Dom) : Prop :=
  ∀ 𝒜 : Finset Dom, εq < Pr (fun q => p.accepts (pts q) ∧ pts q ⊆ 𝒜) →
    CommonDenom k r p.U (p.S ∩ 𝒜) ∧ ∀ D P, Frac k r (p.S ∩ 𝒜) (fun i => p.U i.1 i.2) D P →
      ∃ w ∈ Rd fun i => rat (P i) / rat D, Rel p.st w

/-- The tuples of fractions that agree with the rows on some set of at least `A` points. -/
def fracList (k r As : ℕ) (U : R → Dom → B) : Set (R → RatFunc B) :=
  {φ | ∃ S D P, As ≤ #S ∧ Frac k r S U D P ∧ φ = fun i => rat (P i) / rat D}

/-- The equation `g(X) - ∑_i M_i(X) V_i`. -/
noncomputable def linEq (g : L[X]) (Mu : R → L[X]) : MvPolynomial R L[X] :=
  MvPolynomial.C g - ∑ i, MvPolynomial.C (Mu i) * MvPolynomial.X i
end Compile

/-! ## The second polynomial -/
section Second
variable {B₀ B F I R J : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J]

/-- A monic `σ ∈ B[X]` of degree `μ ≥ 1` and a `B₀`-basis `(b_u)` of `B[X]_{<μ}`. -/
structure Split (B₀ B I : Type) [Field B₀] [Field B] [Algebra B₀ B] (μ : ℕ) where
  sg : B[X]
  monic : sg.Monic
  deg : sg.natDegree = μ
  pos : 0 < μ
  b : Module.Basis I B₀ (degreeLT B μ)

variable {μ : ℕ} (σ : Split B₀ B I μ)

/-- `∑_u b_u f_u(σ(X))`. -/
noncomputable def Split.asm (f : I → B₀[X]) : B[X] := ∑ u, σ.b u * aeval σ.sg (f u)

/-- The components `(p_u)` of `p`: the inverse of the bijection `asm`. -/
noncomputable def Split.cmp (p : B[X]) : I → B₀[X] := Function.invFun σ.asm p

/-- `∑_u b_u φ_u(σ(X))` for fractions `φ_u ∈ B₀(Y)`. -/
noncomputable def Split.asmRat (φ : I → RatFunc B₀) : RatFunc B :=
  ∑ u, rat (σ.b u) * subst (φ u) (rat σ.sg)

/-- The components `(φ_u)` of a fraction: the inverse of the bijection `asmRat`. -/
noncomputable def Split.cmpRat (φ : RatFunc B) : I → RatFunc B₀ := Function.invFun σ.asmRat φ

/-- `∑_j y_j f_j ∈ F[Y]`. -/
noncomputable def fold (y : J → F) (f : J → B₀[X]) : F[X] :=
  ∑ j, C (y j) * (f j).map (algebraMap B₀ F)

/-- `h* = ∑_j y_j φ_j ∈ F(Y)`. -/
noncomputable def foldRat (y : J → F) (φ : J → RatFunc B₀) : RatFunc F :=
  ∑ j, rat (C (y j)) * subst (φ j) (rat X)

/-- `(Φ, M)` realises the weights `y` at `ζ` with multipliers of degree at most `d`. -/
structure Realises (ζ : F) (y : R × I → F) (d : ℕ) (Φ : B[X] → F) (Mu : R → B[X]) : Prop where
  add : ∀ p p', Φ (p + p') = Φ p + Φ p'
  semi : ∀ (q : B₀[X]) p, Φ (aeval σ.sg q * p) = aeval ζ q * Φ p
  deg : ∀ i, (Mu i).natDegree ≤ d
  weight : ∀ i u, Φ (Mu i * σ.b u) = y (i, u)

/-- The digits `p_a` of the expansion `p = ∑_a p_a σ^a`, `deg p_a < μ`. -/
noncomputable def digit (sg : B[X]) : ℕ → B[X] → B[X]
  | 0, p => p %ₘ sg
  | a + 1, p => digit sg a (p /ₘ sg)

/-- `λ(p) = ∑_a τ(coefficient of X^(μ-1) in p_a) Y^a`. -/
noncomputable def Split.lam (τ : B →ₗ[B₀] B₀) (p : B[X]) : B₀[X] :=
  ∑ a ∈ range (p.natDegree + 1), monomial a (τ ((digit σ.sg a p).coeff (μ - 1)))

/-- `(b*_u)` has degree below `μ` and `λ(b*_u b_v) = [u = v]`. -/
def Split.IsDual (τ : B →ₗ[B₀] B₀) (bs : I → B[X]) : Prop :=
  (∀ u, (bs u).degree < μ) ∧ ∀ u v, σ.lam τ (bs u * σ.b v) = if u = v then 1 else 0

/-- `ζ` is a generator: `B₀(ζ) = F`. -/
def IsGenerator (B₀ : Type) [Field B₀] [Algebra B₀ F] (ζ : F) : Prop :=
  IntermediateField.adjoin B₀ {ζ} = ⊤

/-- `[y]`: the polynomial over `B₀` of degree below `c = [F : B₀]` with value `y` at `ζ`. -/
noncomputable def rep (B₀ : Type) [Field B₀] [Algebra B₀ F] (ζ y : F) : B₀[X] :=
  Classical.epsilon fun q => q.degree < Module.finrank B₀ F ∧ aeval ζ q = y

/-- The multipliers `M_i = ∑_u b*_u [y_(i,u)](σ(X))`. -/
noncomputable def Split.multiplier (bs : I → B[X]) (y : R × I → F) (ζ : F) (i : R) : B[X] :=
  ∑ u, bs u * aeval σ.sg (rep B₀ ζ (y (i, u)))

/-- The points of `S` that pass: `g₂(x) = ∑_i M_i(x) U_i(x)`. -/
noncomputable def passing {Dom : Finset B} (S : Finset Dom) (U : R → Dom → B) (Mu : R → B[X])
    (g₂ : B[X]) : Finset Dom := {x ∈ S | ev g₂ x = ∑ i, ev (Mu i) x * U i x}
end Second

/-! ## The inner protocols -/
section Tables
variable {B₀ B F I R J O : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J] {μ : ℕ}

/-- A table of polynomials of degree below `H`. -/
abbrev Table (B₀ J : Type) [Field B₀] (H : ℕ) : Type := J → degreeLT B₀ H

/-- Sound for fixed tables: for each table that is no witness, `∑ y f ∉ C` off the bad sets. -/
def S1 {H : ℕ} (Rel : Table B₀ J H → Prop) (π : Proto O) (y : O → J → F) (Adm : O → Set F[X]) :
    Prop := ∀ f, ¬ Rel f → π.RBR fun o => fold (y o) (fun j => (f j : B₀[X])) ∉ Adm o

/-- For each fixed nonzero `l` over `B₀`, `⟨y, l⟩ ≠ 0` off the bad sets. -/
def S2 (B₀ : Type) [Field B₀] [Algebra B₀ F] (π : Proto O) (y : O → J → F) : Prop :=
  ∀ l : J → B₀, l ≠ 0 → π.RBR fun o => ∑ j, y o j * algebraMap B₀ F (l j) ≠ 0

/-- The table whose rows `∑_u b_u f_(i,u)(σ)` are the given fractions, or ⊥. -/
noncomputable def Split.table (σ : Split B₀ B I μ) (H : ℕ) (φ : R → RatFunc B) :
    Option (Table B₀ (R × I) H) :=
  if h : ∃ f : Table B₀ (R × I) H, ∀ i, φ i = rat (σ.asm fun u => f (i, u)) then some h.choose
  else none

/-- A `B₀`-linear map from fractions to polynomials of degree below `H` that fixes the latter. -/
structure Projection (B₀ : Type) [Field B₀] (H : ℕ) where
  pr : RatFunc B₀ →ₗ[B₀] degreeLT B₀ H
  fix : ∀ f : degreeLT B₀ H, pr (rat f) = f

/-- `π`; `h`; `ζ ∈ Z`; `g₂`. Clear checks `h ∈ C` and `Φ(g₂) = h(ζ)`; equation `g₂ = ∑ M_i V_i`. -/
noncomputable def second (π : Proto O) (Adm : O → Set F[X]) (H : ℕ) (εζ : ℝ≥0) (Z : Finset F)
    (k₂ : ℕ) (Φ : O → F → B[X] → F) (Mu : O → F → R → B[X]) : Proto (Final R B) :=
  π.bind fun o =>
  .send (degreeLT F H) fun h =>
  .coin εζ Z fun ζ =>
  .send (degreeLT B k₂) fun g₂ =>
  .done ⟨h.1 ∈ Adm o ∧ Φ o ζ g₂ = h.1.eval ζ.1, {linEq g₂ (Mu o ζ)}⟩

/-- The tuple of polynomials of degree below `k` equal to the given fractions, or ⊥. -/
noncomputable def polys (k : ℕ) (φ : R → RatFunc B₀) : Option (Table B₀ R k) :=
  if h : ∃ f : Table B₀ R k, ∀ i, φ i = rat (f i) then some h.choose else none

/-- Direct fold: `π`; `h`. Clear check `h ∈ C`; equation `h = ∑ y_i V_i`. -/
noncomputable def direct (π : Proto O) (y : O → R → F) (Adm : O → Set F[X]) (k : ℕ) :
    Proto (Final R F) :=
  π.bind fun o =>
  .send (degreeLT F k) fun h =>
  .done ⟨h.1 ∈ Adm o, {linEq h fun i => C (y o i)}⟩

/-- The fractions modulo `σ`, if they have a common denominator prime to `σ`, or ⊥. -/
noncomputable def modulo (sg : B[X]) (φ : R → RatFunc B) : Option (R → AdjoinRoot sg) :=
  if h : ∃ (f : R → AdjoinRoot sg) (D : B[X]) (P : R → B[X]), IsCoprime D sg ∧ D ≠ 0 ∧
    ∀ i, φ i = rat (P i) / rat D ∧ .mk sg D * f i = .mk sg (P i) then some h.choose else none

/-- Reading modulo `σ`: `π`; `g₂`. Clear check `g₂ mod σ ∈ C`; equation `g₂ = ∑ M_i V_i`. -/
noncomputable def reading (sg : B[X]) (π : Proto O) (Mu : O → R → B[X])
    (Adm : O → Set (AdjoinRoot sg)) (k₂ : ℕ) : Proto (Final R B) :=
  π.bind fun o =>
  .send (degreeLT B k₂) fun g₂ =>
  .done ⟨.mk sg g₂ ∈ Adm o, {linEq g₂ (Mu o)}⟩

/-- Unique decoding, row by row: the polynomials of degree below `k` that differ from the rows on at
most `r` points of `S` each, or ⊥. -/
noncomputable def decode {Dom : Finset B} (k r : ℕ) (U : R → Dom → B) (S : Finset Dom) :
    Option (Table B R k) :=
  if h : ∃ f : Table B R k, ∀ i, #{x ∈ S | ev (f i : B[X]) x ≠ U i x} ≤ r then some h.choose
  else none

/-- The folding rounds. The weights are `y_i = v_i(ξ_1, …, ξ_n)` for fixed polynomials
`v_i`, where `ξ_1, …, ξ_n` are, in this order, some of the challenges of `π`. The protocol `π'` is
`π` with the label of each such round raised by `a δ / |Al|`, `δ` the degree in that variable. -/
inductive Folds (a : ℕ) (y : O → R → F) :
    Proto O → Proto O → (n : ℕ) → (R → MvPolynomial (Fin n) F) → Prop
  | done (o : O) : Folds a y (.done o) (.done o) 0 fun i => .C (y o i)
  | send {Msg : Type} {next next' : Msg → Proto O} {n v} :
    (∀ m, Folds a y (next m) (next' m) n v) → Folds a y (.send Msg next) (.send Msg next') n v
  | other {ε : ℝ≥0} {Ch : Type} [Fintype Ch] {next next' : Ch → Proto O} {n v} :
    (∀ c, Folds a y (next c) (next' c) n v) → Folds a y (.coin ε Ch next) (.coin ε Ch next') n v
  | fold {ε : ℝ≥0} {Al : Finset F} {next next' : Al → Proto O} {n v} (δ : ℕ) :
    (∀ i, (v i).degreeOf 0 ≤ δ) →
    (∀ ξ : Al, Folds a y (next ξ) (next' ξ) n fun i =>
      MvPolynomial.aeval (Fin.cons (.C ξ) .X) (v i)) →
    Folds a y (.coin ε Al next) (.coin (ε + a * δ / #Al) Al next') (n + 1) v

/-- The hypothesis of the folding theorem: after any prefix, on which they may depend, `B`-independent
polynomials `v_i` are fixed and the rest of the protocol folds with them. -/
inductive FoldsAfter (B : Type) [Field B] [Algebra B F] (a : ℕ) (y : O → R → F) :
    Proto O → Proto O → Prop
  | start {π π' n v} : LinearIndependent B v → Folds a y π π' n v → FoldsAfter B a y π π'
  | send {Msg : Type} {next next' : Msg → Proto O} : (∀ m, FoldsAfter B a y (next m) (next' m)) →
    FoldsAfter B a y (.send Msg next) (.send Msg next')
  | coin {ε : ℝ≥0} {Ch : Type} [Fintype Ch] {next next' : Ch → Proto O} :
    (∀ c, FoldsAfter B a y (next c) (next' c)) → FoldsAfter B a y (.coin ε Ch next) (.coin ε Ch next')
end Tables
end PolyMultLevels
