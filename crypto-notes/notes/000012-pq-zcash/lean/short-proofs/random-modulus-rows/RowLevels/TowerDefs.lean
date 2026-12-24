import RowLevels.DescentStepDefs
import ProjectedQuotients.CompilerDefinitions
/-! Definitions for the last level and the tower. Vec, nrm, Names, Short, readPart, wt, epsLongG, epsG
are the shared proximity definitions; d = k - 1. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

/-- The last level: w rows over F at the places idx of the cube, p samples; ent reads the entries of a
component; Z is F°, or any nonempty set of generators. -/
structure Last (B F : Type) [Field B] [Field F] [Algebra B F] where
  (R ν μ H d w p c : ℕ)
  σ : Split B B (Fin ν → Bool) μ
  hk : d + 1 = μ * H
  θ : Basis (Fin c) B F
  idx : Fin w ↪ (Fin R → Bool)
  ent : Fin H → Dual F F[X]
  Z : Finset F
  hZ : ∀ ζ ∈ Z, IsGenerator B ζ
  ne : Z.Nonempty

namespace Last
variable (L : Last B F)
/-- The c w rows over B. -/
abbrev W := Fin L.w × Fin L.c
noncomputable def rows (U : B → Fin L.w → F) (x : B) (i : L.W) : B := L.θ.repr (U x i.1) i.2
/-- Packed samples on one set: ψ_(r,a) = θ_a α^r. -/
noncomputable def short : ProjQuotientTest.Short B F L.W L.p L.w where
  A _ := L.Z
  gen _ := L.hZ
  ne _ := L.ne
  a i := i.1
  lt i := i.1.2
  lam i := L.θ i.2
  ind _ := L.θ.linearIndependent.comp _ fun a b h =>
    Subtype.ext (Prod.ext (Fin.ext (a.2.trans b.2.symm)) h)
/-- σ - ζ. -/
noncomputable def M (ζ : F) : F[X] := L.σ.sg.map (algebraMap B F) - C ζ
/-- v' = Σ X_u v'_u. -/
noncomputable def vpoly (v' : (Fin L.ν → Bool) → F) : F[X] := ∑ u, C (v' u) * (L.σ.b u : B[X]).map (algebraMap B F)
/-- x passes; s i = (ξ_i, α_i), W(x) = Σ ρ_r U_r(x), γ = (γ_i, γ). -/
def Pass (U : B → Fin L.w → F) (s : L.short.Coins) (v : Fin L.p → F) (ρ : Fin L.w → F) (ζ : F)
    (v' : (Fin L.ν → Bool) → F) (γ : (Fin L.p → F) × (Fin L.μ → F)) (g : B[X]) (x : B) : Prop :=
  g.eval x = Algebra.trace B F
    (∑ i, γ.1 i * ((∑ r : Fin L.w, (s i).2 ^ (r : ℕ) * U x r - v i) / (algebraMap B F x - (s i).1)) +
      ((poly γ.2).eval (algebraMap B F x) * ∑ r, ρ r * U x r -
        (poly γ.2 * L.vpoly v' %ₘ L.M ζ).eval (algebraMap B F x)) / (L.M ζ).eval (algebraMap B F x))
/-- pp φ: component u of row r, over F. -/
noncomputable def pp (φ : ProjQuotientTest.Vec B L.W) (r : Fin L.w) (u : Fin L.ν → Bool) : F[X] :=
  PolyMultLevels.fold L.θ fun a => (ProjQuotientTest.readPart L.σ L.H φ).getD 0 ((r, a), u)
/-- (D, P) with D ≠ 0, of norm at most m, with D U = P on S. -/
def Solves (U : B → Fin L.w → F) (m : ℕ) (S : Finset B) (χ : ProjQuotientTest.Vec B L.W) : Prop :=
  χ.1 ≠ 0 ∧ ProjQuotientTest.nrm L.d χ ≤ m ∧ ∀ x ∈ S, ProjQuotientTest.Fits id (L.rows U) χ x
/-- The conclusion Names on the found columns Dom, s = 1, c' = c. -/
def Names (Dom : Finset B) (U : B → Fin L.w → F) (As r r₀ : ℕ) (ε₁ εγ : ℝ) : Prop :=
  ProjQuotientTest.Names L.d (Subtype.val : Dom → B) (fun x => L.rows U x.1) L.short.psi 1 As r r₀ L.c ∅ ε₁ εγ

abbrev Words := ((Fin L.R → Bool) × (Fin L.ν → Bool)) × Fin L.H
/-- The words of a table. -/
def words : ((Fin L.R → Bool) → (Fin L.ν → Bool) → F[X]) →ₗ[F] (L.Words → F) where
  toFun T x := L.ent x.2 (T x.1.1 x.1.2)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun x => (L.ent x.2).map_smul _ _
/-- The table pp φ, other rows being 0. -/
noncomputable def tab (φ : ProjQuotientTest.Vec B L.W) : (Fin L.R → Bool) → (Fin L.ν → Bool) → F[X] :=
  ∑ r, Pi.single (L.idx r) (L.pp φ r)
end Last

/-- A level with all levels above it. It takes the rounds that make a claim on its words (the steps up to the switch, or the final
equations and the switch of the level below; they also say whether their checks hold), runs them after its opening step, and ends in
acceptance and in a property of tables that ties them to its oracle. -/
abbrev Stage (F X : Type) [Field F] := Proto (Prop × Dual F (X → F) × F) → Proto (Prop × ((X → F) → Prop))

/-- If the inserted rounds leave a false claim on each fixed table that is not good, acceptance off the bad
sets gives a good table, tied to the oracle. -/
def Stage.Sound {X : Type} (s : Stage F X) : Prop :=
  ∀ (cl : Proto (Prop × Dual F (X → F) × F)) (Good : (X → F) → Prop),
    (∀ φ, ¬ Good φ → cl.RBR fun c => c.1 → c.2.1 φ ≠ c.2.2) → (s cl).RBR fun o => o.1 → ∃ φ, o.2 φ ∧ Good φ

/-- The last level on the domain Dom₀: found columns and oracle; samples; v; the claim; R + ν sum rounds; h; ζ;
v'; γ; g; points. Tie: the table is pp φ, and φ is the fraction of a solution on all passing found columns. -/
noncomputable def Last.stage (L : Last B F) (Dom₀ : Finset B) (As m : ℕ) (ε₁ εζ εγ εq : ℝ≥0) {Q : Type} [Fintype Q]
    {t : ℕ} (pts : Q → Fin t → B) : Stage F L.Words := fun cl =>
  .send ({D // D ⊆ Dom₀} × (B → Fin L.w → F)) fun U => .coin ε₁ L.short.Coins fun s => .send (Fin L.p → F) fun v =>
  cl.bind fun c =>
  (cubeRounds L.R (fun b => c.2.1 ∘ₗ L.words ∘ₗ LinearMap.single F _ b) c.2.2).bind fun o =>
  (cubeRounds L.ν (fun u => o.2.1 ∘ₗ LinearMap.single F _ u) o.2.2).bind fun o' =>
  .send (degreeLT F L.H) fun h => .coin εζ L.Z fun ζ => .send ((Fin L.ν → Bool) → F) fun v' =>
  .coin εγ ((Fin L.p → F) × (Fin L.μ → F)) fun γ => .send (degreeLT B L.d) fun g => .coin εq Q fun q =>
  let S := {x ∈ U.1.1 | L.Pass U.2 s v (fun r => eqw o.1 (L.idx r)) ζ v' γ g x}
  .done (c.1 ∧ o'.2.1 h = o'.2.2 ∧ ∑ u, eqw o'.1 u * v' u = h.1.eval ζ.1 ∧ ∀ i, pts q i ∈ S,
    fun T => As ≤ #S ∧ ∃ φ χ, ProjQuotientTest.IsFrac φ ∧ T = L.words (L.tab φ) ∧ L.Solves U.2 m S χ ∧
      ∀ i, χ.1 * φ.2 i = φ.1 * χ.2 i)

/-- The level l on a set of found columns. -/
def Lvl.on (l : Lvl B F) (D : {D // D ⊆ l.c.Dom ∧ l.c.k < #D}) : Lvl B F :=
  { l with c := { l.c with Dom := D.1, lt := D.2.2 } }

/-- An inner level below the stage up: found columns and oracle; samples; values and first slopes; the claim;
the rounds before the final equations; then up, with the final equations and the switch inserted. Tie: the table is the one member of Λ_0. -/
noncomputable def Lvl.stage (l : Lvl B F) {Ξ Q J X : Type} [Fintype Ξ] [Fintype Q] [Fintype J] [Fintype X]
    {τ r t : ℕ} (a m : ℕ) (z : Ξ → l.c.Pts τ (r + 1)) (εs εf εχ ε₈ εq : ℝ≥0) (pts : Q → Fin t → B) (es : J → F)
    (bas : J → X → B[X]) (up : Stage F X) : Stage F ((Fin (r + 1) → Bool) × Fin l.c.k) := fun cl =>
  .send ({D // D ⊆ l.c.Dom ∧ l.c.k < #D} × (B → Tab (r + 1) F)) fun U => .coin εs Ξ fun ξ =>
  .send ((Fin τ → F) × (Fin τ → F)) fun v => cl.bind fun c =>
  ((l.on U.1).run εf εχ ε₈ (z ξ) v.1 v.2 (c.2.1.comp words) c.2.2).bind fun o =>
  (up ((handOn o.2 (fun x => foldAll l.c.lag o.1 (U.2 x)) εq pts m es bas).bind fun c' =>
    .done (∀ i, pts c'.1 i ∈ U.1.1, c'.2))).bind fun e =>
  .done (c.1 ∧ o.2.Test ∧ e.1,
    fun T => ∃ φ, (l.on U.1).Lam0 a (fun x => U.2 x.1) (z ξ) v.1 v.2 = {φ} ∧ T = words φ)

/-- Towers of any height whose levels meet the last-level lemma (top) and the fold lemma, with the errors of the lemmas. -/
inductive Tower (B F : Type) [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] :
    (X : Type) → Stage F X → Prop
  | last (L : Last B F) (Dom₀ : Finset B) {As r r₀ m t : ℕ} {ε₁ εγ εγ' εq : ℝ≥0} {Q : Type} [Fintype Q]
      (pts : Q → Fin t → B) (h2 : 2 ≤ L.c) (hm : r₀ ≤ m) (hA : L.d + 1 + r ≤ As) (hA' : L.d + 1 + 2 * m ≤ As)
      (h : ∀ D ⊆ Dom₀, ∀ U, L.Names D U As r r₀ ε₁ εγ)
      (hγ : εγ + ProjQuotientTest.wt (Fintype.card B) #Dom₀ 1 0 (m + 1) ≤ εγ')
      (hq : ∀ T : Finset B, #T < As → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq) :
      Tower B F _ (L.stage Dom₀ As m ε₁ ((L.H - 1 + r₀ : ℕ) / #L.Z) εγ' εq pts)
  | inner (l : Lvl B F) {Ξ Q J X : Type} [Fintype Ξ] [Fintype Q] [Fintype J] [Fintype X]
      {τ r t m nZ As a j j₁ D : ℕ} {κ ε' ε'' εq : ℝ≥0} (z : Ξ → l.c.Pts τ (r + 1)) (hκ : l.c.Kills z κ)
      (h0 : 0 < nZ) (hZ : nZ ≤ #l.Z) (h' : 0 < ε') (h'' : 0 < ε'')
      (h : Cond (Fintype.card B) (Fintype.card F) (finrank B F) l.c.n l.c.k l.μ l.e (r + 1) As a j j₁ D)
      (pts : Q → Fin t → B) (hq : ∀ T : Finset B, #T < As → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq)
      (hm : finrank B F = 2 ^ m) (e : Basis J B F) (es : J → F)
      (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0)
      (bas : J → X → B[X]) (hb : ∀ j x, (bas j x).degree < l.N₁) {up : Stage F X} (hup : Tower B F X up) :
      Tower B F _ (l.stage a m z (errS (Fintype.card F) l.c.n l.c.k (r + 1) a D κ)
        (errF (Fintype.card F) l.c.n l.c.k (r + 1) a j D κ)
        (errX (Fintype.card F) (finrank B F) nZ l.c.n l.c.k l.μ l.e l.τ' As j₁ ε' ε'')
        (errRounds (Fintype.card F) (finrank B F) nZ l.H l.τ' ε' ε'') εq pts es bas up)
end BlockRowFolds
