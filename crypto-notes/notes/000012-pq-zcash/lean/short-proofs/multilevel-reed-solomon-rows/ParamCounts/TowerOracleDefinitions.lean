import ParamCounts.DeferredTowerDefinitions
/-! Definitions for towers as oracle proofs: the verifier sees opened columns only. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {Pos Col Out Wit B F J O Ξ Y Q A Γ T : Type} [Inhabited Col] [Field B] [Field F] [Algebra B F]
  [Fintype J]

/-- After the oracles `Us`, off the bad sets: if the verifier accepts, `ext` computes a witness from the clear
transcript and the oracles. -/
def Knows (ι : Iop Pos Col (Out × Prop)) (Us : List (Pos → Col)) (ext : Out → List (Pos → Col) → Wit)
    (Rel : Out → Wit → Prop) : Prop :=
  (ι.toProto Us).RBR fun o => Us <+: o.2 ∧ (o.1.2 → Rel o.1.1 (ext o.1.1 o.2))

/-- As Knows, and the witness lies in a list of at most ℒ members that the next oracle fixes. -/
def KnowsListed (ℒ : ℕ) (ι : Iop Pos Col (Out × Prop)) (Us : List (Pos → Col))
    (ext : Out → List (Pos → Col) → Wit) (Rel : Out → Wit → Prop) : Prop :=
  ∃ 𝒯 : (Pos → Col) → Finset Wit, (∀ U, #(𝒯 U) ≤ ℒ) ∧
    Knows ι Us (fun o Vs => (Vs[Us.length]?.getD default, ext o Vs)) fun o w => w.2 ∈ 𝒯 w.1 ∧ Rel o w.2

omit [Inhabited Col] in
/-- What is left of an oracle proof after its first oracle. -/
def afterCommit : Iop Pos Col Out → Iop Pos Col Out
  | .commit next => next
  | ι => ι

section
variable [Fintype F] [Fintype Ξ] [Fintype Q] [Fintype A] [Fintype Γ] [Fintype T] {n : ℕ}

/-- The sumcheck rounds of `handDownDeferred` for the merging weights `c`. -/
noncomputable def termRounds (c : A → F) (w : A → (Fin n → Bool) → Dual F F[X]) (tm : A → T → Term F n)
    (v : A → F) : Proto ((Fin n → F) × Dual F F[X] × F) :=
  (cubeRounds n (fun b => ∑ a, c a • w a b) (∑ a, c a * v a)).bind fun o =>
    .done (o.1, o.2.1, o.2.2 - ∑ a, c a * ∑ t, (tm a t).at o.1)

/-- `earlyDown`; the equations are computed from the columns of oracle `j` that are opened at `pts q`. -/
noncomputable def earlyIop (j : ℕ) (pts : Q → List Pos) (ℒ : ℕ) (η εq εm : ℝ≥0) (cf : Γ → A → F)
    (w : (Pos → Col) → Ξ → Y → Q → A → (Fin n → Bool) → Dual F F[X])
    (tm : (Pos → Col) → Ξ → Y → Q → A → T → Term F n) (v : (Pos → Col) → Ξ → Y → Q → A → F) :
    Iop Pos Col ((Fin n → F) × Dual F F[X] × F) :=
  .coin (ℒ.choose 2 * η) Ξ fun ξ => .send Y fun υ => .coin (εq + ℒ * εm) (Q × Γ) fun c =>
  (Iop.readAll j (pts c.1)).bind fun U =>
  .lift ((termRounds (cf c.2) (w U ξ υ c.1) (tm U ξ υ c.1) (v U ξ υ c.1)).times ℒ)

/-- `clearRounds` with `handDownDeferred`, in the same way. -/
noncomputable def clearIop (B : Type) [Field B] [Algebra B F] (H : ℕ) (idx : J → Fin n → Bool) (j : ℕ)
    (pts : Q → List Pos) (εq εm : ℝ≥0) (cf : Γ → A → F)
    (w : (Pos → Col) → Q → A → (Fin n → Bool) → Dual F F[X]) (tm : (Pos → Col) → Q → A → T → Term F n)
    (v : (Pos → Col) → Q → A → F) : Iop Pos Col (Table B J H × Prop) :=
  .send (Table B J H) fun f => .coin (εq + εm) (Q × Γ) fun c =>
  (Iop.readAll j (pts c.1)).bind fun U =>
  .lift ((termRounds (cf c.2) (w U c.1) (tm U c.1) (v U c.1)).bind fun o =>
    .done (f, o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2))
end

/-- A one-row level with the list property `(ℒ, r')` for all oracles whose columns are `ok`. `fr ζ U S` is the
tuple that the solver finds on the passing points `S`. -/
structure Level (F I W Ch : Type) {B : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
    [Fintype Ch] (Dom : Finset B) (H : ℕ) where
  (μ N t r' As ℒ : ℕ)
  (εz ε : ℝ≥0)
  σ : Split B B I μ
  z : Ch → W → B[X]
  Z : Finset F
  pr : Projection B H
  ok : (W → B) → Prop
  fr : F → (W → Dom → B) → Finset Dom → W → RatFunc B
  hz : ∀ χ i, (z χ i).natDegree ≤ t
  hZ : ∀ ζ ∈ Z, IsGenerator B ζ
  hε : ℒ * ((H + r' - 1 : ℕ) / #Z) + εz ≤ ε
  list : ∀ (O : Type) (Mu : O → F → W → B[X]),
    (∀ o, ∀ ζ ∈ Z, ∀ i, (Mu o ζ i).natDegree ≤ finrank B F * μ + t) →
    ∀ U : W → Dom → B, (∀ x, ok fun i => U i x) →
    let ψ := fun (p : Hand (W → Dom → B) O F Ch) i => Mu p.out p.ζ i + aeval σ.sg (minpoly B p.ζ) * z p.late i
    ∃ Λ, ListProperty σ H ℒ r' (.done U) (fun _ => Λ) 0 Z εz
      (fun p (G : B[X]) => G.degree < N ∧ As ≤ #(passing univ p.past (ψ p) G)) (fun _ G => G) ψ
      fun p G => fr p.ζ p.past (passing univ p.past (ψ p) G)

variable {I W Ch St : Type} [Fintype I] [Fintype W] [Fintype Ch] {Dom : Finset B} {H : ℕ}

/-- Plain rows: solve `D m U = P` on `S` and return `P / (D m)`. -/
noncomputable def plainFr {μ k d : ℕ} (σ : Split B B I μ) (sol : Solver k d Dom W Unit) (ζ : F)
    (U : W → Dom → B) (S : Finset Dom) (i : W) : RatFunc B :=
  sol.fracs (fun i _ x => ev (aeval σ.sg (minpoly B ζ)) x * U i x) S (i, ()) / rat (aeval σ.sg (minpoly B ζ))

/-- Packed rows: the entries of a column are `λ_a u_i + λ'_a τ(u_i)` for the symbols `u_i = ∑ θ_a v_(i,a)`. -/
def Packs [Fintype A] (τ : B →+* B) (θ lam lam' : A → B) (v : W × A → B) : Prop :=
  ∀ j, v j = lam j.2 * ∑ a, θ a * v (j.1, a) + lam' j.2 * τ (∑ a, θ a * v (j.1, a))

/-- Packed rows: solve for the symbols and return the halves. -/
noncomputable def packedFr [Fintype A] {μ k d : ℕ} (σ : Split B B I μ) (sol : Solver k d Dom W Unit)
    (τ : B →+* B) (θ lam lam' : A → B) (ζ : F) (V : W × A → Dom → B) (S : Finset Dom) : W × A → RatFunc B :=
  let row := fun i (_ : Unit) x => ev (aeval σ.sg (minpoly B ζ)) x * ∑ a, θ a * V (i, a) x
  halves τ lam lam' (aeval σ.sg (minpoly B ζ) * sol.D row S) fun i => sol.P row S (i, ())

variable (lv : Level F I W Ch Dom H)

/-- The row that is handed down. -/
abbrev Level.Row : Type := degreeLT B lv.N

/-- As `PadRow.eqs`. -/
def Level.eqs (y'' : O → I → F) (Adm : O → Set F[X]) (p : Late St W O F Ch Dom) (G : lv.Row) : Prop :=
  (p.ζ ∈ lv.Z ∧ p.h ∈ Adm p.out) ∧ ∑ u, y'' p.out u * aeval p.ζ (lv.σ.cmp G u) = p.h.eval p.ζ

/-- As `PadRow.pass`. -/
def Level.pass (y' : O → W → F) (p : Late St W O F Ch Dom) (G : lv.Row) (x : Dom) : Prop :=
  ev G.1 x = ∑ i, ev (aeval lv.σ.sg (rep B p.ζ (y' p.out i)) +
    aeval lv.σ.sg (minpoly B p.ζ) * lv.z p.χ i) x * p.U i x

/-- As `PadRow.Valid`. -/
def Level.Valid (y' : O → W → F) (y'' : O → I → F) (Adm : O → Set F[X]) (p : Late St W O F Ch Dom)
    (G : lv.Row) : Prop := lv.eqs y'' Adm p G ∧ lv.As - 1 < #{x | lv.pass y' p G x}

/-- `Rd` of the tuple that the solver finds. -/
noncomputable def Level.solve (y' : O → W → F) (p : Late St W O F Ch Dom) (G : lv.Row) :
    Table B (W × I) H := fun j => lv.pr.pr (lv.σ.cmpRat (lv.fr p.ζ p.U {x | lv.pass y' p G x} j.1) j.2)

/-- The columns of the table `f` can be written in an oracle that `row` reads. -/
def Level.Holds (row : Col → W → B) (f : Table B (W × I) H) : Prop :=
  ∀ x : Dom, ∃ c, row c = fun i => ev (lv.σ.asm fun u => f (i, u)) x

/-- The clear transcript of a level: statement, end of `Π`, `h`, `ζ`, seeds. -/
abbrev Level.Clear (St O : Type) : Type := St × O × degreeLT F H × lv.Z × Ch

/-- The state of the level for the columns `U`; the point `x` sits at `pos x`, and `row` reads a column. -/
def Level.state (pos : Dom → Pos) (row : Col → W → B) (U : Pos → Col) (t : lv.Clear St O) :
    Late St W O F Ch Dom := ⟨t.1, fun i x => row (U (pos x)) i, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

/-- Oracle; statement; `ι`; `h`; `ζ` and `z`; then `next`, which decides. -/
noncomputable def Level.iop (ι : St → Iop Pos Col O) (next : lv.Clear St O → Iop Pos Col (Out × Prop)) :
    Iop Pos Col ((lv.Clear St O × Out) × Prop) :=
  .commit <| .send St fun st => (ι st).bind fun o => .send (degreeLT F H) fun h =>
  .coin lv.ε (lv.Z × Ch) fun c => (next (st, o, h, c)).bind fun r => .done (((st, o, h, c), r.1), r.2)

/-- The end of the rounds: point, folded weight, value. -/
abbrev End (F : Type) [Field F] (n : ℕ) : Type := (Fin n → F) × Dual F F[X] × F

/-- The weights `y'` of the rows, whose bits are `row i`. -/
def rowW {W' : Type} {a : ℕ} (b : ℕ) (row : W' → Fin a → Bool) (o : End F (a + b)) (i : W') : F :=
  eqw (fun u => o.1 (Fin.castAdd b u)) (row i)

/-- The weights `y''` of the components. -/
def colW (a : ℕ) {b : ℕ} (o : End F (a + b)) : (Fin b → Bool) → F := eqw fun u => o.1 (Fin.natAdd a u)

section Two
variable {W' Ch' Q' A' Γ' T' : Type} [Fintype F] [Fintype Ξ] [Fintype Q] [Fintype A] [Fintype Γ] [Fintype T]
  [Fintype W'] [Fintype Ch'] [Fintype Q'] [Fintype A'] [Fintype Γ'] [Fintype T'] {Dom' : Finset B}
  {H' a b n : ℕ} (lv' : Level F (Fin b → Bool) W' Ch' Dom' H')
  (pos : Dom → Pos) (col : Col → W → B) (pos' : Dom' → Pos) (col' : Col → W' → B)

/-- Two levels and a clear table. The equations get the state of a level with the opened columns only. -/
noncomputable def twoIop (π : St → Proto O) (η εq εm : ℝ≥0) (pts : Q → List Dom) (cf : Γ → A → F)
    (w : Late St W O F Ch Dom → Ξ → Y → Q → A → (Fin (a + b) → Bool) → Dual F F[X])
    (tm : Late St W O F Ch Dom → Ξ → Y → Q → A → T → Term F (a + b))
    (v : Late St W O F Ch Dom → Ξ → Y → Q → A → F)
    (H'' : ℕ) (idx : J → Fin n → Bool) (εq' εm' : ℝ≥0) (pts' : Q' → List Dom') (cf' : Γ' → A' → F)
    (w' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → (Fin n → Bool) → Dual F F[X])
    (tm' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → T' → Term F n)
    (v' : Late Unit W' (End F (a + b)) F Ch' Dom' → Q' → A' → F) :
    Iop Pos Col ((lv.Clear St O × lv'.Clear Unit (End F (a + b)) × Table B J H'') × Prop) :=
  lv.iop (fun st => .lift (π st)) fun t =>
  lv'.iop (fun _ => earlyIop 0 (fun q => (pts q).map pos) lv'.ℒ η εq εm cf
    (fun U => w (lv.state pos col U t)) (fun U => tm (lv.state pos col U t))
    fun U => v (lv.state pos col U t)) fun t' =>
  clearIop B H'' idx 1 (fun q => (pts' q).map pos') εq' εm' cf' (fun U => w' (lv'.state pos' col' U t'))
    (fun U => tm' (lv'.state pos' col' U t')) fun U => v' (lv'.state pos' col' U t')

/-- Its extractor: the two solvers, from the last level up. -/
noncomputable def twoExt {H'' : ℕ} (y' : O → W → F) (row : W' → Fin a → Bool)
    (read : Table B (W' × (Fin b → Bool)) H' → lv.Row) (read' : Table B J H'' → lv'.Row)
    (o : lv.Clear St O × lv'.Clear Unit (End F (a + b)) × Table B J H'') (Us : List (Pos → Col)) :
    Table B (W × I) H :=
  lv.solve y' (lv.state pos col (Us[0]?.getD default) o.1)
    (read (lv'.solve (rowW b row) (lv'.state pos' col' (Us[1]?.getD default) o.2.1) (read' o.2.2)))
end Two

/-- Every label satisfies `P`. -/
def Labels (P : ℝ≥0 → Prop) : Iop Pos Col Out → Prop
  | .done _ => True
  | .send _ next => ∀ m, Labels P (next m)
  | @Iop.coin _ _ _ ε _ _ next => P ε ∧ ∀ c, Labels P (next c)
  | .commit next => Labels P next
  | .read _ _ next => ∀ c, Labels P (next c)

/-- Grinding: in a round with the label `ε` an answer decodes to each coin with probability at most
`g ε / |coins|`. -/
def Decodes {Str Ans : Type} [Fintype Ans] (g : ℝ≥0 → ℝ≥0) :
    (π : Iop Pos Col Out) → π.Format Str Ans → Prop
  | .done _, _ => True
  | .send _ next, f => ∀ m, Decodes g (next m) (f.2 m)
  | @Iop.coin _ _ _ ε Ch _ next, f =>
    (∀ c, Pr (fun a => f.1 a = some c) ≤ g ε / Fintype.card Ch) ∧ ∀ c, Decodes g (next c) (f.2 c)
  | .commit next, f => Decodes g next f
  | .read _ _ next, f => ∀ c, Decodes g (next c) (f c)

/-- The event of `several_trees`: the query list holds an accepted proof, and `ext` gives no witness from the
oracles that descent reads off the list. -/
def Fails {Str Lab Ext : Type} (ι : Iop Pos Col (Out × Prop)) (fmt : ι.Format Str (Lab × Ext))
    (path : Pos → List Bool) (ext : Out → List (Pos → Col) → Wit) (Rel : Out → Wit → Prop)
    (log : Log Col Lab Ext (ℕ × Str)) : Prop :=
  let opens := fun root x c => Path log 0 root (path x) c
  ∃ i l p s o, Iop.Chain opens log ⟨ι, fmt, []⟩ i l p ∧ Iop.Ends opens s p.2.2 o p.1 p.2.1 ∧
    o.2 ∧ ¬ Rel o.1 (ext o.1 (p.2.2.map (descent log path)))

end SeedParamCount
