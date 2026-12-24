import PolyMultipliers.LevelDefinitions
/-!
# Definitions: oracle proofs, hashed names, folds, halves, towers, merging
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
section Embed
variable {Pos Col Out Out' : Type}

/-- A protocol that uses no oracle. -/
def Iop.lift : Proto Out → Iop Pos Col Out
  | .done o => .done o
  | .send Msg next => .send Msg fun m => lift (next m)
  | @Proto.coin _ ε Ch _ next => .coin ε Ch fun c => lift (next c)

/-- One oracle proof after another. -/
def Iop.bind : Iop Pos Col Out → (Out → Iop Pos Col Out') → Iop Pos Col Out'
  | .done o, f => f o
  | .send Msg next, f => .send Msg fun m => bind (next m) f
  | @Iop.coin _ _ _ ε Ch _ next, f => .coin ε Ch fun c => bind (next c) f
  | .commit next, f => .commit (bind next f)
  | .read j x next, f => .read j x fun c => bind (next c) f

/-- All labels multiplied by `ℓ`. -/
def Iop.times (ℓ : ℕ) : Iop Pos Col Out → Iop Pos Col Out
  | .done o => .done o
  | .send Msg next => .send Msg fun m => times ℓ (next m)
  | @Iop.coin _ _ _ ε Ch _ next => .coin (ℓ * ε) Ch fun c => times ℓ (next c)
  | .commit next => .commit (times ℓ next)
  | .read j x next => .read j x fun c => times ℓ (next c)

variable [Inhabited Col]

/-- Read the listed columns of oracle `j`; the other columns get a default value. -/
noncomputable def Iop.readAll (j : ℕ) : List Pos → Iop Pos Col (Pos → Col)
  | [] => .done default
  | x :: xs => .read j x fun c => (readAll j xs).bind fun cols => .done (Function.update cols x c)

/-- With the oracles `Us`, the oracle proof `ι` is the protocol `π`, and it adds no oracle. -/
def Iop.Runs (ι : Iop Pos Col Out) (Us : List (Pos → Col)) (π : Proto Out) : Prop :=
  ι.toProto Us = π.bind fun o => .done (o, Us)

variable {B K F L V W M Ch Uu Ξ Y Y' Q St O : Type} [Field B] [Field K] [Field F] [Field L]
  [Algebra B K] [Algebra B L] [AddCommGroup V] [Module F V] [Fintype F] [Fintype W] [Fintype M]
  [Fintype Ch] [Fintype Uu] [Fintype Ξ] [Fintype Q] {Dom : Finset B} {s : ℕ}

/-- The plain compiled proof as the last level: its oracle has number `j`, its points sit at the
positions `pos x`, and the inner proof `ι` may read earlier oracles. It ends with the clear
transcript and the decision on the opened columns. -/
noncomputable def Iop.last (j : ℕ) (pos : Dom → Pos) (off : Col → Fin s → M → K)
    (row : Col → W → M → B) (ε₁ : ℝ≥0) (z : Ch → Fin s → W → K[X]) (N : ℕ)
    (ι : Ch → St → Iop Pos Col (Final (W × M) L)) (εq : ℝ≥0) (pts : Q → List Dom) :
    Iop Pos Col (Transcript K L W M Ch Q St s N × Prop) :=
  .commit <| .coin ε₁ Ch fun χ =>
  .send (Fin s → M → degreeLT K N) fun g =>
  .send St fun st =>
  (ι χ st).bind fun o =>
  .coin εq Q fun q =>
  (readAll j ((pts q).map pos)).bind fun cols =>
  .done (⟨χ, g, st, o, q⟩,
    (Transcript.state ⟨χ, g, st, o, q⟩ z off row (cols ∘ pos)).accepts {x | x ∈ pts q})

/-- The named level as an oracle proof. It ends with its clear transcript. -/
def Iop.named (Ch Uu Y Ξ Y' : Type) [Fintype Ch] [Fintype Uu] [Fintype Ξ] (ε₁ ε₂ : ℝ≥0)
    (ι : St → Iop Pos Col O) : Iop Pos Col ((Ch × Uu) × Y × Ξ × Y' × St × O) :=
  .commit <| .coin ε₁ (Ch × Uu) fun c => .send Y fun y => .coin ε₂ Ξ fun ξ => .send Y' fun y' =>
  .send St fun st => (ι st).bind fun o => .done (c, y, ξ, y', st, o)

/-- The state of the named level for the columns `cols` and a clear transcript. -/
def Iop.state {N : ℕ} (z : Ch → Fin s → W → K[X]) (name : Uu → Resp K M s N → Y)
    (name' : Ξ → Resp K M s N → Y') (off : Col → Fin s → M → K) (row : Col → W → M → B)
    (cols : Dom → Col) : (Ch × Uu) × Y × Ξ × Y' × St × O → Stage St K W M O Dom s N
  | (c, y, ξ, y', st, o) => ⟨st, fun a m x => off (cols x) a m, fun i m x => row (cols x) i m, z c.1,
      fun g => name c.2 g = y ∧ name' ξ g = y', o⟩

/-- The rounds of `handDown` as an oracle proof: the values `v` come from the opened columns. -/
noncomputable def Iop.down {l n : ℕ} (j : ℕ) (pts : Q → List Pos) (εq : ℝ≥0)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F V) (v : Q → (Pos → Col) → (Fin l → Bool) → F) :
    Iop Pos Col ((Fin n → F) × Dual F V × F) :=
  .coin (εq + l / Fintype.card F) (Q × (Fin l → F)) fun c =>
  (readAll j (pts c.1)).bind fun cols =>
  lift (cubeRounds n (fun b => ∑ a, eqw c.2 a • w c.1 a b) (∑ a, eqw c.2 a * v c.1 cols a))
end Embed

section
variable {B K W M R Ch Uu Ky Ξ Y Y' St O : Type} [Field B] [Field K] [Fintype R] [Fintype Ch]
  [Fintype Uu] [Fintype Ky] [Fintype Ξ] {Dom : Finset B} {s N kt : ℕ}

/-- As `longLevel`, but the fresh key hashes the first name, whose rows are indexed by `Fin 1 × R`. -/
noncomputable def longLevel' (Off : Set (Fin s → M → Dom → K)) (Dom' : Finset B) (ε₁ : ℝ≥0)
    (z : Ch → Fin s → W → K[X]) (name : Uu → Resp K M s N → Resp B R 1 kt) (ε₂ : ℝ≥0)
    (hash : Ky → Resp B R 1 kt → Y) (ε₃ : ℝ≥0) (name' : Ξ → Resp K M s N → Y') (π : St → Proto O) :
    Proto (Stage St K W M O Dom s N × (Resp K M s N → Finset Dom')) :=
  .send (Off × (W → M → Dom → B)) fun U =>
  .coin ε₁ (Ch × Uu) fun c =>
  .send (Fin 1 → R → Dom' → B) fun Ut =>
  .coin ε₂ Ky fun κ =>
  .send Y fun y =>
  .coin ε₃ Ξ fun ξ =>
  .send Y' fun y' =>
  .send St fun st =>
  (π st).bind fun o =>
  .done (⟨st, U.1.1, U.2, z c.1, fun g => hash κ (name c.2 g) = y ∧ name' ξ g = y', o⟩,
    fun g => {x | ∀ a i, ev (name c.2 g a i).1 x = Ut a i x})
end

section FixedParams
variable {F V C X T : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup C] [Module F C]
  [Fintype X]

/-- At the coin `α` some table `f` has the moved values `a + α s` and fits the folded oracle on `A`
points, but is not the fold of a pair with values `a`, slopes `s` that fits all but `j` of them. -/
def Breaks (col : X → V →ₗ[F] C) (W₀ W₁ : X → C) (val : T → V →ₗ[F] F) (a s : T → F) (A j : ℕ)
    (α : F) : Prop :=
  ∃ f, (∀ t, val t f = a t + α * s t) ∧ A ≤ #{x | col x f = W₀ x + α • W₁ x} ∧
    ¬ ∃ f₀ f₁, (∀ t, val t f₀ = a t ∧ val t f₁ = s t) ∧ f = f₀ + α • f₁ ∧
      #{x | col x f = W₀ x + α • W₁ x ∧ ¬ (col x f₀ = W₀ x ∧ col x f₁ = W₁ x)} ≤ j

/-- `i` rounds of a message and a coin with the label `η`; the output is the list of coins. -/
def coins (Msg A : Type) [Fintype A] (η : ℝ≥0) : (i : ℕ) → Proto (Fin i → A)
  | 0 => .done ![]
  | i + 1 => .send Msg fun _ => .coin η A fun c => (coins Msg A η i).bind fun o => .done (Fin.cons c o)

/-- `R` binary folds of the oracle `W`: values and slopes, then a coin. The output says that no fold
was broken. The threshold grows by `j` a fold; `val R` reads tables with `R` folds left. -/
noncomputable def folds [Fintype F] (col : X → V →ₗ[F] C)
    (val : ∀ R : ℕ, T → ((Fin R → Bool) → V) →ₗ[F] F) (ε : ℝ≥0) (j : ℕ) :
    (R : ℕ) → ℕ → (X → (Fin R → Bool) → C) → Proto Prop
  | 0, _, _ => .done True
  | R + 1, A, W => .send ((T → F) × (T → F)) fun m => .coin ε F fun α =>
    (folds col val ε j R (A + j) fun x => (fun b => W x (Fin.cons false b)) +
      α • fun b => W x (Fin.cons true b) - W x (Fin.cons false b)).bind fun ok =>
    .done (¬ Breaks (fun x => (col x).compLeft _) (fun x b => W x (Fin.cons false b))
      (fun x b => W x (Fin.cons true b) - W x (Fin.cons false b)) (val R) m.1 m.2 (A + j) j α ∧ ok)
end FixedParams

section Moves
variable {F V C X T : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup C] [Module F C]

/-- `R` binary folds with slopes only: the values `v` move from the coordinate `pt R` of the pins to
the coin. The output is the fold of tables, the folded oracle and the last values. -/
noncomputable def moved [Fintype F] (V : Type) [AddCommGroup V] [Module F V] (pt : ℕ → T → F)
    (ε : ℝ≥0) : (R : ℕ) → (X → (Fin R → Bool) → C) → (T → F) →
      Proto ((((Fin R → Bool) → V) → (Fin 0 → Bool) → V) × (X → (Fin 0 → Bool) → C) × (T → F))
  | 0, W, v => .done (id, W, v)
  | R + 1, W, v => .send (T → F) fun s => .coin ε F fun α =>
    (moved V pt ε R (fun x => (fun b => W x (Fin.cons false b)) +
      α • fun b => W x (Fin.cons true b) - W x (Fin.cons false b))
      fun t => v t - pt R t * s t + α * s t).bind fun o =>
    .done (fun f => o.1 ((fun b => f (Fin.cons false b)) +
      α • fun b => f (Fin.cons true b) - f (Fin.cons false b)), o.2)
end Moves

section Multilinear
variable {B F : Type} [Field B] [Field F] [Algebra B F] {Dom : Finset B} {k l R : ℕ}

/-- The multilinear extension, at the point `(ξ, ζ)`, of the table whose row `b` has the cells
`cells (f b)`. -/
noncomputable def tableExt (cells : degreeLT F k →ₗ[F] (Fin l → Bool) → F) (ξ : Fin R → F) (ζ : Fin l → F)
    (f : (Fin R → Bool) → degreeLT F k) : F := ∑ b, eqw ξ b * ∑ u, eqw ζ u * cells (f b) u

/-- The points where all rows of the table `f` fit the oracle `W`. -/
noncomputable def fitSet (f : (Fin R → Bool) → degreeLT F k) (W : Dom → (Fin R → Bool) → F) :
    Finset Dom := {x | ∀ b, ev (f b).1 x = W x b}
end Multilinear

section Tower
variable {B F V T I : Type} [Field B] [Field F] [Algebra B F] [AddCommGroup V] [Module F V]

/-- Folds that are the row rounds for the claim `∑_b w_b(f_b) = c`: slopes and the round
polynomial, then one coin. They end as `cubeRounds` does, and with the moved values. -/
noncomputable def foldRounds [Fintype F] (pt : ℕ → T → F) (ε : ℝ≥0) : (R : ℕ) →
    ((Fin R → Bool) → Dual F V) → F → (T → F) → Proto (((Fin R → F) × Dual F V × F) × (T → F))
  | 0, w, c, v => .done ((![], w ![], c), v)
  | R + 1, w, c, v =>
    .send ((T → F) × {q : F[X] // q.natDegree ≤ 2 ∧ q.eval 0 + q.eval 1 = c}) fun m =>
    .coin (ε + 2 / Fintype.card F) F fun α =>
    (foldRounds pt ε R (fun b => (1 - α) • w (Fin.cons false b) + α • w (Fin.cons true b))
      (m.2.1.eval α) fun t => v t - pt R t * m.1 t + α * m.1 t).bind fun o =>
    .done ((Fin.cons α o.1.1, o.1.2), o.2)

/-- The word `∑ θ_a f_a` over `F` of a table. -/
noncomputable def Split.word [Fintype I] {μ H w : ℕ} (σ : Split B B I μ) (θ : Fin w → F)
    (f : Table B (Fin w × I) H) : F[X] :=
  ∑ a, C (θ a) * (σ.asm fun u => f (a, u)).map (algebraMap B F)
end Tower

section Halves
variable {B W A : Type} [Field B]

/-- The halves `λ_a φ_i + λ'_a φ̄_i` of the fractions `φ_i = P_i / E`; the bar is the conjugation `τ`. -/
noncomputable def halves (τ : B →+* B) (lam lam' : A → B) (E : B[X]) (P : W → B[X]) (j : W × A) :
    RatFunc B :=
  rat (C (lam j.2)) * (rat (P j.1) / rat E) + rat (C (lam' j.2)) * (rat ((P j.1).map τ) / rat (E.map τ))
end Halves

section Whole
/-- The end of the last level: the cells in clear, then the points. -/
def clearLast {Pts Q Cells : Type} [Fintype Q] (εq : ℝ≥0) (pts : Q → Set Pts) (eqs : Cells → Prop)
    (pass : Cells → Pts → Prop) : Proto (Outcome Unit Cells) :=
  .send Cells fun f => .coin εq Q fun q => .done ⟨(), eqs f ∧ ∀ x ∈ pts q, pass f x, some f⟩

/-- A level `first` on top of the levels `next`; the extractor runs from the last level up. -/
def Proto.onTop {P St St' Wit Wit' : Type} (first : Proto P) (st : P → St)
    (ext : P → Wit' → Option Wit) (next : P → Proto (Outcome St' Wit')) : Proto (Outcome St Wit) :=
  first.bind fun p => (next p).bind fun o => .done ⟨st p, o.accept, o.extracted.bind (ext p)⟩

/-- A tower: clear cells and points, or a level whose valid cells give a witness on top of towers for
the predicate "valid". -/
inductive Tower : {St Wit : Type} → (St → Wit → Prop) → Proto (Outcome St Wit) → Prop
  | last {B Q Cells : Type} [Field B] [Fintype Q] {Dom : Finset B} {Θ : ℕ} {εq : ℝ≥0}
      {pts : Q → Set Dom} (eqs : Cells → Prop) (pass : Cells → Dom → Prop) : LastRound pts Θ εq →
      Tower (fun _ f => eqs f ∧ Θ < #{x | pass f x}) (clearLast εq pts eqs pass)
  | step {P St St' Wit Wit' : Type} {Rel : St → Wit → Prop} {first : Proto P} {st : P → St}
      {valid : P → Wit' → Prop} {ext : P → Wit' → Option Wit} {next : P → Proto (Outcome St' Wit')} :
      (first.RBR fun p => ∀ f, valid p f → ∃ w ∈ ext p f, Rel (st p) w) →
      (∀ p, Tower (fun _ => valid p) (next p)) → Tower Rel (first.onTop st ext next)

/-- The parameters of a one-row level with the hypotheses of the lemma that denominators give a list, a solver and a projection. -/
structure OneRow (F I W Ch : Type) {B : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W]
    [Fintype Ch] (Dom : Finset B) (H : ℕ) where
  (μ t d As ℒ : ℕ)
  (εz ε : ℝ≥0)
  σ : Split B B I μ
  z : Ch → W → B[X]
  Z : Finset F
  pr : Projection B H
  sol : Solver (μ * H + finrank B F * μ) d Dom W Unit
  hz : ∀ χ i, (z χ i).natDegree ≤ t
  hd : d ≤ t
  hA : μ * H + t + 2 * (finrank B F * μ) + d ≤ As
  hℒ : pack Dom As (μ * H + 2 * (finrank B F * μ + d)) ≤ ℒ
  hC : ∀ (U₀ : Fin 1 → Unit → Dom → B) (U : W → Unit → Dom → B), Shift U₀ U t (finrank B F * μ) →
    Pr (fun χ => ¬ ForAllResponses (μ * H + finrank B F * μ + t) As U₀ U (fun _ => z χ)
      (CommonDenom (μ * H + finrank B F * μ) d U)) ≤ εz
  hZ : ∀ ζ ∈ Z, IsGenerator B ζ ∧ ζ ∉ Set.range (algebraMap B F)
  hε : ℒ * (((H + finrank B F + d - 1 : ℕ) : ℝ) / #Z) + εz ≤ ε

variable {B F I W Ch St O : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W] [Fintype Ch]
  {Dom : Finset B} {H : ℕ} (lv : OneRow F I W Ch Dom H)

/-- The row that is handed down: degree below `N₁`. -/
abbrev OneRow.Row : Type := degreeLT B (lv.μ * H + finrank B F * lv.μ + lv.t)

/-- The rounds of the level for the claim protocol `π`. -/
noncomputable def OneRow.run (π : St → Proto O) : Proto (Late St W O F Ch Dom) :=
  late W Dom (fun st => (π st).times lv.ℒ) H lv.ε lv.Z Ch

/-- The checks without points, for the column weights `y''`: `h ∈ 𝒞` and `Φ(G) = h(ζ)`. -/
def OneRow.eqs (y'' : O → I → F) (Adm : O → Set F[X]) (p : Late St W O F Ch Dom) (G : lv.Row) : Prop :=
  (p.ζ ∈ lv.Z ∧ p.h ∈ Adm p.out) ∧ ∑ u, y'' p.out u * aeval p.ζ (lv.σ.cmp G u) = p.h.eval p.ζ

/-- The point test `G(x) = ψ·U(x)`, `ψ_i = [y'_i](σ) + m z_i`. -/
def OneRow.pass (y' : O → W → F) (p : Late St W O F Ch Dom) (G : lv.Row) (x : Dom) : Prop :=
  ev G.1 x = ∑ i, ev (aeval lv.σ.sg (rep B p.ζ (y' p.out i)) +
    aeval lv.σ.sg (minpoly B p.ζ) * lv.z p.χ i) x * p.U i x

/-- Solve `D m U = P` on the passing points and read the table off `P / (D m)`. -/
noncomputable def OneRow.solve (y' : O → W → F) (p : Late St W O F Ch Dom) (G : lv.Row) :
    Table B (W × I) H := fun j =>
  lv.pr.pr (lv.σ.cmpRat (lv.sol.fracs (fun i _ x => ev (aeval lv.σ.sg (minpoly B p.ζ)) x * p.U i x)
    {x | lv.pass y' p G x} (j.1, ()) / rat (aeval lv.σ.sg (minpoly B p.ζ))) j.2)
end Whole

section Merge
variable {F V Q A Γ : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype F] [Fintype Q] [Fintype A]
  [Fintype Γ]

/-- The weights `cf γ` kill a nonzero vector of errors with probability at most `ε`. -/
def Merges (cf : Γ → A → F) (ε : ℝ) : Prop := ∀ e : A → F, e ≠ 0 → Pr (fun γ => ∑ a, cf γ a * e a = 0) ≤ ε

/-- As `handDown`, with any merging coin `γ` and weights `cf γ` on the equations `a ∈ A`. -/
noncomputable def handDownBy {n : ℕ} (εq εm : ℝ≥0) (cf : Γ → A → F)
    (w : Q → A → (Fin n → Bool) → Dual F V) (v : Q → A → F) : Proto ((Fin n → F) × Dual F V × F) :=
  .coin (εq + εm) (Q × Γ) fun c =>
  cubeRounds n (fun b => ∑ a, cf c.2 a • w c.1 a b) (∑ a, cf c.2 a * v c.1 a)
end Merge

section Deferred
variable {F V Q T : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

/-- Two fixed vectors on the cube of the variables `uses` among the `n` variables of the rounds. An
inner product with further bits is a sum of such terms, one for each value of those bits. -/
structure Term (F : Type) (n : ℕ) where
  uses : Finset (Fin n)
  p : (uses → Bool) → F
  q : (uses → Bool) → F

/-- The inner product `⟨p, q⟩`. -/
noncomputable def Term.value (τ : Term F n) : F := ∑ c, τ.p c * τ.q c

/-- The product of the two multilinear extensions at `ξ`, times each variable that the term lacks. -/
noncomputable def Term.at (τ : Term F n) (ξ : Fin n → F) : F :=
  (∑ c, (∏ i : τ.uses, if c i then ξ i else 1 - ξ i) * τ.p c) *
    (∑ c, (∏ i : τ.uses, if c i then ξ i else 1 - ξ i) * τ.q c) * ∏ i ∈ τ.usesᶜ, ξ i

/-- As `handDownBy`, for the equations `∑_b w(q, a)_b(f_b) + ∑_t ⟨p, q⟩ = v(q, a)`. The inner products are
not computed; their folded values shift the last value. -/
noncomputable def handDownDeferred {A Γ : Type} [Fintype F] [Fintype Q] [Fintype T] [Fintype A]
    [Fintype Γ] (εq εm : ℝ≥0) (cf : Γ → A → F) (w : Q → A → (Fin n → Bool) → Dual F V)
    (tm : Q → A → T → Term F n) (v : Q → A → F) : Proto ((Fin n → F) × Dual F V × F) :=
  .coin (εq + εm) (Q × Γ) fun c =>
  (cubeRounds n (fun b => ∑ a, cf c.2 a • w c.1 a b) (∑ a, cf c.2 a * v c.1 a)).bind fun o =>
  .done (o.1, o.2.1, o.2.2 - ∑ a, cf c.2 a * ∑ t, (tm c.1 a t).at o.1)
end Deferred
end PolyMultLevels
