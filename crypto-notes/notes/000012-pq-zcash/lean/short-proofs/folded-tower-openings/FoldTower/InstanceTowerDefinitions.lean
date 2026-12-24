import FoldTower.ParameterRows
import FoldTower.InstanceCoinDefinitions
/-! Definitions for the instances: formats, towers with the numbers of the parameter rows, sums of errors. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

/-- Rows outside `S` are absent. -/
def absent (B : Type) [Field B] [Algebra B F] {h : ℕ} (S : Finset (Fin h → Bool)) : Submodule B (Tab h F) where
  carrier := {u | ∀ b ∉ S, u b = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' b hb := by simp [h b hb, h' b hb]
  smul_mem' a _ h b hb := by simp [h b hb]

/-- All rows over `B`. -/
def overB (B F : Type) [Field B] [Field F] [Algebra B F] (r : ℕ) : Submodule B (Tab (r + 1) F) :=
  Submodule.pi Set.univ fun _ => LinearMap.range (Algebra.linearMap B F)

/-- A top's level 0: rows over `B` under equal rows over `F`, in the last row variable. -/
def masked (B F : Type) [Field B] [Field F] [Algebra B F] (r : ℕ) : Submodule B (Tab (r + 1) F) where
  carrier := {u | (∀ b : Fin (r + 1) → Bool, b (Fin.last r) = false → u b ∈ LinearMap.range (Algebra.linearMap B F)) ∧
    ∀ b b' : Fin (r + 1) → Bool, b (Fin.last r) = true → b' (Fin.last r) = true → u b = u b'}
  zero_mem' := ⟨fun _ _ => Submodule.zero_mem _, fun _ _ _ _ => rfl⟩
  add_mem' h h' := ⟨fun b hb => Submodule.add_mem _ (h.1 b hb) (h'.1 b hb),
    fun b b' e e' => by simp [h.2 b b' e e', h'.2 b b' e e']⟩
  smul_mem' a _ h := ⟨fun b hb => Submodule.smul_mem _ a (h.1 b hb),
    fun b b' e e' => by simp [h.2 b b' e e']⟩

def Row.tau (x : Row) : ℕ := match x.wn with | .values _ τ' => τ' | _ => 0

/-- Standard cells, independent uniform points, uniform or coded samples. -/
def Level.Built (lv : Level B F) (lag coded : Bool) (x : Row) : Prop :=
  lv.lag = lag ∧ lv.τ = x.tau + (if coded then 3 else 0) ∧ (∃ idx, lv.cells = cellsOf idx) ∧
  Function.Bijective lv.pts ∧ ∃ e : lv.Ξ ≃ lv.Pts lv.τ (lv.r + 1),
    if coded then ∃ i₁ i₂ xs, i₁ ≠ i₂ ∧ Function.Injective xs ∧ lv.z = lv.coded i₁ i₂ xs ∘ e else lv.z = e

/-- Independent weights, or distinct positive powers of one coin. -/
def Merger.Built {I : Type} [Fintype I] (M : Merger F I) (lag : Bool) : Prop :=
  if lag then M = ⟨I → F, id, 1⟩ else
    ∃ d : I → ℕ, d.Injective ∧ (∀ i, 0 < d i ∧ d i ≤ M.m) ∧ M = ⟨F, fun γ i => γ ^ d i, M.m⟩

/-- The levels after the one of row `x` have the numbers of the rows `xs`; a clear row ends the tower. -/
def Tower.Matches : {lv : Level B F} → Tower lv → Row → List Row → Prop
  | lv, .clear M _ N _ _, x, [] => M.m = x.m ∧ x.Lp = 1 ∧ N = lv.ν
  | _, .step lv' M _ _ rest, x, x' :: xs => M.m = x.m ∧ x.Lp = lv'.L ∧ x'.Matches lv' ∧ Matches rest x' xs
  | _, _, _, _ => False

def Tower.Built (lag : Bool) : {lv : Level B F} → Tower lv → List Row → Prop
  | _, .clear M lag' _ _ _, _ => M.Built lag ∧ lag' = lag
  | _, .step lv' M _ _ rest, x' :: xs =>
      M.Built lag ∧ lv'.Built lag false x' ∧ (∃ S, lv'.W = absent B S) ∧ Built lag rest xs
  | _, _, _ => False

/-- The sum of the labels after the last fold of a level. -/
noncomputable def Tower.err : {lv : Level B F} → Tower lv → ℝ≥0
  | lv, .clear M _ N _ _ => ptsErr (Fintype.card F) lv.n lv.A lv.t 1 M.m + N * (2 / Fintype.card F)
  | lv, .step lv' M _ _ rest => lv'.η + (zetaErr (Fintype.card F) lv.k lv'.L +
      (ptsErr (Fintype.card F) lv.n lv.A lv.t lv'.L M.m +
        (lv'.r + 1 : ℕ) * (lv'.L * (2 / Fintype.card F) + lv'.ε)) + err rest)
  | _, .other _ => 0

/-- The simplest `Π`: sumcheck rounds for the statement `⟨w, f⟩ = cl`. -/
noncomputable def Level.plain (lv : Level B F) (cm : lv.Commit) (st : Dual F lv.Table × F) :
    Inner F lv.Row lv.τ (lv.r + 1) :=
  Inner.round lv.lag (2 / Fintype.card F) cm.s st.1 st.2 (Inner.rounds lv.lag (2 / Fintype.card F) 0 lv.r)

/-- Lagrange basis or not; masked and coded level 0 or not; the rows. -/
structure Chain where
  (lag top : Bool)
  rows : List Row

/-- Batch, tops 0 to 6, history proof. -/
def chains : List Chain :=
  [(true, false, 0, 4), (true, true, 4, 3), (true, true, 7, 3), (true, true, 10, 3), (true, true, 13, 3),
    (true, true, 16, 4), (true, true, 20, 4), (true, true, 24, 4), (false, false, 28, 3)].map
    fun c : Bool × Bool × ℕ × ℕ => ⟨c.1, c.2.1, (rows.drop c.2.2.1).take c.2.2.2⟩

/-- The ways count, values, count at the sizes of the history proof. -/
def mixed : Chain := ⟨true, false, [
  ⟨192, 7, 22, 1441792, 26624, 44, 20, 0, 0, 215521, 0, 33, 1, 1, 2, .count 6 46 264, 14000, 14000, 14000, 14000, 140⟩,
  ⟨192, 4, 15, 524288, 2048, 32, 16, 0, 0, 35508, 0, 93, 152, 1, 2, .values 1000 7, 14000, 14000, 14000, 14000, 140⟩,
  ⟨192, 4, 11, 196608, 128, 24, 18, 0, 0, 5666, 0, 152, 1, 1, 2, .count 5 212 1053, 14000, 14000, 14000, 14000, 140⟩]⟩

/-- A tower with the numbers of the chain exists and meets all hypotheses. Without grinding, the probability
that a prover is accepted and the extractor finds no witness is at most `2^-100`. For every true claim about
a table in format, some prover is accepted. -/
def Chain.Realised (c : Chain) (B F : Type) [Field B] [Field F] [Algebra B F] [Fintype F] : Prop :=
  ∃ x xs, c.rows = x :: xs ∧ ∃ (lv : Level B F) (T : Tower lv),
    x.Matches lv ∧ lv.Built c.lag c.top x ∧ lv.W = (if c.top then masked B F lv.r else overB B F lv.r) ∧
    T.Matches x xs ∧ T.Built c.lag xs ∧ lv.OK ∧ T.OK ∧ T.Fits ∧
    let P := lv.proto (fun cm st => (lv.plain cm st).times lv.L) T.after
    P.Total (1 / 2 ^ 100) ∧
    (∃ Λ : lv.Commit → Finset lv.Table, (∀ cm, #(Λ cm) ≤ lv.L) ∧
      P.Doomed (fun hd f => hd.2.1 f = hd.2.2 ∧ f ∈ Λ hd.1) ∧ ∀ pr : P.Prover, P.failure
        (fun o => o.accept → ∃ f ∈ o.extracted, o.st.2.1 f = o.st.2.2 ∧ f ∈ Λ o.st.1) pr ≤ 1 / 2 ^ 100) ∧
    ∀ f w, lv.InFormat lv.W f → P.Complete fun o => o.st.2 = (w, w f) ∧ o.accept
end FoldTowerTests
