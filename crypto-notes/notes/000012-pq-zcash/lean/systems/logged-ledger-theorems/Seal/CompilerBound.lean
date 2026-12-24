import Seal.Join
import PolyMultipliers.LevelsAsOracleProofs
import PolyMultipliers.SeveralTrees
/-! The soundness bound in the compiler: the descent's stages as verifiers that commit and read columns, and
κ ≤ Q' ε + 3 Q'^2 / (2 |digests|). Columns that the log lacks read as the default column. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Seal
open PolyMultLevels FoldTowerTests BlockRowFolds
variable {B F Pos Col : Type} [Field B] [Fintype B] [Field F] [Fintype F] [Algebra B F] [Inhabited Col]
/-- A stage that commits oracle number j; it ends in acceptance and in the tie between oracle and table. -/
abbrev IStage (Pos Col F X : Type) [Field F] :=
  ℕ → Iop Pos Col (Prop × Dual F (X → F) × F) → Iop Pos Col (Prop × ((Pos → Col) → (X → F) → Prop))
noncomputable def ilast (L : Last B F) (Dom₀ : Finset B) (As m : ℕ) (ε₁ εζ εγ εq : ℝ≥0) {Q : Type} [Fintype Q] {t : ℕ}
    (pts : Q → Fin t → B) (pos : B → Pos) (rd : Col → Fin L.w → F) : IStage Pos Col F L.Words := fun j cl =>
  .commit <| .coin ε₁ L.short.Coins fun s => .send (Fin L.p → F) fun v => cl.bind fun c =>
  (Iop.lift (cubeRounds L.R (fun b => c.2.1 ∘ₗ L.words ∘ₗ LinearMap.single F _ b) c.2.2)).bind fun o =>
  (Iop.lift (cubeRounds L.ν (fun u => o.2.1 ∘ₗ LinearMap.single F _ u) o.2.2)).bind fun o' =>
  .send (degreeLT F L.H) fun h => .coin εζ L.Z fun ζ => .send ((Fin L.ν → Bool) → F) fun v' =>
  .coin εγ ((Fin L.p → F) × (Fin L.μ → F)) fun γ => .send (degreeLT B L.d) fun g => .coin εq Q fun q =>
  (Iop.readAll j (List.ofFn fun i => pos (pts q i))).bind fun cols =>
  let S := fun U : Pos → Col => {x ∈ Dom₀ | L.Pass (fun x => rd (U (pos x))) s v (fun r => eqw o.1 (L.idx r)) ζ v' γ g x}
  .done (c.1 ∧ o'.2.1 h = o'.2.2 ∧ ∑ u, eqw o'.1 u * v' u = h.1.eval ζ.1 ∧ ∀ i, pts q i ∈ S cols,
    fun U T => As ≤ #(S U) ∧ ∃ φ χ, ProjQuotientTest.IsFrac φ ∧ T = L.words (L.tab φ) ∧ L.Solves (fun x => rd (U (pos x))) m (S U) χ ∧
      ∀ i, χ.1 * φ.2 i = φ.1 * χ.2 i)
noncomputable def iinner (l : Lvl B F) {Ξ Q J X : Type} [Fintype Ξ] [Fintype Q] [Fintype J] [Fintype X] {τ r t : ℕ} (a m : ℕ)
    (z : Ξ → l.c.Pts τ (r + 1)) (εs εf εχ ε₈ εq : ℝ≥0) (pts : Q → Fin t → B) (es : J → F) (bas : J → X → B[X])
    (pos : B → Pos) (rd : Col → Tab (r + 1) F) (up : IStage Pos Col F X) :
    IStage Pos Col F ((Fin (r + 1) → Bool) × Fin l.c.k) := fun j cl =>
  .commit <| .coin εs Ξ fun ξ => .send ((Fin τ → F) × (Fin τ → F)) fun v => cl.bind fun c =>
  (Iop.lift (l.run εf εχ ε₈ (z ξ) v.1 v.2 (c.2.1.comp words) c.2.2)).bind fun o =>
  (up (j + 1) (.coin (εq + 1 / Fintype.card F) (Q × (Fin l.τ' ⊕ Fin t → F)) fun a =>
    (Iop.readAll j (List.ofFn fun i => pos (pts a.1 i))).bind fun cols =>
    (Iop.lift (switch m (Fintype.card B) (firstW (Fintype.card B) (finrank B F) es fun j x => o.2.left (pts a.1) a.2 (bas j x))
      (o.2.right (pts a.1) a.2 fun x => foldAll l.c.lag o.1 (rd (cols (pos x)))))).bind fun c' =>
    .done (∀ i, pts a.1 i ∈ l.c.Dom, c'))).bind fun e =>
  .done (c.1 ∧ o.2.Test ∧ e.1, fun U T => ∃ φ, l.Lam0 a (fun x => rd (U (pos x.1))) (z ξ) v.1 v.2 = {φ} ∧ T = words φ)
variable (B) in
/-- ι is the stage s, with its oracles committed and read at the points only. -/
inductive Impl : (X : Type) → Stage F X → IStage Pos Col F X → Prop
  | last (L : Last B F) (Dom₀ As m ε₁ εζ εγ εq) {Q : Type} [Fintype Q] {t : ℕ} (pts : Q → Fin t → B) (pos rd) :
      Impl _ (L.stage Dom₀ As m ε₁ εζ εγ εq pts) (ilast L Dom₀ As m ε₁ εζ εγ εq pts pos rd)
  | inner (l : Lvl B F) {Ξ Q J X : Type} [Fintype Ξ] [Fintype Q] [Fintype J] [Fintype X] {τ r t : ℕ} (a m)
      (z : Ξ → l.c.Pts τ (r + 1)) (εs εf εχ ε₈ εq) (pts : Q → Fin t → B) (es : J → F) (bas : J → X → B[X]) (pos rd) {up ι}
      (h : Impl X up ι) : Impl _ (l.stage a m z εs εf εχ ε₈ εq pts es bas up) (iinner l a m z εs εf εχ ε₈ εq pts es bas pos rd ι)
theorem runs_rbr {O O' O'' : Type} {ι : Iop Pos Col O} {Us π} (h : ι.Runs Us π) {f : O → Iop Pos Col O'} {g : O → Proto O''}
    {G G'} (a : (π.bind g).RBR G') (k : ∀ o, (g o).RBR G' → ((f o).toProto Us).RBR G) : ((ι.bind f).toProto Us).RBR G := by
  refine iop_compose ?_
  rw [h]
  exact (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1 a).mono k)
theorem Impl.rbr {X s} {ι : IStage Pos Col F X} (h : Impl B X s ι) : ∀ Us cli cl, (∀ U, cli.Runs (Us ++ [U]) cl) →
    ∀ good, (s cl).RBR good → ((ι Us.length cli).toProto Us).RBR fun o => ∃ U, Us ++ [U] <+: o.2 ∧ good (o.1.1, o.1.2 U) := by
  induction h with
  | last L Dom₀ As m ε₁ εζ εγ εq pts pos rd =>
    intro Us cli cl hc good h U
    refine (h (⟨Dom₀, subset_rfl⟩, fun x => rd (U (pos x)))).imp fun _ h => ⟨h.1, fun s b v => runs_rbr (hc U) (h.2 s b v) fun c h =>
      runs_rbr (iop_lift _ _) h fun o h => runs_rbr (iop_lift _ _) h fun o' h p => (h p).imp fun _ h => ⟨h.1, fun ζ b v' =>
      (h.2 ζ b v').imp fun _ h => ⟨h.1, fun γ b g => (h.2 γ b g).imp fun _ h => ⟨h.1, fun q b => ?_⟩⟩⟩⟩
    obtain ⟨cols, e, k⟩ := iop_readAll Us.length (List.ofFn fun i => pos (pts q i)) (Us ++ [U])
    have k : ∀ i, cols (pos (pts q i)) = U (pos (pts q i)) := fun i => by simpa using k _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    refine iop_compose ?_
    rw [e]
    refine ⟨U, List.prefix_rfl, ?_⟩
    have := h.2 q b
    simp only [Proto.RBR, mem_filter, Last.Pass, k] at this ⊢
    exact this
  | inner l a m z εs εf εχ ε₈ εq pts es bas pos rd _ ih =>
    intro Us cli cl hc good h U
    refine (h (⟨l.c.Dom, subset_rfl, l.c.lt⟩, fun x => rd (U (pos x)))).imp fun _ h => ⟨h.1, fun s b v =>
      runs_rbr (hc U) (h.2 s b v) fun c h => runs_rbr (iop_lift _ _) h fun o h => iop_compose ?_⟩
    rw [show Us.length + 1 = (Us ++ [U]).length by simp]
    refine (ih _ _ _ (fun U' => ?_) _ ((Proto.rbr_bind _ _).1 h)).mono fun e ⟨U', p, g⟩ => ⟨U, (List.prefix_append _ _).trans p, g⟩
    unfold Iop.Runs handOn
    simp only [Iop.toProto, Proto.bind]
    congr 1
    funext c
    obtain ⟨cols, e, k⟩ := iop_readAll Us.length (List.ofFn fun i => pos (pts c.1 i)) (Us ++ [U] ++ [U'])
    have k : ∀ i, cols (pos (pts c.1 i)) = U (pos (pts c.1 i)) := fun i => by simpa using k _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    rw [iop_bind, e]
    simp only [Proto.bind, iop_bind, show ∀ π : Proto (Dual F _ × F), _ = _ from fun π => iop_lift π (Us ++ [U] ++ [U']),
      Proto.bind_assoc, Iop.toProto, Lvl.End.right, k]
    rfl

variable {F' St J Sh : Type} [Algebra F2 F] [Field F'] [Fintype F'] [Algebra F2 F'] [Fintype St] [Fintype J] {m : ℕ}
variable (B F F' St J Pos Col) in
/-- A list that fits: its plan, its entry (a tower), the places of its bits. -/
structure Lst where
  l : ℕ
  T : Plan F F' St l
  X : Type
  [fX : Fintype X]
  loc : Cube l × St → Option (X × J)
  s : Stage F X
  ι : IStage Pos Col F X
  tower : Tower B F X s
  impl : Impl B X s ι
attribute [instance] Lst.fX
variable (A : Sh → Lst B F Pos Col F' St J) (e : Basis J F2 F) (es : J → F) (m) in
/-- The seal's verifier: the prover names the list. The second output says that oracle U names a table that meets the rows. -/
noncomputable def ver : Iop Pos Col (Prop × ((Pos → Col) → Prop)) := .send Sh fun x =>
  ((A x).ι 0 (.lift ((A x).T.front m es (A x).loc))).bind fun o =>
    .done (o.1, fun U => ∃ φ, o.2 U φ ∧ (A x).T.Rows (Plan.table e (A x).loc φ))
/-- **Soundness.** The chance that a seal is accepted while its first tree, read from the log, names no table that meets the rows is at most n ε + 3 n^2 / (2 |Lab|), for an adversary of n queries. -/
theorem kappa (A : Sh → Lst B F Pos Col F' St J) (e : Basis J F2 F) {es : J → F} (hm : finrank F2 F = 2 ^ m)
    (hes : ∀ j j', Algebra.trace F2 F (es j * e j') = if j' = j then 1 else 0) {Str Lab Ext Inp : Type} [Fintype Lab]
    [Fintype Ext] [Fintype Inp] {ε : ℝ} (hε : 0 ≤ ε) (fmt : (ver m A e es).Format Str (Lab × Ext)) (hg : Iop.Ground ε _ fmt)
    (path : Pos → List Bool) (tag : Inp → Query Col Lab (ℕ × Str)) {n : ℕ} {adv : PolyMultLevels.Prog Inp (Lab × Ext)} (hn : adv.Bound n) :
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      let opens := fun root x c => Path log 0 root (path x) c
      ∃ i l p s o, Iop.Chain opens log ⟨_, fmt, []⟩ i l p ∧ Iop.Ends opens s p.2.2 o p.1 p.2.1 ∧
        ¬ (o.1 → ∃ U, [U] <+: p.2.2.map (descent log path) ∧ o.2 U)) ≤ n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  Iop.trees_sound hε (π := ver m A e es) (good := fun o => o.1.1 → ∃ U, [U] <+: o.2 ∧ o.1.2 U)
    (fun x => iop_compose (((A x).impl.rbr [] _ _
    (fun _ => iop_lift _ _) _ ((A x).T.tower_rbr e (A x).loc hm hes (A x).tower)).mono fun _ ⟨U, p, g⟩ a => ⟨U, p, g a⟩))
    fmt hg path tag hn
end Seal
