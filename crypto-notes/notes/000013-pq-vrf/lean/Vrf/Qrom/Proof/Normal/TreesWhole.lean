import Vrf.Qrom.Proof.Normal.TreesKit
/-! # One hash tree with a running transcript is a good prover -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Vrf.Core Function Fintype
open Quantum (Tabled Code)
open Common hiding right map_bind
open Vole (Shape Rel Bits Ops Faker Proof Whole Pt Probe Brief val)
open scoped ENNReal
open Vole (running Space Trees Script Coins Salting)
variable {Z : Type} {V : Z → Type} {Sh : Shape} {Rl : Rel Sh.K Sh.Wit Sh.Pad}

section Any
variable {Γ : Prover Rl V} (H : Γ.O.Small) (nonce : NoDraw Γ.O.nonce)
include H
theorem brief_look (x σ c s d) : Brief (Γ.O.look x σ c s d) (Sh.width + card Sh.E + 2 * Rl.more + 5) := by
  obtain ⟨fix, garbled, hidden, α, a, pads⟩ := d
  exact (H.tapes ..).bind_le (fun _ => (Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ => (H.one _).bind
    fun _ => (H.second ..).bind fun _ => (H.rounds ..).bind fun _ => (H.chi _).bind fun _ => (H.third ..).bind fun _ => .pure _ 0)
    (by omega)
include nonce
theorem brief_kept (x r) : Brief (Γ.kept x r) (Vole.nv Sh Rl) := by
  refine (Brief.bind ⟨nonce, H.nonce⟩ fun _ => (H.salt ..).bind (b := Sh.width + (Sh.width + card Sh.E + 2 * Rl.more + 5 + 0))
    fun σ => ?_).mono (by have := Vole.le_nv Sh Rl; omega)
  split
  · refine (H.regrow ..).bind fun s => ?_
    cases s with
    | none => exact .pure _ _
    | some s => exact (brief_look H ..).bind fun _ => .pure _ 0
  · exact .pure _ _
theorem fixed_keep (t x) : fixed t (Γ.O.keep Γ.F x) = Γ.cell.map fun r => val t (Γ.kept x r) := by
  simp only [Ops.keep, Prover.cell, Prover.kept, Vole.fixed_bind_val t nonce, Vole.fixed_bind_val t (H.salt ..).1, Vole.val_bind,
    PMF.map_bind, PMF.map_comp]
  rw [Math.fixed_seq, Math.fixed_sample]
  refine congrArg _ (funext fun plan => ?_)
  rcases e : Γ.F.found plan with _ | ⟨i, c⟩
  · simp only [Option.elim_none, PMF.pure_bind, comp_def, e]
    exact (PMF.map_const ..).symm
  · simp only [Option.elim_some, PMF.bind_map, comp_def, e, Math.fixed_seq, Math.fixed_sample]
    refine congrArg _ (funext fun o => ?_)
    rw [unif_prod (α := Sh.Draws), PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    rw [PMF.map_comp, PMF.map]
    refine congrArg _ (funext fun l => ?_)
    rw [Vole.fixed_eq_val t (H.regrow ..).1, PMF.pure_bind]
    simp only [comp_def, Vole.val_bind]
    cases val t (Γ.O.T.regrow _ c o) with
    | none => rfl
    | some s => exact Vole.fixed_eq_val t (Vole.noDraw_bind (brief_look H ..).1 fun _ => trivial)
end Any
theorem noDraw_prove {O : Ops Rl Z V} (H : O.Small) (nonce : NoDraw O.nonce) (coins : ∀ s σ w, NoDraw (O.coins s σ w)) (x w) :
    NoDraw (O.prove x w) := by
  obtain ⟨s, m0, tell⟩ := x
  refine Vole.noDraw_bind nonce fun _ => Vole.noDraw_bind (H.salt ..).1 fun σ => Vole.noDraw_bind (coins ..) fun y => And.left
    ((H.grow ..).bind fun _ => (Brief.allD fun _ => H.leaf ..).bind fun _ => (Brief.all fun _ => H.hash ..).bind fun _ =>
      (Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ => (H.one _).bind fun _ =>
      (H.second ..).bind fun _ => (H.rounds ..).bind fun _ => (H.chi _).bind fun _ => (H.third ..).bind fun _ =>
      (H.search _ (H.reveal _ _ _) (H.decides _ _ _) _).bind (b := 0) fun r => ?_)
  rcases r with _ | ⟨i, c, o⟩ <;> exact .pure _ _

section Running
variable {X : Space (S := Sh)} {T : Trees Sh (Pt.Ans (R := Rl) (X := X)) X.Salt} {u} {e : Script Rl X.Salt ↪ X.D} {sa co}
theorem small_running {C co'} (H : (Vole.hashed T u C sa co').Small) : (Vole.hashed T u (running Rl X e) sa co).Small where
  grow := H.grow
  reveal := H.reveal
  decides := H.decides
  regrow := H.regrow
  nonce := by cases co; exacts [trivial, trivial, fun _ => trivial]
  salt := H.salt
  coins s σ w := by
    refine Prog.Calls.map ?_
    cases co; exacts [(Vole.brief_at _).2, (Vole.brief_at _).2, fun _ => trivial]
  leaf := H.leaf
  hash := H.hash
  first _ _ _ _ := .pure _ _
  one _ := Vole.brief_at _
  second _ _ _ _ := .pure _ _
  ask _ _ := Vole.brief_at _
  next _ _ _ := .pure _ _
  chi _ := Vole.brief_at _
  third _ _ _ := .pure _ _
  last h := Vole.brief_lastCall (e h)
theorem rounds_first (t k a h l) : (val t ((running Rl X e).rounds k a h l)).1.1 = h.1 := by
  induction k generalizing h l with
  | zero => rfl
  | succ k ih => simp only [Vole.Chain.rounds, Vole.val_bind]; exact ih ..
theorem look_first (t x σ c s d) : (val t ((Vole.hashed T u (running Rl X e) sa co).look x σ c s d)).h.1.1 = x.1 := by
  obtain ⟨fix, garbled, hidden, α, a, pads⟩ := d
  simp only [Ops.look, Vole.val_bind, Vole.val_pure]
  exact congrArg Prod.fst (rounds_first ..)
end Running

theorem good_whole (F : Whole) (e) {U : Type} [Fintype U] (owner : F.R.St → U) (form : Form F) :
    (whole F e owner).Good (Vole.nv F.S F.R) := by
  obtain ⟨d, sa⟩ : ∃ d, F.sa = .direct d := by have := form.2.1; revert this; cases F.sa <;> simp
  obtain ⟨r, κ, co⟩ : ∃ r κ, F.co = .keyed r κ := by have := form.2.2; revert this; cases F.co <;> simp
  have H : (whole F e owner).O.Small := small_running F.small
  have nonce : (whole F e owner).O.nonce = pure r := by dsimp only [whole, Vole.wholeOps, Vole.hashed]; rw [co]
  have salt (s u) : (whole F e owner).O.salt s u = pure (d (s, u)) := by dsimp only [whole, Vole.wholeOps, Vole.hashed]; rw [sa]
  have nd : NoDraw (whole F e owner).O.nonce := by rw [nonce]; trivial
  refine ⟨brief_kept H nd, fixed_keep H nd, fun k x w => Vole.noDraw_map _ (noDraw_prove (small_running F.small) ?_ ?_ x w), ?_, ?_, ?_⟩
  · dsimp only [Vole.hashed]; rw [co]; trivial
  · intro s σ w; dsimp only [Vole.hashed]; rw [co]; exact Vole.noDraw_map _ (Vole.brief_at _).1
  · intro z s s' a b
    cases z <;> try exact a.elim
    · obtain ⟨d₁, r₁, e₁, rfl⟩ := a; obtain ⟨d₂, r₂, e₂, b⟩ := b
      obtain rfl := Salting.direct.inj (e₁.symm.trans e₂)
      exact congrArg Prod.fst (d₁.injective b)
    all_goals
      obtain ⟨u, rfl, rfl⟩ := a; obtain ⟨u', b, rfl⟩ := b
      rw [e.injective b]
  · intro t x c m z k a
    have key : m.σ = d (x.1, r) ∧ m.v.h.1.1 = x.1 := by
      obtain ⟨-, a, σ, c, s, d, b⟩ := kept_x _ k
      rw [nonce, salt] at a
      exact ⟨a, (congrArg (·.h.1.1) b).trans (look_first ..)⟩
    cases z <;> rcases a with a | a <;> try exact (a rfl).elim
    · exact ⟨d, r, sa, (of_not_not fun n => a (if_neg fun y => n (And.left y))).trans key.1⟩
    all_goals exact ⟨m.v.h, of_not_not fun n => a (if_neg n), key.2⟩
  · intro m z a
    cases z <;> try exact (a rfl).elim
    exact ⟨‹_›⟩
end Vrf.Qrom.Normal.Trees
