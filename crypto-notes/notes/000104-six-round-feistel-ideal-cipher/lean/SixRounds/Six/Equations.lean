import SixRounds.Six.LastAttempt
import SixRounds.Six.Wait
import SixRounds.Six.Solving

/-!
# The equations of the last attempt can be solved

They are the equations of the complete chains at which the cipher has not been queried. The points of the attempt form a
configuration, so one of any set of these chains can wait. The invariant holds again once they have all been solved.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

namespace Scene
variable {K W : Type} [AddCommGroup W] [Module F2 W] {M : ℕ} (R : Scene K W M) (shift : (Point K W → F2) → W → F2)

/-- The formal side `s` stands for the far side of the chain `c`. -/
structure FarSide (s : Side K (Formal W M)) (c : Side K W) : Prop where
  forward : s.forward = !c.forward
  key : s.key = c.key
  outer : R.Stands R.final s.outer (c.word R.F 7) fun δ => (farChange R.F shift δ c).1
  inner : R.Stands R.final s.inner (c.word R.F 6) fun δ => (farChange R.F shift δ c).2

/-- `e` is the equation of `c`, a complete chain at which the cipher has not been queried. -/
structure Describes (e : Equation K (Formal W M)) (c : Side K W) : Prop where
  near : R.FarSide shift e.1 (c.rev R.F)
  far : R.FarSide shift e.2 c
  liesIn : c.LiesIn R.F (R.points R.final)
  not_mem : c ∉ R.C

variable {R shift} {c : Side K W} {s s' : Side K (Formal W M)} {e e' : Equation K (Formal W M)} {z : Point K W}
  {found : List (Equation K W)}

theorem FarSide.eval_eq (h : R.FarSide shift s c) : s.map (Formal.eval R.truth) = c.rev R.F :=
  Side.ext h.forward h.key h.outer.value h.inner.value

theorem Describes.eval_eq (h : R.Describes shift e c) : e.eval R.truth = (c, c.rev R.F) :=
  Prod.ext (h.near.eval_eq.trans (c.rev_rev _)) h.far.eval_eq

theorem Describes.chain_eq {c'} (h : R.Describes shift e c) (h' : R.Describes shift e c') : c = c' :=
  congrArg Prod.fst (h.eval_eq.symm.trans h'.eval_eq)

theorem Describes.swap (gen : R.Generic shift) (h : R.Describes shift e c) : R.Describes shift e.swap (c.rev R.F) :=
  ⟨(c.rev_rev R.F).symm ▸ h.far, h.near, h.liesIn.rev, fun m => h.not_mem (by simpa using gen.separated.rev_mem m)⟩

theorem Faithful.equation_unique (h : R.Faithful R.final) (he : R.Describes shift e c) (he' : R.Describes shift e' c) : e = e' :=
  have side {s s' c} (hs : R.FarSide shift s c) (hs' : R.FarSide shift s' c) : s = s' :=
    Side.ext (hs.forward.trans hs'.forward.symm) (hs.key.trans hs'.key.symm) (h.unique hs.outer hs'.outer rfl fun _ _ => rfl)
      (h.unique hs.inner hs'.inner rfl fun _ _ => rfl)
  Prod.ext (side he.near he'.near) (side he.far he'.far)

variable (R shift) in
/-- The entry `u` of the final table stands for the `j`-th point of the chain `c`. -/
structure OnChain (c : Side K W) (j : ℕ) (u : Formal W M × Formal W M) : Prop where
  mem : c.point R.F j ∈ R.points R.final
  input : R.Stands R.final u.1 (c.word R.F j) fun δ => shift δ (c.word R.F j)
  output : R.Stands R.final u.2 (R.F (c.point R.F j)) fun δ => δ (c.point R.F j)

theorem describes_of {u₁ u₂ u₅ u₆} (h₁ : R.OnChain shift c 1 u₁) (h₂ : R.OnChain shift c 2 u₂) (h₅ : R.OnChain shift c 5 u₅)
    (h₆ : R.OnChain shift c 6 u₆) (liesIn : c.LiesIn R.F (R.points R.final)) (new : c ∉ R.C) :
    R.Describes shift (⟨c.forward, c.key, u₂.1 + u₁.2, u₁.1⟩, ⟨!c.forward, c.key, u₅.1 + u₆.2, u₆.1⟩) c := by
  refine ⟨⟨(Bool.not_not _).symm, rfl, ?_, ?_⟩, ⟨rfl, rfl, h₅.input.add h₆.output, h₆.input⟩, liesIn, new⟩
  · refine (h₂.input.add h₁.output).congr ?_ fun δ _ => ?_
    · rw [c.word_rev R.F (i := 7) (j := 0) rfl]
      xor [c.word_step R.F 0]
    · rw [farChange, c.word_rev R.F (i := 5) (j := 2) rfl, c.point_rev R.F 6 1]
  · simpa only [farChange, c.word_rev R.F (i := 6) (j := 1) rfl] using h₁.input

namespace Finished
variable [DecidableEq K] [DecidableEq W] (h : R.Finished z) (gen : R.Generic shift)
include h gen

/-- The points of the attempt, in the order of the table, form a configuration. -/
theorem configuration : ∃ time, Configuration R.F R.T R.C (used R.F R.T R.C ∪ R.points R.final) shift time := by
  refine (gen.configuration gen.toTracks (rank := fun p => R.final.findIdx (R.site ·.1 = p)) ?_).imp fun _ ⟨_, cfg, _⟩ => cfg
  intro p _ q hq np nq le
  obtain ⟨u, hu, e⟩ := hq.resolve_left nq
  have lt : R.final.findIdx (R.site ·.1 = q) < R.final.length := List.findIdx_lt_length_of_exists ⟨u, hu, decide_eq_true e⟩
  rw [← of_decide_eq_true (List.findIdx_getElem (w := lt))]
  refine (gen.input (List.getElem_mem lt) _ (perturbs_only np)).symm.trans (Finset.sum_eq_zero fun v _ => ?_)
  refine mul_eq_zero_of_ne_zero_imp_eq_zero fun n => ?_
  have before := (h.faithful.input (List.getElem?_eq_getElem lt) v n).2
  rw [h.faithful.motion_eq (before.trans lt)]
  exact only_of_ne (of_decide_eq_false (List.not_of_lt_findIdx (before.trans_le le)))

/-- **The invariant holds again after a round query** (Lemma 13.8). -/
theorem invariant [Finite K] [Finite W] :
    Invariant R.F (R.points R.final) {c | c ∈ R.C ∨ c.LiesIn R.F (R.points R.final)} := by
  have sep := h.faithful.separated
  obtain ⟨time, cfg⟩ := h.configuration gen
  refine ⟨⟨.imp sep.rev_mem .rev, fun hc int => sep.not_mem (hc.resolve_right int.not_liesIn) int, fun hc int hc' e => ?_⟩,
    ⟨fun hc => hc.elim h.checked.first fun l _ _ _ => l, fun hc => hc.elim h.checked.second fun l _ _ _ _ _ => l⟩, h.closed, .inr,
    cfg.good.ordered ?_ fun c hc j int => cfg.fromAnEnd c (hc.resolve_right int.not_liesIn) j (int.anti h.faithful.table_subset)⟩
  · replace hc := hc.resolve_right int.not_liesIn
    exact sep.own hc int (hc'.resolve_right fun l => sep.not_mem hc int (e ▸ l _ (by have := int.bounds; omega))) e
  · rintro p (hp | ⟨c, hc | hc, j, hj, rfl⟩)
    exacts [.inr hp, .inl (point_mem_used hc j), .inr (hc j hj)]

/-- Each of the simulator's equations is that of a complete chain that has not been queried. -/
theorem describes (he : e ∈ equations R.final) : ∃ c, R.Describes shift e c := by
  simp only [equations, List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton] at he
  obtain ⟨⟨d, k⟩, -, u₁, m₁, u₂, m₂, u₃, m₃, u₄, m₄, u₅, m₅, u₆, m₆, ⟨e₃, e₄, e₅, e₆, formal⟩, rfl⟩ := he
  obtain ⟨c, rfl, rfl, e₁, e₂⟩ := Side.exists_through R.F d k 1 (u₁.1.eval R.truth) (u₂.1.eval R.truth)
  have on {j u} (m : u ∈ row R.final c.forward c.key j) (e : u.1.eval R.truth = c.word R.F j) : R.OnChain shift c j u := by
    replace m := mem_row.1 m
    have at_point : R.site (nthRound c.forward j, c.key, u.1) = c.point R.F j := Prod.ext rfl (Prod.ext rfl e)
    have input := h.faithful.stands_shift gen m
    have output := h.faithful.output m
    rw [at_point] at input output
    exact ⟨⟨_, m, at_point⟩, input, output⟩
  have h₁ := on m₁ e₁.symm
  have h₂ := on m₂ e₂.symm
  have h₃ := on m₃ (e₃ ▸ (h₁.input.add h₂.output).value)
  have h₄ := on m₄ (e₄ ▸ (h₂.input.add h₃.output).value)
  have h₅ := on m₅ (e₅ ▸ (h₃.input.add h₄.output).value)
  have h₆ := on m₆ (e₆ ▸ (h₄.input.add h₅.output).value)
  refine ⟨c, describes_of h₁ h₂ h₅ h₆ (h.closed.liesIn 0 h₁.mem h₂.mem h₃.mem) fun hc => formal ?_⟩
  rw [h.faithful.concrete (h₂.input.add h₁.output) fun δ hδ => by simp [gen.chain hδ hc, Side.drift, ZModModule.add_self],
    h.faithful.concrete h₁.input fun δ hδ => gen.chain hδ hc 1 (by omega)]
  exact ⟨rfl, rfl⟩

variable (all : R.AllFound found) (sub : ∀ e ∈ found, e.1 ∈ R.C)
include all sub

/-- Conversely, every such chain has its equation. -/
theorem exists_equation (liesIn : c.LiesIn R.F (R.points R.final)) (new : c ∉ R.C) :
    ∃ e ∈ equations R.final, R.Describes shift e c := by
  have lift (j) (hj : 1 ≤ j ∧ j ≤ 6) : ∃ u ∈ row R.final c.forward c.key j, R.OnChain shift c j u :=
    (h.faithful.lift gen (liesIn j hj)).imp fun _ ⟨m, i, o⟩ => ⟨m, liesIn j hj, i, o⟩
  have next {j u u' u''} (a : R.OnChain shift c j u) (b : R.OnChain shift c (j + 1) u') (d : R.OnChain shift c (j + 2) u'') :=
    h.faithful.consecutive gen a.mem b.mem d.mem a.input b.output d.input
  obtain ⟨u₁, m₁, h₁⟩ := lift 1 (by omega)
  obtain ⟨u₂, m₂, h₂⟩ := lift 2 (by omega)
  obtain ⟨u₃, m₃, h₃⟩ := lift 3 (by omega)
  obtain ⟨u₄, m₄, h₄⟩ := lift 4 (by omega)
  obtain ⟨u₅, m₅, h₅⟩ := lift 5 (by omega)
  obtain ⟨u₆, m₆, h₆⟩ := lift 6 (by omega)
  refine ⟨_, ?_, describes_of h₁ h₂ h₅ h₆ liesIn new⟩
  simp only [equations, List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton]
  refine ⟨_, mem_frames m₁, u₁, m₁, u₂, m₂, u₃, m₃, u₄, m₄, u₅, m₅, u₆, m₆,
    ⟨next h₁ h₂ h₃, next h₂ h₃ h₄, next h₃ h₄ h₅, next h₄ h₅ h₆, fun ⟨outer, inner⟩ => ?_⟩, rfl⟩
  -- A side without variables would have been found by a check.
  have still {f w m} (hf : R.Stands R.final f w m) (zero : f.2 = 0) (δ) (hδ) : m δ = 0 :=
    (hf.change δ hδ).symm.trans (by simp [zero])
  obtain ⟨e, he, rfl⟩ := all _ (h.faithful.first_check gen h₁.mem h₂.mem h₃.mem fun δ hδ =>
    ⟨still (h₂.input.add h₁.output) outer δ hδ, still h₁.input inner δ hδ⟩) (.inl rfl)
  exact new (sub e he)

/-- So the equations name each chain from both sides. -/
theorem swap_mem (he : e ∈ equations R.final) : e.swap ∈ equations R.final := by
  obtain ⟨c, d⟩ := h.describes gen he
  obtain ⟨e', he', d'⟩ := h.exists_equation gen all sub (d.swap gen).liesIn (d.swap gen).not_mem
  exact h.faithful.equation_unique d' (d.swap gen) ▸ he'

omit all sub in
/-- **The simulator never runs out of chains that can wait.** -/
theorem canWait [Finite K] [Finite W] : CanWait (equations R.final) := by
  intro part sub symm nonempty
  obtain ⟨time, cfg⟩ := h.configuration gen
  have chain {e} (he : e ∈ part) := h.describes gen (sub he)
  obtain ⟨Z, ⟨e, he, d⟩, outer, inner⟩ := cfg.some_chain_can_wait (𝒵 := {c | ∃ e ∈ part, R.Describes shift e c})
    ⟨fun ⟨e, he, d⟩ => ⟨_, symm e he, d.swap gen⟩, fun ⟨_, _, d⟩ j hj => .inr (d.liesIn j hj), fun ⟨_, _, d⟩ => d.not_mem⟩
    (Set.toFinite _) (let ⟨e, he⟩ := List.exists_mem_of_ne_nil _ nonempty; (chain he).imp fun _ d => ⟨e, he, d⟩)
  suffices solves : ∀ {a b}, MovesAlone R.F R.T R.C shift {c | ∃ e ∈ part, R.Describes shift e c} Z (a, b) →
      ∃ ℓ, Solves ℓ (movingOnly e (others e part) a b) from ⟨e, he, solves outer, solves inner⟩
  rintro a b ⟨δ, hδ, moves, still⟩
  have fixed {e'} (he' : e' ∈ part) (ne : e' ≠ e) :
      e'.2.outer.2 ⬝ᵥ R.motion δ = 0 ∧ e'.2.inner.2 ⬝ᵥ R.motion δ = 0 := by
    obtain ⟨c, d'⟩ := chain he'
    rw [d'.far.outer.change δ hδ, d'.far.inner.change δ hδ,
      still c ⟨e', he', d'⟩ fun eq => ne (h.faithful.equation_unique (eq ▸ d') d)]
    exact ⟨rfl, rfl⟩
  refine ⟨R.motion δ, solves_movingOnly.2 ⟨by rw [d.far.outer.change δ hδ, moves], by rw [d.far.inner.change δ hδ, moves], ?_⟩⟩
  rintro s (rfl | ⟨e', m, rfl | rfl⟩)
  · refine fixed (symm e he) fun eq => ?_
    exact Bool.not_ne_self _ (congrArg Side.forward ((eq ▸ d.swap gen).chain_eq d))
  · exact fixed (symm e' (mem_others.1 m).1) fun eq => (mem_others.1 m).2.2 (congrArg Prod.swap eq)
  · exact fixed (mem_others.1 m).1 (mem_others.1 m).2.1

end Finished
end Scene

end SixRounds.Six
