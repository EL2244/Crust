import SixRounds.Six.Search
import SixRounds.Six.Equations

/-!
# The answers to a round query look random

In the real world, the variables of the last attempt are hidden, so revealing them gives independent random words. In the ideal
world, the solver gives each assignment that fits the cipher with at least that probability.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W] {M : ℕ}

/-- The calls for which the entries of a table stand. -/
def entryCalls (T : Table K (Formal W M)) : Set (Point K (Expr K W)) :=
  (fun u => Point.map (Formal.expr (meaning T)) u.1) '' {u | u ∈ T}

/-- These calls read only points of the closed set. -/
theorem Scene.Sound.readsIn {R : Scene K W M} (h : R.Sound R.final) (i : ℕ) {u} (hu : R.final[i]? = some u) :
    (Expr.call u.1.1 u.1.2.1 (u.1.input.expr (meaning R.final))).ReadsIn R.F R.S := by
  induction i using Nat.strong_induction_on generalizing u with | _ i ih => ?_
  refine ⟨Formal.readsIn_expr fun v n => ?_, by rw [Formal.val_expr]; exact h.mem (List.mem_of_getElem? hu)⟩
  obtain ⟨⟨p, hp⟩, lt⟩ := h.input hu v n
  exact h.means hp ▸ ih v lt hp

variable [DecidableEq K] [DecidableEq W] {F : Point K W → W} {T : Table K W} {A found : List (Equation K W)}
  {failed : Finset (Side K W × W)} {z : Point K W} {revealed : List (Expr K W)}

/-- If they have no coincidence with the used points or among themselves, then the attempt is generic. -/
theorem Consistent.generic {S} (con : Consistent M F S T A failed revealed)
    (h : NoCoincidence F revealed (usedCalls {p | Defined T p} (queried A) ∪ entryCalls (attempt M T found z))) :
    ∃ shift, (scene M F S T A found z).Generic shift := by
  obtain ⟨shift, tracks, input⟩ := h.tracks con.keeps
  have same : site F '' entryCalls (attempt M T found z) = (scene M F S T A found z).points (attempt M T found z) := by
    simp only [entryCalls, Set.image_image, site, Point.map, Point.input, Formal.val_expr]; rfl
  refine ⟨shift, con.invariant, same ▸ tracks, fun {u} hu δ hδ => ?_⟩
  have := input _ ⟨u, hu, rfl⟩ δ hδ
  simp only [Point.map, Point.input, Formal.val_expr, Formal.change_expr] at this
  exact this.symm

variable [Finite K] [Finite W]

/-- Substituting the true values for the variables leads to a consistent position in which the query is answered. -/
theorem Consistent.solved {S shift} (con : Consistent M F S T A failed revealed) {R : Scene K W M}
    (hR : R = scene M F S T A found z) (att : R.IsAttempt T found z) (gen : R.Generic shift) (all : R.AllFound found)
    {ws : List (Waiting K W M)} (covers : ∀ e, e ∈ equations R.final ↔ ∃ w ∈ ws, e = w.1 ∨ e = w.1.swap) {ω : Fin M → W}
    (truth : ∀ v, Drawn R.final v → R.truth v = ω v) {revealed'}
    (shown : ∀ e ∈ revealed', e ∈ revealed ∨ ∃ v, Drawn R.final v ∧ e = meaning R.final v) :
    Consistent M R.F R.S (mapTable (Formal.eval ω) R.final) (ws.map (·.1.eval ω) ++ A) failed revealed' ∧
      Defined (mapTable (Formal.eval ω) R.final) z := by
  have fin := att.finished gen all
  have sound := att.sound
  have hC : R.C = queried A := by rw [hR]
  replace con : Consistent M R.F R.S T A failed revealed := by rw [hR]; exact con
  have eval {f : Formal W M} (drawn : ∀ v, f.2 v ≠ 0 → Drawn R.final v) : f.eval ω = f.eval R.truth :=
    Formal.eval_congr fun v n => (truth v (drawn v n)).symm
  -- The new table is that of `F` on the points of the attempt.
  have table : mapTable (Formal.eval ω) R.final = R.final.map fun u => (R.site u.1, R.F (R.site u.1)) :=
    List.map_congr_left fun u hu => Prod.ext (Prod.ext rfl (Prod.ext rfl (eval (sound.drawn_input hu))))
      ((eval (sound.output hu).drawn).trans (sound.output hu).value)
  have points : {p | Defined (mapTable (Formal.eval ω) R.final) p} = R.points R.final := by
    rw [table]
    refine Set.ext fun p => ⟨?_, fun ⟨u, hu, e⟩ => ⟨_, List.mem_map_of_mem hu, e⟩⟩
    rintro ⟨_, m, rfl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
    exact ⟨u, hu, rfl⟩
  -- The new equations are those of its complete chains.
  have solved {e c} (d : R.Describes shift e c) : e.eval ω = (c, c.rev R.F) := by
    rw [← d.eval_eq]
    simp only [Equation.eval, Side.map, eval d.near.outer.drawn, eval d.near.inner.drawn, eval d.far.outer.drawn,
      eval d.far.inner.drawn]
  have new {e : Equation K W} (he : e ∈ ws.map (·.1.eval ω)) : e.2 = e.1.rev R.F ∧ e.1.LiesIn R.F (R.points R.final) := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
    obtain ⟨c, d⟩ := fin.describes gen ((covers _).2 ⟨w, hw, .inl rfl⟩)
    exact solved d ▸ ⟨rfl, d.liesIn⟩
  have sides : queried (ws.map (·.1.eval ω) ++ A) = {c | c ∈ R.C ∨ c.LiesIn R.F (R.points R.final)} := by
    refine Set.ext fun c => ⟨fun ⟨e, he, on⟩ => ?_, fun hc => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · rcases on with rfl | rfl
        exacts [.inr (new he).2, .inr ((new he).1 ▸ (new he).2.rev)]
      · exact .inl (hC ▸ ⟨e, he, on⟩)
    by_cases old : c ∈ R.C
    · obtain ⟨e, he, on⟩ := hC.le old
      exact ⟨e, List.mem_append_right _ he, on⟩
    obtain ⟨e, he, d⟩ := fin.exists_equation gen all (fun e he => (att.found e he).mem) (Or.resolve_left hc old) old
    obtain ⟨w, hw, rfl | rfl⟩ := (covers e).1 he <;> refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
    exacts [.inl (congrArg Prod.fst (solved d)), .inr (congrArg Prod.fst (solved d))]
  refine ⟨⟨con.closed, con.small, ?_, ?_, List.forall_mem_append.2 ⟨fun e he => ⟨(new he).1, fun j hj => ?_⟩, con.chains⟩,
    con.failed, by rw [points, sides]; exact fin.invariant gen, fun δ hδ e he => ?_⟩, points.ge fin.query⟩
  · rw [table]
    exact List.forall_mem_map.2 fun u hu => ⟨rfl, sound.mem hu⟩
  · simpa only [table, List.map_map, Function.comp_def] using fin.faithful.nodup_sites gen
  · obtain ⟨u, hu, e⟩ := (new he).2 j hj
    exact e ▸ sound.mem hu
  · rw [points, sides] at hδ
    rcases shown e he with old | ⟨v, drawn, rfl⟩
    · exact con.keeps δ (att.table_eq ▸ hC ▸ hδ.anti fin.faithful.table_subset fun _ => .inl) e old
    · exact sound.motion_eq_zero (hδ.anti (fun _ => id) fun _ => .inl) drawn.lt

namespace Safe
variable {S : (Point K W → W) → Finset (Point K W)} {P : (Point K W → W) → Prop} {gauss : LinearSystem M → Fin M → F2}
  {Y : Table K W → List (K × Bool × (W × W)) → Cipher K W → ℝ}

/-- **Solving the equations** of the last attempt amounts to giving every variable a fresh random word. Compare Lemma 16.6. -/
theorem run_solver (solver : IsSolver gauss) (nonneg : ∀ T asked E, 0 ≤ Y T asked E) {ws}
    (hws : ws = schedule gauss (equations (attempt M T found z)).length (equations (attempt M T found z)))
    (last : ∀ F, P F → (scene M F (S F) T A found z).IsAttempt T found z ∧ (scene M F (S F) T A found z).AllFound found)
    (h : ∀ T asked A, Safe M S (fun F => P F ∧ Suspected F (S F) asked ∧ Defined T z) T A failed (Y T asked)) :
    Safe M S P T A failed fun E => (unif (Fin M → W)).ex fun ω₀ =>
      Y (mapTable (Formal.eval ((solve ω₀ ws).run (oracleOf E))) (attempt M T found z)) ((solve ω₀ ws).asked (oracleOf E)) E := by
  intro revealed
  refine .generic (usedCalls {p | Defined T p} (queried A) ∪ entryCalls (attempt M T found z))
    (usedCalls_finite.union ((List.finite_toSet _).image _)) (fun F hF a ha => ?_) ?_
  · rcases ha with ha | ⟨u, hu, rfl⟩
    · exact hF.2.usedCalls_readIn a ha
    · exact (List.getElem?_of_mem hu).elim fun i hi => (last F hF.1).1.sound.readsIn i hi
  by_cases possible : ∃ F, (P F ∧ Consistent M F (S F) T A failed revealed) ∧
    NoCoincidence F revealed (usedCalls {p | Defined T p} (queried A) ∪ entryCalls (attempt M T found z))
  swap
  · exact .trivial (add_nonneg (value_nonneg fun _ => Law.ex_nonneg _ _ fun _ => nonneg _ _ _) (by unfold reserve; positivity))
      fun F hF => (possible ⟨F, hF⟩).elim
  -- One real world without coincidences is enough to show that the simulator can order its equations.
  obtain ⟨triangular, covers⟩ : Triangular ws ∧ ∀ e, e ∈ equations (attempt M T found z) ↔ ∃ w ∈ ws, e = w.1 ∨ e = w.1.swap := by
    obtain ⟨F, ⟨hF, con⟩, generic⟩ := possible
    obtain ⟨att, all⟩ := last F hF
    obtain ⟨shift, gen⟩ := con.generic generic
    have fin := att.finished gen all
    rw [hws]
    refine (fin.canWait gen).schedule solver (fun _ => fin.swap_mem gen all fun e he => (att.found e he).mem)
      (fun e he => ?_) le_rfl
    obtain ⟨c, d⟩ := fin.describes gen he
    simp [d.far.forward, d.far.key, d.near.forward, d.near.key, Side.rev]
  -- The ideal world does at least as well as a uniform assignment.
  have ideal := ex_value_le (A := A) (failed := failed) (fun ω : Fin M → W => ws.map fun w : Waiting K W M => w.1.eval ω)
    (fun _ => List.length_map _)
    (fun E => law fun ω₀ => (solve ω₀ ws).run (oracleOf E)) (fun E φ => triangular.solve_uniform E φ)
    fun ω => nonneg (mapTable (Formal.eval ω) (attempt M T found z)) (ws.map fun w => (w.1.eval ω).1.query).reverse
  simp only [triangular.asked]
  refine AtMost.mono ?_ (fun _ => id) (((Law.ex_add ..).trans (congrArg _ (Law.ex_const _ _))).trans_le (add_le_add ideal le_rfl))
  -- In the real world, reveal the variables one by one.
  refine .reveal_all (meaning (attempt M T found z)) (Drawn (attempt M T found z)) _ ?_ ?_ fun ω revealed' shown =>
    (h _ _ _ revealed').mono ?_ le_rfl
  · rintro F hF v ⟨p, hp⟩
    have sound := (last F hF.1.1).1.sound
    exact (congrArg (Expr.ReadsIn F _) (sound.means hp)).mpr (sound.readsIn v hp)
  · rintro F ⟨⟨hF, con⟩, generic⟩ v drawn
    obtain ⟨shift, gen⟩ := con.generic generic
    exact (((last F hF).1.finished gen (last F hF).2).faithful.free v drawn).imp fun δ free => ⟨con.keeps δ free.1, free.2⟩
  · rintro F ⟨⟨⟨hF, con⟩, generic⟩, truth⟩
    obtain ⟨shift, gen⟩ := con.generic generic
    obtain ⟨con', answered⟩ := con.solved rfl (last F hF).1 gen (last F hF).2 covers truth shown
    refine ⟨⟨hF, fun x hx => ?_, answered⟩, con'⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
    exact ⟨_, (con'.chains _ (List.mem_append_left _ (List.mem_map_of_mem hw))).2.mem_suspects, rfl⟩

/-- **A round query** at a point of `S`: the search, and then the solver. -/
theorem run_respond (large : 4 * M ^ 4 ≤ Nat.card W ^ 2) (solver : IsSolver gauss) (nonneg : ∀ T asked E, 0 ≤ Y T asked E)
    (hz : ∀ F, P F → z ∈ S F)
    (h : ∀ T asked A failed, Safe M S (fun F => P F ∧ Suspected F (S F) asked ∧ Defined T z) T A failed (Y T asked)) :
    Safe M S P T A failed fun E => (unif (Fin M → W)).ex fun ω₀ =>
      Y ((respond gauss T z ω₀).run (oracleOf E)) ((respond gauss T z ω₀).asked (oracleOf E)) E := by
  simp only [respond, QueryAlg.run_bind, QueryAlg.asked_bind, QueryAlg.run, QueryAlg.asked, List.append_nil]
  let solving (found) (ω₀) := solve ω₀ (schedule gauss (equations (attempt M T found z)).length (equations (attempt M T found z)))
  refine run_search large (M ^ 2 + 1) (found := []) (Y := fun found asked E => (unif (Fin M → W)).ex fun ω₀ =>
      Y (mapTable (Formal.eval ((solving found ω₀).run (oracleOf E))) (attempt M T found z))
        (asked ++ (solving found ω₀).asked (oracleOf E)) E)
    (fun _ _ _ => Law.ex_nonneg _ _ fun _ => nonneg _ _ _) hz (fun _ _ => nofun) .nil (by simp) fun found asked A failed => ?_
  exact run_solver solver (Y := fun T later => Y T (asked ++ later)) (fun _ _ => nonneg _ _) rfl (fun F hF => hF.2.2)
    fun _ _ _ => (h _ _ _ _).mono fun F _ hF _ => ⟨hF.1.1, List.forall_mem_append.2 ⟨hF.1.2.1, hF.2.1⟩, hF.2.2⟩

end Safe

end SixRounds.Six
