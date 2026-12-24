import Vrf.Hash.Lottery.Proof.Paint
/-! # A uniform table with its schedule: first the candidates, and then the cells that fit them -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Function Common.Subgaussian Quantum.Textbook
namespace Terms
variable (T : Terms) {s : State}
theorem pass_none {g} (h : T.lands s g = none) (u) : T.pass s g u = (T.painted (T.next s g)).map fun r => (update r.1 (T.cell false s) u, r.2) := by
  rw [pass, h]
theorem pass_some {g t} (h : T.lands s g = some t) (u) : T.pass s g u = (unif Node).bind fun y => (T.painted (T.next s g)).map fun r =>
    (update (update r.1 (T.cell true s) y) (T.cell false s) u, ⟨t, s.spent, y⟩ :: r.2) := by
  rw [pass, h]
theorem table_pass (hs : s.spent < T.m) (k : s.slot < T.slots)
    (ih : ∀ g, (unif (T.Cell → Node)).map (fun G => (G, T.onCells G (T.next s g))) = T.painted (T.next s g)) :
    (unif (T.Cell → Node)).map (fun G => (G, T.onCells G s)) = (unif Node).bind fun u => T.pass s (T.gap u) u := by
  conv_lhs => rw [T.unif_cell (T.cell false s), PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [PMF.map_comp, comp_def, T.onCells_step hs k]
  generalize T.gap u = g
  cases e : T.lands s g with
  | none => rw [T.pass_none e, ← ih, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun G => congrArg (update G _ u, ·) (List.nil_append _))
  | some t =>
    rw [T.pass_some e, ← ih]
    conv_lhs => rw [T.unif_cell (T.cell true s), PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun G => ?_)
    simp only [comp_apply, T.onCells_update hs, update_self, Option.map_some, Option.toList_some, List.singleton_append]
theorem pass_min (g u) : T.pass s (min g (T.ends s - s.slot)) u = T.pass s g u := by unfold pass; rw [lands_min, next_min]
theorem after_paint (k : s.slot < T.slots) (g : ℕ) :
    (T.after ((unif Node).map T.gap) s g).bind (fun l => (pi fun z => T.paintLaw (T.paint l z s)).map (·, l)) =
    (T.paintLaw (.inr (T.ends s - s.slot, min g (T.ends s - s.slot)))).bind (T.pass s g) := by
  have a := T.lt_ends s
  have lt := T.lt_next s g
  cases e : T.lands s g with
  | none =>
    have e' := T.lands_none.1 e
    rw [funext (T.pass_none e), after, e, painted]
    simp only [PMF.map_bind]
    rw [PMF.bind_comm]
    refine bind_congr_support _ fun l hl => ?_
    have nx : T.ends s ≤ (T.next s g).slot := by
      have := T.ends_le s
      rcases T.next_cases s g with h | h | h <;> rw [h.1] <;> simp [wends] at * <;> omega
    have sh : T.shows l s = min g (T.ends s - s.slot) :=
      T.shows_eq (by omega) (fun c hc _ => by have := T.le_of_fresh hl c hc; omega) (by omega)
    have : (fun z => T.paintLaw (T.paint l z s)) = update (fun z => T.paintLaw (T.paint l z (T.next s g))) (T.cell false s)
        (T.paintLaw (.inr (T.ends s - s.slot, min g (T.ends s - s.slot)))) := funext fun z => by
      rw [paint_eq, if_pos k, sh, next_min]
      by_cases c : z = T.cell false s
      · rw [if_pos c, c, update_self]
      · rw [if_neg c, update_of_ne c]; split
        · rw [if_neg (by omega)]
        · rfl
    rw [this, pi_update, PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [PMF.map_comp, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun _ => rfl)
  | some t =>
    rw [funext (T.pass_some e), after, e, painted]
    obtain ⟨e1, rfl⟩ := T.lands_eq.1 e
    have nx := T.lands_lt_next e
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map]
    rw [PMF.bind_comm (T.paintLaw _)]
    refine congrArg _ (funext fun y => ?_)
    rw [PMF.bind_comm (T.paintLaw _)]
    refine bind_congr_support _ fun l hl => ?_
    have sh : T.shows (⟨s.slot + g, s.spent, y⟩ :: l) s = g := T.shows_eq (by omega)
      (by simpa using fun c hc _ => by have := T.le_of_fresh hl c hc; omega) (by simp)
    have : (fun z => T.paintLaw (T.paint (⟨s.slot + g, s.spent, y⟩ :: l) z s)) = update (update
        (fun z => T.paintLaw (T.paint l z (T.next s g))) (T.cell true s) (.pure y)) (T.cell false s)
        (T.paintLaw (.inr (T.ends s - s.slot, min g (T.ends s - s.slot)))) := funext fun z => by
      rw [paint_eq, if_pos k, sh, List.find?_cons_of_pos (by simp), min_eq_left (by omega)]
      by_cases c : z = T.cell false s
      · rw [if_pos c, c, update_self]
      · rw [if_neg c, update_of_ne c]; dsimp only
        by_cases d : z = T.cell true s
        · rw [if_pos ⟨by omega, d⟩, d, update_self]; rfl
        · rw [if_neg fun h => d h.2, update_of_ne d, T.paint_cons _ _ nx]
    rw [comp_apply, this, pi_update, pi_update, PMF.pure_bind, PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun _ => rfl)
theorem paintLaw_inr (k g : ℕ) : T.paintLaw (.inr (k, g)) = given (unif Node) fun y => min (T.gap y) k = g := rfl
theorem painted_pass (k : s.slot < T.slots) : T.painted s = (unif Node).bind fun u => T.pass s (T.gap u) u := by
  have := resample (unif Node) (fun u => min (T.gap u) (T.ends s - s.slot)) (T.pass s)
  simp only [funext (T.pass_min _)] at this
  rw [← this, painted, fresh_eq, if_pos k, PMF.bind_map, PMF.bind_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [comp_apply, T.after_paint k, paintLaw_inr]
theorem joint_from (hs : s.spent < T.m) : (unif (T.Cell → Node)).map (fun G => (G, T.onCells G s)) = T.painted s := by
  induction hn : T.slots - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  by_cases k : s.slot < T.slots
  · rw [T.painted_pass k, T.table_pass hs k fun g => ih _ (by have := T.lt_next s g; omega) (T.next_good hs g) rfl]
  · have : given (unif Node) (fun y => min (T.gap y) 0 = 0) = unif Node :=
      statDist_eq_zero.1 (le_antisymm ((statDist_given ..).trans (by simp)) (statDist_nonneg ..))
    have e (z) : T.paintLaw (T.paint [] z s) = unif Node := by rw [paint_eq, if_neg k, paintLaw, this]
    have o (G) : T.onCells G s = [] := by rw [onCells, runI_eq, if_neg k]
    rw [painted, fresh_eq, if_neg k, PMF.pure_bind]
    simp only [e, o, pi_unif]
theorem cells_law : (unif (T.Cell → Node)).map (T.onCells · (T.start 0)) = T.fresh ((unif Node).map T.gap) (T.start 0) := by
  have := congrArg (PMF.map Prod.snd) (T.joint_from (s := T.start 0) T.places.1)
  simpa [painted, PMF.map_comp, PMF.map_bind, comp_def, show ∀ (p : PMF (T.Cell → Node)) (l : List Candidate), p.map (fun _ => l) = .pure l from
    fun p l => PMF.map_const p l] using this
theorem cells_close : statDist ((unif (T.Cell → Node)).map (T.onCells · (T.start 0))) T.lottery ≤ T.slots * T.slip := by
  rw [cells_law, ← lottery_eq]; simpa using T.fresh_close (T.start 0)
/-- The input that a cell stands for. -/
def place (a : Node) (β : Beacons) (z : T.Cell) : T.shape.Pos × Draw := (z.1, ⟨a, z.2.1, z.2.2, β z.2.2⟩)
theorem place_inj (a β) : Injective (T.place a β) := fun z z' h => by
  simp only [place, Prod.mk.injEq, Draw.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2.1 h.2.2.2.1)
theorem place_cell (a β v) (h : s.slot < T.slots) : T.place a β (T.cell v s) = T.input a β v s := by
  have := T.epoch_small h
  simp only [place, cell, input, ix, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
theorem schedule_cells (out a β s) : T.schedule (M := Id) out a β T.slots s = T.onCells (out ∘ T.place a β) s :=
  T.runI_congr (skip := fun s => T.gap (out (T.input a β false s))) (value := fun s => out (T.input a β true s))
    (fun _ => True) (fun _ _ _ => trivial) (fun _ _ l => by simp only [comp, T.place_cell a β _ l, and_self]) trivial
end Terms
theorem lazy_whole' {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (p : Program X Y α) :
    lazy (fun _ => unif Y) p (fun _ => none) = (unif (X → Y)).bind fun H => fixed H p := by
  convert (randomFunction X Y α p).1; rfl
theorem law : Law := fun T a β => by
  have this (g : T.shape.Pos × Draw → Node) : fixed g (T.schedule (M := Program _ Node) call a β T.slots (T.start 0)) =
      .pure (T.onCells (g ∘ T.place a β) (T.start 0)) :=
    T.schedule_cells g a β _ ▸ T.sim_schedule (Hash.Sim.fixed g) (out := call) (out' := g) (fun _ => rfl) a β T.slots (T.start 0)
  have e := T.cells_close
  rw [← unif_comp (T.place_inj a β), PMF.map_comp, comp_def, PMF.map, comp_def] at e
  refine le_of_eq_of_le (congrArg (statDist · _) ((lazy_whole' _).trans (congrArg _ (funext this)))) e
end Vrf.Hash.Lottery
