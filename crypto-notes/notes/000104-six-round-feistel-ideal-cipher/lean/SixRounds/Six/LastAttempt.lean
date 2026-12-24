import SixRounds.Six.Faithful
import SixRounds.Six.NewChain

/-!
# The last attempt is faithful

The chains that have been found are completed first. Each has interior points of its own, so completing one never takes away
the room that another needs. After that the checks find nothing, so every queried chain that is still open keeps a gap of
four rounds, and every value that the closure rules call for is free. This does the work of the paper's Lemma 13.6.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W] {M : ℕ}

section
variable {F : Point K W → W} {T P : Set (Point K W)} {B C : Set (Side K W)} {b c : Side K W} {i j : ℕ}

/-- An interior point lies on one queried chain, whichever side names it. -/
theorem Separated.same_chain (sep : Separated F T C) (hb : b ∈ C) (hc : c ∈ C) (int : Interior F T b i)
    (e : c.point F j = b.point F i) (hj : 1 ≤ j ∧ j ≤ 6) : b = c ∧ i = j ∨ b = c.rev F ∧ i + j = 7 := by
  have := int.bounds
  rcases Side.position_eq e with ⟨-, rfl⟩ | ⟨-, _⟩
  · exact .inl ⟨(sep.own hb int hc e).symm, rfl⟩
  · exact .inr ⟨(sep.own hb int (sep.rev_mem hc) ((c.point_rev F i j).trans e)).symm, by omega⟩

/-- After the chains `B` have been completed, a gap of three rounds in a further chain still has a free value. -/
theorem Invariant.free_in_gap (inv : Invariant F T C) (hB : B ⊆ C) (hc : c ∈ C) (lower : used F T B ⊆ P)
    (upper : P ⊆ used F T (insert c B)) (hi : 1 ≤ i ∧ i ≤ 4) (left : c.point F i ∉ P) (right : c.point F (i + 2) ∉ P) :
    ∃ δ, Perturbs F P C δ ∧ δ (c.point F i) = 1 := by
  have sep := inv.separated
  have int : Interior F T c (i + 1) :=
    ⟨⟨i, hi.1, by omega, fun m => left (lower (.inl m))⟩, i + 2, by omega, by omega, fun m => right (lower (.inl m))⟩
  have hδ := sep.perturbs_variableAt inv.checked hc int
  refine ⟨_, ⟨fun {p} hp => by_contra fun n => ?_, hδ.odd, hδ.even⟩, by simp [sep.variableAt_self inv.checked hc int i]⟩
  obtain ⟨b, hb, l, on⟩ := variableAt_ne_zero n
  obtain ⟨m, own, rfl⟩ : ∃ m, Interior F T b m ∧ p = b.point F m := by
    rcases (sep.linked inv.checked hc hb int l (by grind)).2 with ⟨_, own⟩ | ⟨_, own⟩ <;> exact ⟨_, own, by grind⟩
  have missing : ¬ b.LiesIn F P := fun h => l.elim (fun e => left (e ▸ h i (by omega))) fun e => right (e ▸ h _ (by omega))
  obtain ⟨b', hb', j, hj, e⟩ := (upper hp).resolve_left fun m => n (hδ.table m)
  rcases hb' with rfl | hb'
  · rcases sep.same_chain hb hc own e hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · grind
    · simpa [Side.rev] using l.forward_eq
  · have full : b'.LiesIn F P := fun j hj => lower (point_mem_used hb' j hj)
    rcases sep.same_chain hb (hB hb') own e hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [missing full, missing full.rev]

end

namespace Scene
variable [DecidableEq K] [DecidableEq W] {R : Scene K W M} {shift : (Point K W → F2) → W → F2} {T : Table K (Formal W M)}
  {T₀ : Table K W} {found : List (Equation K W)} {z : Point K W} {e : Equation K W} {B : Set (Side K W)}

namespace Faithful
variable (h : R.Faithful T) (gen : R.Generic shift)
include h gen

/-- A queried chain can be traced in the formal table as far as in the true one. -/
theorem exists_trace {c : Side K W} (hc : c ∈ R.C) :
    ∀ j ≤ 7, (∀ i, 1 ≤ i → i < j → c.point R.F i ∈ R.points T) → ∃ a, trace T c j = some a
  | 0, _, _ | 1, _, _ => ⟨_, rfl⟩
  | j + 2, _, known => by
    obtain ⟨a, ha⟩ := exists_trace hc j (by omega) fun i _ _ => known i ‹_› (by omega)
    obtain ⟨b, hb⟩ := exists_trace hc (j + 1) (by omega) fun i _ _ => known i ‹_› (by omega)
    obtain ⟨u, hu, input, -⟩ := h.lift gen (known (j + 1) (by omega) (by omega))
    obtain rfl : u.1 = b := h.unique input (h.stands_trace hb) rfl fun δ hδ => gen.chain hδ hc _ (by omega)
    obtain ⟨y, hy⟩ := Defined.exists_lookup (T := T) ⟨_, mem_row.1 hu, rfl⟩
    exact ⟨a + y, by simp [trace, ha, hb, hy]⟩

variable (small : R.S.card ≤ M)
include small

/-- Filling in the next round of a chain that has been found keeps the table faithful. -/
protected theorem fill (he : R.Found e) (hB : B ⊆ R.C) {j} (hj : j < 6) (pre : fill e T j <+: R.final)
    (lower : used R.F R.T B ⊆ R.points T) (upper : R.points T ⊆ used R.F R.T (insert e.1 B))
    (before : ∀ i, 1 ≤ i → i ≤ j → e.1.point R.F i ∈ R.points T) :
    R.Faithful (fill e T j) ∧ R.points (fill e T j) = insert (e.1.point R.F (j + 1)) (R.points T) := by
  obtain ⟨a, ha⟩ := h.exists_trace gen he.mem j (by omega) fun i _ _ => before i ‹_› (by omega)
  obtain ⟨b, hb⟩ := h.exists_trace gen he.mem (j + 1) (by omega) fun i _ _ => before i ‹_› (by omega)
  have at_point : R.site (nthRound e.1.forward (j + 1), e.1.key, b) = e.1.point R.F (j + 1) :=
    Prod.ext rfl (Prod.ext rfl (h.stands_trace hb).value)
  rw [fill, ha, hb] at pre ⊢
  rw [← at_point]
  refine h.put gen small pre (h.stands_trace hb).drawn ?_ ?_ ?_ ?_ <;> rw [at_point]
  · exact he.liesIn _ (by omega)
  · exact h.adapted he hj ha
  · intro _ c hc i int same
    obtain ⟨k, _, _, missing⟩ : ∃ k, 1 ≤ k ∧ k < j + 1 ∧ e.1.point R.F k ∉ R.points T := by
      rcases h.separated.same_chain hc he.mem int same.symm (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      exacts [int.1, by simpa using (int.rev (j + 1)).1]
    exact missing (before k ‹_› (by omega))
  · -- The far side does not reach the next word, so the gap has at least three rounds.
    intro unreached left
    obtain ⟨i, _, _, missing⟩ : ∃ i, 1 ≤ i ∧ i < 5 - j ∧ (e.1.rev R.F).point R.F i ∉ R.points T := by_contra fun n => by
      push Not at n
      obtain ⟨_, reached⟩ := h.exists_trace gen (h.separated.rev_mem he.mem) (5 - j) (by omega) n
      simp [he.rev, reached] at unreached
    rw [e.1.point_rev R.F i (7 - i)] at missing
    refine gen.free_in_gap hB he.mem lower upper (by omega) left ?_
    by_cases eq : 7 - i = j + 1 + 2
    · exact eq ▸ missing
    · exact h.separated.not_mem he.mem ⟨⟨j + 1, by omega, by omega, left⟩, 7 - i, by omega, by omega, missing⟩

/-- So does completing that chain. -/
protected theorem complete (he : R.Found e) (hB : B ⊆ R.C) (pre : complete e T <+: R.final)
    (start : R.points T = used R.F R.T B) :
    R.Faithful (complete e T) ∧ R.points (complete e T) = used R.F R.T (insert e.1 B) := by
  have stage (j) (hj : j ≤ 6) (T') (eq : T' = (List.range j).foldl (fill e) T) (pre : T' <+: R.final) :
      R.Faithful T' ∧ used R.F R.T B ⊆ R.points T' ∧ R.points T' ⊆ used R.F R.T (insert e.1 B) ∧
        ∀ i, 1 ≤ i → i ≤ j → e.1.point R.F i ∈ R.points T' := by
    induction j generalizing T' with
    | zero =>
      obtain rfl : T' = T := eq
      exact ⟨h, start.ge, start.le.trans fun _ => .imp_right fun ⟨c, hc, r⟩ => ⟨c, .inr hc, r⟩, by omega⟩
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at eq
      subst eq
      obtain ⟨faithful, lower, upper, before⟩ := ih (by omega) _ rfl (prefix_fill.trans pre)
      obtain ⟨faithful, points⟩ := faithful.fill gen small he hB hj pre lower upper before
      rw [points]
      refine ⟨faithful, fun _ m => .inr (lower m), Set.insert_subset (point_mem_used (.inl rfl) _) upper, fun i _ _ => ?_⟩
      by_cases eq : i = j + 1
      exacts [.inl (eq ▸ rfl), .inr (before i ‹_› (by omega))]
  obtain ⟨faithful, lower, upper, all⟩ := stage 6 le_rfl (complete e T) rfl pre
  refine ⟨faithful, Set.Subset.antisymm upper ?_⟩
  rintro p (hp | ⟨c, rfl | hc, j, hj, rfl⟩)
  exacts [lower (.inl hp), all j hj.1 hj.2, lower (point_mem_used hc j)]

/-- Once no check applies, the table may be extended at any point that is computed from it. -/
theorem extend (chk : Checked R.F (R.points T) R.C) {p} (pre : put T p none <+: R.final)
    (drawn : ∀ v, p.input.2 v ≠ 0 → Drawn T v) (mem : R.site p ∈ R.S) :
    R.Faithful (put T p none) ∧ R.points (put T p none) = insert (R.site p) (R.points T) := by
  refine h.put gen small pre drawn mem nofun ?_ fun _ => h.separated.exists_perturbs chk
  rintro ⟨u, hu, rfl⟩
  refine gen.not_interior h.table_subset h.separated chk fun δ hδ =>
    (gen.input hu δ (hδ.anti h.table_subset fun _ => id)).symm.trans (Finset.sum_eq_zero fun v _ => ?_)
  by_cases zero : u.1.input.2 v = 0
  · rw [zero, zero_mul]
  · rw [h.motion_eq_zero hδ (drawn v zero).lt, mul_zero]

end Faithful

variable (R) in
/-- What is true of the table of the last attempt. -/
structure Finished (z : Point K W) : Prop where
  faithful : R.Faithful R.final
  checked : Checked R.F (R.points R.final) R.C
  closed : Closed R.F (R.points R.final)
  query : z ∈ R.points R.final

/-- The table before the query has no variables, so it is faithful. -/
theorem IsAttempt.faithful_start (h : R.IsAttempt T₀ found z) (gen : R.Generic shift) (pre : mapTable .const T₀ <+: R.final) :
    R.Faithful (mapTable .const T₀) ∧ R.points (mapTable .const T₀) = R.T := by
  have same : R.points (mapTable .const T₀) = R.T := by
    rw [h.table_eq]; ext p; simp only [points, mapTable, Set.mem_ofPred_eq, List.mem_map]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by simp⟩, by rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, by simp⟩⟩
  refine ⟨⟨h.sound_start pre, same.ge, fun v ⟨p, hp⟩ => ?_, same ▸ gen.separated⟩, same⟩
  obtain ⟨u, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? hp)
  simpa [Formal.const, Formal.var] using congrArg (·.2.2 v) e

/-- It stays faithful while queried chains are completed, and gains just their points. -/
theorem IsAttempt.completed (h : R.IsAttempt T₀ found z) (gen : R.Generic shift) {es : List (Equation K W)}
    (hes : ∀ e ∈ es, R.Found e) (eq : T = es.foldr complete (mapTable .const T₀)) (pre : T <+: R.final) :
    R.Faithful T ∧ R.points T = used R.F R.T {c | ∃ e ∈ es, e.1 = c} := by
  induction es generalizing T with
  | nil =>
    obtain rfl : T = mapTable .const T₀ := eq
    simpa [used] using h.faithful_start gen pre
  | cons e es ih =>
    rw [List.foldr_cons] at eq
    subst eq
    obtain ⟨he, hes⟩ := List.forall_mem_cons.1 hes
    obtain ⟨faithful, points⟩ := ih hes rfl (prefix_complete.trans pre)
    refine (faithful.complete gen h.small he (by rintro _ ⟨e, m, rfl⟩; exact (hes e m).mem) pre points).imp_right
      (·.trans (congrArg _ (Set.ext fun c => ?_)))
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
    grind

/-- **The last attempt** has free variables, and stands for a closed table that contains the query. -/
theorem IsAttempt.finished (h : R.IsAttempt T₀ found z) (gen : R.Generic shift) (all : R.AllFound found) : R.Finished z := by
  set T₁ := found.foldr complete (mapTable (Formal.const (M := M)) T₀)
  -- Each application of a closure rule keeps the table faithful, and adds an entry unless the table is full.
  have grown (m) (T) (eq : T = grow^[m] (put T₁ (Point.map .const z) none)) (pre : T <+: R.final) :
      R.Faithful T ∧ (∀ e ∈ found, e.1.LiesIn R.F (R.points T)) ∧ z ∈ R.points T ∧
        (min m M ≤ T.length ∨ ∀ p ∈ required T, Defined T p) := by
    induction m generalizing T with
    | zero =>
      obtain rfl : T = put T₁ (Point.map .const z) none := eq
      obtain ⟨faithful, points⟩ := h.completed gen (T := T₁) h.found rfl (prefix_put.trans pre)
      have done (e) (he : e ∈ found) : e.1.LiesIn R.F (R.points T₁) := by
        rw [points]; exact fun j hj => .inr ⟨e.1, ⟨e, he, rfl⟩, j, hj, rfl⟩
      have at_z : R.site (Point.map .const z) = z := site_const z
      obtain ⟨faithful, points⟩ := faithful.extend gen h.small (faithful.checked gen all done) pre (fun _ n => (n rfl).elim)
        (at_z.symm ▸ h.query)
      exact ⟨faithful, fun e he j hj => points_mono prefix_put (done e he j hj), points ▸ .inl at_z.symm, .inl (by omega)⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply'] at eq
      generalize grow^[m] (put T₁ (Point.map .const z) none) = T' at ih eq
      subst eq
      obtain ⟨faithful, done, query, progress⟩ := ih T' rfl (prefix_grow.trans pre)
      rcases grow_cases T' with ⟨p, hp, missing, e⟩ | ⟨stable, e⟩ <;> rw [e] at pre ⊢
      swap; · exact ⟨faithful, done, query, .inr stable⟩
      obtain ⟨drawn, mem⟩ := faithful.of_required h.closed hp
      refine ⟨(faithful.extend gen h.small (faithful.checked gen all done) pre drawn mem).1,
        fun e he j hj => points_mono prefix_put (done e he j hj), points_mono prefix_put query, .inl ?_⟩
      have := progress.resolve_right fun stable => missing (stable p hp)
      unfold put
      split_ifs with full
      · have := full.resolve_left missing; omega
      · simp only [List.length_append, List.length_singleton]; omega
  obtain ⟨faithful, done, query, progress⟩ := grown M R.final h.final_eq (List.prefix_refl _)
  refine ⟨faithful, faithful.checked gen all done, progress.elim (fun full => ?_) (faithful.closed gen), query⟩
  rw [faithful.points_eq_of_full gen h.small (by omega)]
  exact h.closed

end Scene

end SixRounds.Six
