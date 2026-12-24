import ShortCollisions.ShortMessages.Meetings

/-!
# The search backwards from a vertex dies out

If some ancestor of `v` is not yet explained by the runs found so far, then an edge of a further run lands among the ancestors that
are. There are few of those, so this is luck, and `k` such strokes of luck in a row have total weight at most one. Once these
predictions are spoiled, `k` runs explain all the ancestors of each vertex.
-/

noncomputable section
namespace ShortCollisions.MD.Short.Stage.OldGraph
open Fintype

variable {V Block α : Type} [Fintype V] {r T B k : ℕ} {A A' : ℝ} {st : Stage V Block α r T} (G : st.OldGraph B A)

/-- The predictions that each of `k` runs has an edge that lands among those ancestors of a vertex which the earlier ones explain. -/
def landings (k : ℕ) (hA' : 0 ≤ A') (X : V × Block → Prop) (j : V × (Fin k → Fin r × Fin T)) : st.Prediction k (Fin k) where
  seq i := (j.2 i).1
  pos i := (i, (j.2 i).2)
  target i H y :=
    let found := (Reaches H (G.add X (fun ρ => ∃ i' < i, ρ = (j.2 i').1) H) B · j.1)
    count found ≤ A' ∧ found y
  size _ := A'
  fair i H H' agree := by
    have old (x) (h : st.Old H x) := agree x (.inl h)
    have graph : G.add X (fun ρ => ∃ i' < i, ρ = (j.2 i').1) H' = G.add X (fun ρ => ∃ i' < i, ρ = (j.2 i').1) H := by
      ext x
      rw [add, add, G.determined H H' old, old_congr old]
      refine or_congr_right (and_congr_right' (and_congr_right' (exists_congr fun ρ => and_congr_right ?_)))
      rintro ⟨i', lt, rfl⟩
      rw [Strategy.asks_eq (Strategy.view_eq_iff_asks.2 fun x h => agree x (.inr (.inl ⟨i', lt, h⟩)))]
    rw [graph, reaches_congr (H := H)]
    rintro x (kept | ⟨-, -, _, ⟨i', lt, rfl⟩, asks⟩)
    exacts [old x (G.old H x kept), agree x (.inr (.inl ⟨i', lt, asks⟩))]
  small i H := by
    by_cases small : count (Reaches H (G.add X (fun ρ => ∃ i' < i, ρ = (j.2 i').1) H) B · j.1) ≤ A'
    exacts [(count_mono fun _ h => h.2).trans small, (count_eq_zero fun _ h => small h.1).le.trans hA']

/-- There are `N` vertices, and for each landing there are `r T` positions. -/
theorem landings_weight (hA' : 0 ≤ A') (X : V × Block → Prop) :
    ∑ j, (G.landings k hA' X j).weight = card V * (r * T * (2 * (A' / card V))) ^ k := by
  simp only [Prediction.weight, landings, Finset.prod_const, Finset.sum_const, Finset.card_univ, card_prod, card_fun, card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **What holds for any `k` runs holds for all the runs together.** -/
theorem all_runs {G : st.OldGraph B A} {H : V × Block → V} {X X' : V × Block → Prop} {hA' : 0 ≤ A'}
    (few : ∀ Γ : Fin r → Prop, count Γ ≤ k → FewAncestors H (G.add X Γ H) B A') (hits : Hits (G.landings k hA' X) H X') :
    FewAncestors H (G.add (fun x => X x ∨ X' x) (fun _ => True) H) B A' := fun v => not_lt.1 fun funnel => by
  -- Suppose that `v` has more than `A'` ancestors. Whichever `k` runs are given, a further edge lands among those that they explain.
  have further (Γ : Fin r → Prop) (small : count Γ ≤ k) : ∃ (p : Fin r × Fin T) (x : V × Block), (st.runs p.1).query H p.2 = x ∧
      ¬st.Old H x ∧ (∀ ρ, Γ ρ → ¬(st.runs ρ).Asks H T x) ∧ ¬(st.runs p.1).Asks H p.2 x ∧ ¬X' x ∧
        Reaches H (G.add X Γ H) B (H x) v := by
    by_contra none
    refine not_le.2 funnel (le_trans (count_mono fun u reach => (reach.or_last_outside (G.add X Γ H)).resolve_right ?_)
      (few Γ small v))
    rintro ⟨x, edge, outside, lands, -⟩
    obtain ⟨recent, undeleted, ρ, -, asks⟩ := edge.resolve_left fun h => outside (.inl h)
    obtain ⟨t, lt, e, first⟩ := asks.first
    exact none ⟨(ρ, ⟨t, lt⟩), x, e, recent, fun ρ hρ asks => outside (.inr ⟨recent, fun h => undeleted (.inl h), ρ, hρ, asks⟩),
      first, fun h => undeleted (.inr h), lands⟩
  simp only [exists_eq_left'] at further
  have : Nonempty (Fin r × Fin T) := ⟨(further (fun _ => False) (by simp)).choose⟩
  choose! next spec using further
  -- Start with no runs, and keep adding the run of that edge.
  let found (n : ℕ) : Fin r → Prop := Nat.rec (fun _ => False) (fun _ Γ ρ => Γ ρ ∨ ρ = (next Γ).1) n
  have mem (n : ℕ) (ρ : Fin r) : found n ρ ↔ ∃ i < n, ρ = (next (found i)).1 := by
    induction n with
    | zero => exact ⟨False.elim, fun ⟨_, lt, _⟩ => Nat.not_lt_zero _ lt⟩
    | succ n ih => rw [Nat.exists_lt_succ_right, ← ih]
  have found_eq (i : Fin k) : (fun ρ => ∃ i' < i, ρ = (next (found i')).1) = found i := funext fun ρ => propext
    (Iff.trans ⟨fun ⟨i', lt, e⟩ => ⟨i', lt, e⟩, fun ⟨i', lt, e⟩ => ⟨⟨i', lt.trans i.2⟩, lt, e⟩⟩ (mem i ρ).symm)
  have small (i : Fin k) : count (found i) ≤ k := by
    rw [← found_eq]
    exact (count_le_card_of_surj (fun i : Fin k => (next (found i)).1) fun _ h => h.imp fun _ h => h.2).trans (by simp)
  -- After `k` steps we have a correct prediction that `X'` misses.
  obtain ⟨i, deleted⟩ := hits (v, fun i => next (found i)) ⟨fun _ _ e => congrArg Prod.fst e, fun i => by
    obtain ⟨recent, unasked, first, -⟩ := spec _ (small i)
    rintro (old | ⟨i', lt, asks⟩ | asks)
    exacts [recent old, unasked _ ((mem i _).2 ⟨i', lt, rfl⟩) asks, first asks], fun i => by
    simp only [landings, found_eq]
    exact ⟨few _ (small i) v, (spec _ (small i)).2.2.2.2⟩⟩
  exact (spec _ (small i)).2.2.2.1 deleted

end ShortCollisions.MD.Short.Stage.OldGraph
