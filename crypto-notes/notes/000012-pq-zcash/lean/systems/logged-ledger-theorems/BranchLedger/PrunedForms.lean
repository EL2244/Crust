import BranchLedger.Prune
/-! The forms that the pruned validator accepts, each with the statement that it derived. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Par
variable {W : Type} {P : Par W}
abbrev Trail (P : Par W) := List (P.Mined × P.Stmt) × List P.Mint
def trailStep (δ : Sched P) (u : St P × Trail P) : Op P → St P × Trail P
  | .apply b n ev => match u.1.apply δ b n with
    | some (s', xs) => if ev xs then (s', u.2.1 ++ (block u.1.len b).zip xs, u.2.2 ++ minted u.1.len n) else u
    | none => u
  | .undo => if 0 < u.1.len ∧ u.1.hi < u.1.len + δ.δ then
      (u.1.undo, u.2.1.filter (·.1.t < u.1.len - 1), u.2.2.filter (·.t < u.1.len - 1)) else u
/-- The state moves as St.step does; the trail is only recorded. -/
theorem trailStep_state (δ : Sched P) (u : St P × Trail P) (o) : (trailStep δ u o).1 = (u.1.step δ o).1 := by
  cases o with
  | undo => simp only [trailStep, St.step]; split_ifs <;> rfl
  | apply b n ev =>
    simp only [trailStep, St.step]
    cases u.1.apply δ b n with
    | none => rfl
    | some r => simp only []; split_ifs <;> rfl
def trail (δ : Sched P) (ops : List (Op P)) : St P × Trail P := ops.foldl (trailStep δ) (P.st0 δ, [], [])
def Inv (δ : Sched P) (u : St P × Trail P) : Prop :=
  Rep δ u.1 (u.2.1.map (·.1)) u.2.2 ∧ ∀ z ∈ u.2.1, z.2 = stmt (u.2.1.map (·.1)) u.2.2 z.1.f
theorem Inv.step {δ} {u : St P × Trail P} (I : Inv δ u) (o) : Inv δ (trailStep δ u o) := by
  obtain ⟨R, S⟩ := id I
  have le : ∀ z ∈ u.2.1, z.1.f.l ≤ z.1.t ∧ z.1.t < u.1.len := fun z hz =>
    ⟨(R.valid.each _ (List.mem_map_of_mem hz)).since, R.valid.below _ (List.mem_map_of_mem hz)⟩
  cases o with
  | undo =>
    simp only [trailStep]
    split_ifs with c
    · have e : (u.2.1.filter (·.1.t < u.1.len - 1)).map (·.1) = pre (u.2.1.map (·.1)) (u.1.len - 1) := by
        rw [pre, List.filter_map]; rfl
      refine ⟨e ▸ R.undo c.1 c.2, fun z hz => ?_⟩
      have m := (List.mem_filter.mp hz).1
      have := le z m
      rw [e, S z m]; simp only [stmt, root]; rw [pre_pre _ (by omega), (same_pre _ _ _).root (by omega)]
    · exact I
  | apply b n ev =>
    simp only [trailStep]
    cases hs : u.1.apply δ b n with
    | none => exact I
    | some r =>
      obtain ⟨V, e1, e2, e3, R'⟩ := (R.apply b n).1 r hs
      obtain ⟨s', xs⟩ := r
      simp only at e1 e2 e3 R' ⊢
      split_ifs with c
      · have e : (u.2.1 ++ (block u.1.len b).zip xs).map (·.1) = u.2.1.map (·.1) ++ block u.1.len b := by
          rw [List.map_append, List.map_fst_zip (by simp [e1, block])]
        refine ⟨e ▸ R', fun z hz => ?_⟩
        rw [e]
        rcases List.mem_append.mp hz with m | m
        · have := le z m
          rw [S z m, stmt_stable _ _ _ _ _ (by omega) block_t minted_t]
        · rw [e1, block, List.zip_map'] at m
          obtain ⟨f, -, rfl⟩ := List.mem_map.mp m
          rfl
      · exact I
/-- After any moves the accepted forms meet the unpruned rules, and the derived statements are the unpruned ones. -/
theorem trail_ok (δ : Sched P) (ops : List (Op P)) : Valid (trail δ ops).1.len ((trail δ ops).2.1.map (·.1)) (trail δ ops).2.2 ∧
    ∀ z ∈ (trail δ ops).2.1, z.2 = stmt ((trail δ ops).2.1.map (·.1)) (trail δ ops).2.2 z.1.f := by
  have : ∀ u : St P × Trail P, Inv δ u → Inv δ (ops.foldl (trailStep δ) u) := by
    induction ops with
    | nil => exact fun _ h => h
    | cons o ops ih => exact fun u h => ih _ (h.step o)
  exact (this _ ⟨rep0 δ, by simp⟩).imp_left (·.valid)
/-- Each statement on the trail passed the test of evidence of some move. -/
theorem trail_ev (δ : Sched P) (ops : List (Op P)) : ∀ z ∈ (trail δ ops).2.1, ∃ b n ev xs, .apply b n ev ∈ ops ∧ ev xs = true ∧ z.2 ∈ xs := by
  induction ops using List.reverseRecOn with
  | nil => simp [trail]
  | append_singleton ops o ih =>
    intro z hz
    have old := fun h => (ih z h).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ =>
      And.imp_left (List.mem_append_left [o])
    rw [trail, List.foldl_append, List.foldl_cons, List.foldl_nil, ← trail] at hz
    cases o with
    | undo => simp only [trailStep] at hz; split_ifs at hz; exacts [old (List.mem_filter.mp hz).1, old hz]
    | apply b n ev =>
      simp only [trailStep] at hz
      split at hz
      · split_ifs at hz with c
        exacts [(List.mem_append.mp hz).elim old fun m => ⟨b, n, ev, _, by simp, c, (List.of_mem_zip m).2⟩, old hz]
      · exact old hz
end BranchLedgers.Par
