import Games.Layer.Many
/-! A PRF with two kinds of input under many keys, where no key is used for both kinds. -/
open Sylvanite
namespace Games
variable {K N D D' A A' α : Type} [DecidableEq N] [DecidableEq D] [DecidableEq D'] [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']
  (key : PMF K) (F : K → D → A) (F' : K → D' → A') (B : Comp (N × D ⊕ N × D') (SumR (fun _ => A) fun _ => A') α)

/-- Both functions under keys drawn by name. -/
noncomputable def bothReal : PMF α := rom (fun _ : N => key) (B.subst fun
  | .inl q => .query q.1 fun k => .pure (F k q.2)
  | .inr q => .query q.1 fun k => .pure (F' k q.2))

/-- Passes on the first kind, and answers the second under keys of its own. -/
noncomputable def firstKind : Comp (N × D) (fun _ => A) α := (B.sim (fun
  | .inl q, L => .query q fun a => .pure (a, L)
  | .inr q, L => .sample (ro (fun _ => key) q.1 L) fun o => .pure (F' o.1 q.2, o.2)) []).bind fun o => .pure o.1

/-- Answers the first kind by a random function of its own, and passes on the second. -/
noncomputable def secondKind : Comp (N × D') (fun _ => A') α := (B.sim (fun
  | .inl q, L => .sample (ro (unif fun _ => A) q L) .pure
  | .inr q, L => .query q fun a => .pure (a, L)) []).bind fun o => .pure o.1

theorem bothReal_eq (s : N → Prop) (h : Asks (Sum.elim (s ·.1) (¬ s ·.1)) B) : bothReal key F F' B = manyReal key F (firstKind key F' B) := by
  simp only [bothReal, manyReal, firstKind, rom, run_subst, run_fst, run_sim, PMF.map_comp]
  refine run_rel _ (fun L u => ∀ n, (s n → Log.get L n = Log.get u.2 n) ∧ (¬ s n → Log.get L n = Log.get u.1 n)) ?_ h fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  rintro (⟨n, d⟩ | ⟨n, d⟩) L ⟨L₂, L₁⟩ hs r
  · obtain ⟨o, b, e, e', -⟩ := ro_step key L L₁ ((r n).1 hs)
    refine ⟨K, o, fun k => F k d, _, fun k => (L₂, if b then ⟨n, k⟩ :: L₁ else L₁), by simp only [Comp.run, e, PMF.bind_map]; rfl,
      by simp only [Comp.run, e', PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_bind, PMF.pure_map, PMF.bind_bind]; rfl, fun k m => ?_⟩
    cases b
    · exact r m
    · exact ⟨fun h => by simp only [if_true, get_head, (r m).1 h], fun h => by simp only [if_true, get_head, if_neg fun e : m = n => h (e ▸ hs), (r m).2 h]⟩
  · obtain ⟨o, b, e, e', -⟩ := ro_step key L L₂ ((r n).2 hs)
    refine ⟨K, o, fun k => F' k d, _, fun k => (if b then ⟨n, k⟩ :: L₂ else L₂, L₁), by simp only [Comp.run, e, PMF.bind_map]; rfl,
      by simp only [Comp.run, e', PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map]; rfl, fun k m => ?_⟩
    cases b
    · exact r m
    · exact ⟨fun h => by simp only [if_true, get_head, if_neg fun e : m = n => hs (e ▸ h), (r m).1 h], fun h => by simp only [if_true, get_head, (r m).2 h]⟩

theorem kinds_meet : prfIdeal (firstKind key F' B) = manyReal key F' (secondKind B) := by
  simp only [prfIdeal, manyReal, firstKind, secondKind, rom, run_subst, run_fst, run_sim, PMF.map_comp]
  refine run_rel _ (fun u v => v = u.swap) ?_ (asks_true B) rfl
  rintro (q | q) ⟨L, T⟩ _ - rfl
  · exact ⟨_, ro (unif fun _ => A) q T, Prod.fst, fun o => (L, o.2), fun o => (o.2, L), by simp only [Comp.run, PMF.map_bind, PMF.pure_map]; rfl,
      by simp only [Comp.run, PMF.map_bind, PMF.pure_map]; rfl, fun _ => rfl⟩
  · exact ⟨_, ro (fun _ => key) q.1 L, fun o => F' o.1 q.2, fun o => (o.2, T), fun o => (T, o.2), by simp only [Comp.run, PMF.map_bind, PMF.pure_map]; rfl,
      by simp only [Comp.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]; rfl, fun _ => rfl⟩

/-- The advantage of a distinguisher against a function under one key. -/
noncomputable def prfGap (B : Comp D (fun _ => A) Bool) : ℝ := (prfReal key F B true).toReal - (prfIdeal B true).toReal

/-- The advantage against both is a sum of advantages under one key, one for each name used. -/
theorem kinds_eq (B : Comp (N × D ⊕ N × D') (SumR (fun _ => A) fun _ => A') Bool) (s : N → Prop) (h : Asks (Sum.elim (s ·.1) (¬ s ·.1)) B) {n n'}
    (hn : Names n (firstKind key F' B)) (hn' : Names n' (secondKind B)) :
    (bothReal key F F' B true).toReal - (prfIdeal (secondKind B) true).toReal =
      ∑ j ∈ Finset.range n, prfGap key F (hybrid key F j (firstKind key F' B)) +
      ∑ j ∈ Finset.range n', prfGap key F' (hybrid key F' j (secondKind B)) := by
  simp only [prfGap]
  rw [← many_eq key F _ hn, ← many_eq key F' _ hn', bothReal_eq key F F' B s h, kinds_meet, sub_add_sub_cancel]

variable {B} (w : N × D → ℕ) (w' : N × D' → ℕ) {n : ℕ}
theorem firstKind_cost (h : B.Cost (Sum.elim w fun _ => 0) n) : (firstKind key F' B).Cost w n := by
  refine (cost_map ..).2 (cost_sim' ?_ h _)
  rintro (q | q) L
  exacts [cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, .sample _ _ _ fun _ => .pure _ _]

theorem secondKind_cost (h : B.Cost (Sum.elim (fun _ => 0) w') n) : (secondKind B).Cost w' n := by
  refine (cost_map ..).2 (cost_sim' ?_ h _)
  rintro (q | q) L
  exacts [.sample _ _ _ fun _ => .pure _ _, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩]

theorem firstKind_rolls (hk : Rolled key) (h : Rolls B) : Rolls (firstKind key F' B) := by
  refine (h.sim ?_ _).bind fun _ => .pure _
  rintro (q | q) L
  exacts [.query _ fun _ => .pure _, .sample (rolled_ro (fun _ => hk) _ _) fun _ => .pure _]

theorem secondKind_rolls (h : Rolls B) : Rolls (secondKind B) := by
  refine (h.sim ?_ _).bind fun _ => .pure _
  rintro (q | q) L
  exacts [.sample (rolled_ro (fun _ => .unif _) _ _) .pure, .query _ fun _ => .pure _]

theorem secondKind_asks {P : N × D' → Prop} (h : Asks (Sum.elim (fun _ => True) P) B) : Asks P (secondKind B) := by
  refine (h.sim ?_ _).bind fun _ => trivial
  rintro (q | q) L h
  exacts [fun _ => trivial, ⟨h, fun _ => trivial⟩]

end Games
