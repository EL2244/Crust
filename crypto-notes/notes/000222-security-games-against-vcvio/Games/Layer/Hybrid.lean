import Games.Layer.Challenge
import Games.Layer.Once
/-! From the game in which all values are real or random to the game with one challenge, for a function without coins. -/
open Sylvanite ENNReal
namespace Games
variable {Q K P D A α β σ τ : Type} {R : Q → Type} [DecidableEq D] (gen : PMF K) (pub : K → P) (F : K → D → Comp Q R A) (U : PMF A)

/-- Values are remembered. New input number `i` gets a random value if `i < j`, the challenge if `i = j`, and else the value of the function. -/
def turn (j : ℕ) : ∀ q : Q ⊕ D, Log D (fun _ => A) →
    Comp (Q ⊕ D ⊕ D) (SumR R (SumR (fun _ => A) fun _ => A)) (SumR R (fun _ => A) q × Log D fun _ => A)
  | .inl q, T => .query (.inl q) fun r => .pure (r, T)
  | .inr d, T => match T.get d with
    | some a => .pure (a, T)
    | none =>
      if T.length < j then .sample U fun a => .pure (a, ⟨d, a⟩ :: T)
      else if T.length = j then .query (.inr (.inr d)) fun a => .pure (a, ⟨d, a⟩ :: T)
      else .query (.inr (.inl d)) fun a => .pure (a, ⟨d, a⟩ :: T)

/-- `C` with new input number `j` as the challenge. -/
def oneOf (j : ℕ) (C : Comp (Q ⊕ D) (SumR R fun _ => A) Bool) : Challenged Q R D A :=
  (C.sim (turn U j) []).bind fun o => .pure o.1

theorem oneOf_cost {w : Q → ℕ} {m n} {C : Comp (Q ⊕ D) (SumR R fun _ => A) Bool} (h : C.Cost (Sum.elim w fun _ => m) n) (j) :
    (oneOf U j C).Cost (Sum.elim w fun _ => m) n := by
  refine (cost_map ..).2 (cost_sim' ?_ h _)
  rintro (q | d) T
  · exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩
  simp only [turn]
  split
  · exact .pure _ _
  split_ifs
  exacts [.sample _ _ _ fun _ => .pure _ _, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩]

theorem run_ends {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)} (r : σ → τ → Prop)
    (step : ∀ q s t, r s t → ∃ (β : Type) (p : PMF β) (a : β → R q) (f : β → σ) (g : β → τ),
      h q s = p.map (fun b => (a b, f b)) ∧ h' q t = p.map (fun b => (a b, g b)) ∧ ∀ b ∈ p.support, r (f b) (g b))
    {φ : α × σ → β} {ψ : α × τ → β} (e : ∀ a s t, r s t → φ (a, s) = ψ (a, t)) (c : Comp Q R α) {s t} (hr : r s t) :
    (c.run h s).map φ = (c.run h' t).map ψ := by
  induction c generalizing s t with
  | pure a => simp only [Comp.run, PMF.pure_map, e a s t hr]
  | sample p k ih => simp only [Comp.run, PMF.map_bind]; exact congrArg _ (funext fun b => ih b hr)
  | query q k ih =>
    obtain ⟨β, p, a, f, g, e, e', hb⟩ := step q s t hr
    simp only [Comp.run, PMF.map_bind, e, e', PMF.bind_map]
    exact bind_support fun b m => ih _ (hb b m)

variable [DecidableEq Q] (O : ∀ q, PMF (R q))

/-- A program without coins repeats its result once the oracle has its answers. -/
theorem det_again {c : Comp Q R α} (hc : c.Det) {L o} (m : o ∈ (c.run (ro O) L).support) (L' : Log Q R)
    (h : ∀ q r, o.2.get q = some r → L'.get q = some r) : c.run (ro O) L' = PMF.pure (o.1, L') := by
  induction hc generalizing L with
  | pure a => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; rfl
  | query q k _ ih =>
    obtain ⟨u, mu, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    have : u.2.get q = some u.1 := by
      rw [ro] at mu
      cases e : L.get q <;> rw [e] at mu
      · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 mu; simp [get_cons]
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 mu; exact e
    simp only [Comp.run, ro, h q _ (ro_keeps O _ m this), PMF.pure_bind]
    exact ih _ m

/-- Random values for the first `j` inputs, and values of the function for the others. -/
noncomputable def partly (k : K) (j : ℕ) : ∀ q : Q ⊕ D, Log D (fun _ => A) × Log Q R → PMF (SumR R (fun _ => A) q × Log D (fun _ => A) × Log Q R)
  | .inl q, s => (ro O q s.2).map fun o => (o.1, s.1, o.2)
  | .inr d, s => match s.1.get d with
    | some a => PMF.pure (a, s)
    | none =>
      if s.1.length < j then U.map fun a => (a, ⟨d, a⟩ :: s.1, s.2) else ((F k d).run (ro O) s.2).map fun o => (o.1, ⟨d, o.1⟩ :: s.1, o.2)

variable (C : P → Comp (Q ⊕ D) (SumR R fun _ => A) Bool)

theorem withKey_oneOf (j b) : rom O (withKey gen pub F fun p => challenged U b (oneOf U j (C p))) =
    gen.bind fun k => ((C (pub k)).run (partly F U O k (if b then j else j + 1)) ([], [])).map Prod.fst := by
  simp only [rom, withKey, challenged, oneOf, Comp.run, PMF.map_bind, run_subst, run_bind, sim_bind, run_sim, Comp.sim, PMF.pure_map, PMF.bind_map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  congr; funext k
  refine run_ends (fun u s => s = (u.1, u.2.2) ∧ (∀ x ∈ u.2.1.1, Log.get u.1 x ≠ none) ∧ (u.2.1.2 = none ↔ u.1.length ≤ j) ∧
    ∀ c ∈ u.2.1.2, Log.get u.1 c.1 ≠ none ∧ c.1 ∉ u.2.1.1) ?_ ?_ _ ⟨rfl, nofun, by simp, nofun⟩
  · rintro (q | d) ⟨T, ⟨l, c⟩, L⟩ _ ⟨rfl, old, new, apart⟩
    · exact ⟨_, ro O q L, Prod.fst, fun o => (T, (l, c), o.2), fun o => (T, o.2),
        by simp [turn, challenger, Comp.run, Comp.ask, PMF.map, Function.comp_def], rfl, fun _ _ => ⟨rfl, old, new, apart⟩⟩
    dsimp only at old new apart
    have keep {x a} (h : Log.get T x ≠ none) : Log.get (⟨d, a⟩ :: T : Log D fun _ => A) x ≠ none := by rw [get_head]; split <;> simp [h]
    simp only [turn, partly]
    cases e : Log.get T d with
    | some a => exact ⟨Unit, PMF.pure (), fun _ => a, fun _ => (T, (l, c), L), fun _ => (T, L), by simp [Comp.run, PMF.pure_map],
        by simp [PMF.pure_map], fun _ _ => ⟨rfl, old, new, apart⟩⟩
    | none =>
      rcases lt_trichotomy T.length j with h | h | h
      · obtain rfl := new.2 h.le
        exact ⟨A, U, id, fun a => (⟨d, a⟩ :: T, (l, none), L), fun a => (⟨d, a⟩ :: T, L), by simp [h, Comp.run, PMF.map, Function.comp_def],
          if_pos (by split <;> omega), fun _ _ => ⟨rfl, fun x m => keep (old x m), by simp; omega, nofun⟩⟩
      · obtain rfl := new.2 h.le
        have fresh : d ∉ l := fun m => old d m e
        cases b
        · exact ⟨A, U, id, fun a => (⟨d, a⟩ :: T, (l, some (d, a)), L), fun a => (⟨d, a⟩ :: T, L), by simp [h, challenger, Comp.run, PMF.map, Function.comp_def],
            if_pos (by simp [h]), fun _ _ => ⟨rfl, fun x m => keep (old x m), by simp [h], by simp [get_head, fresh]⟩⟩
        · exact ⟨_, (F k d).run (ro O) L, Prod.fst, fun o => (⟨d, o.1⟩ :: T, (l, some (d, o.1)), o.2), fun o => (⟨d, o.1⟩ :: T, o.2),
            by simp [h, challenger, Comp.run, PMF.map, Function.comp_def],
            if_neg (by simp [h]), fun _ _ => ⟨rfl, fun x m => keep (old x m), by simp [h], by simp [get_head, fresh]⟩⟩
      · refine ⟨_, (F k d).run (ro O) L, Prod.fst, fun o => (⟨d, o.1⟩ :: T, (d :: l, c), o.2), fun o => (⟨d, o.1⟩ :: T, o.2),
          by simp [h.ne', h.not_gt, challenger, Comp.run, PMF.map, Function.comp_def],
          if_neg (by split <;> omega), fun _ _ => ⟨rfl, fun x m => ?_, by simp only [new, List.length_cons]; omega, fun c m => ⟨keep (apart c m).1, ?_⟩⟩⟩
        · rcases List.mem_cons.1 m with rfl | m
          exacts [by simp [get_head], keep (old x m)]
        · exact List.not_mem_cons_of_ne_of_not_mem (fun x => (apart c m).1 (x ▸ e)) (apart c m).2
  · rintro a u _ ⟨rfl, -, -, apart⟩
    simp only [decide_eq_true fun c m => (apart c m).2, Bool.and_true]

theorem partly_zero (hF : ∀ k d, (F k d).Det) :
    rom O (withKey gen pub F C) = gen.bind fun k => ((C (pub k)).run (partly F U O k 0) ([], [])).map Prod.fst := by
  simp only [rom, withKey, Comp.run, PMF.map_bind, run_subst]
  congr; funext k
  refine run_ends (fun L s => s.2 = L ∧ ∀ d a, Log.get s.1 d = some a → ∀ L' : Log Q R,
    (∀ q r, L.get q = some r → L'.get q = some r) → (F k d).run (ro O) L' = PMF.pure (a, L')) ?_ (fun _ _ _ _ => rfl) _ ⟨rfl, nofun⟩
  rintro (q | d) _ ⟨T, L⟩ ⟨rfl, h⟩
  · refine ⟨_, ro O q L, Prod.fst, Prod.snd, fun o => (T, o.2), by simp [Comp.run, Comp.ask, PMF.map, Function.comp_def], rfl,
      fun o m => ⟨rfl, fun d a e L' le => h d a e L' fun x r e => le x r (ro_keeps O (.ask q) (o := o) ?_ e)⟩⟩
    simpa [Comp.run, Comp.ask] using m
  simp only [partly]
  cases e : Log.get T d with
  | some a => exact ⟨Unit, PMF.pure (), fun _ => a, fun _ => L, fun _ => (T, L), by simp [h d a e L fun _ _ => id, PMF.pure_map],
      by simp [PMF.pure_map], fun _ _ => ⟨rfl, h⟩⟩
  | none =>
    refine ⟨_, (F k d).run (ro O) L, Prod.fst, Prod.snd, fun o => (⟨d, o.1⟩ :: T, o.2), (PMF.map_id _).symm, rfl, fun o m => ⟨rfl, fun x a e L' le => ?_⟩⟩
    rw [get_head] at e
    split at e
    · subst x; cases e; exact det_again O (hF k d) m L' le
    · exact h x a e L' fun x r e => le x r (ro_keeps O _ m e)

theorem partly_all {n} (h : ∀ p, (C p).Cost signs n) :
    rom O (withTable gen pub U C) = gen.bind fun k => ((C (pub k)).run (partly F U O k n) ([], [])).map Prod.fst := by
  simp only [rom, withTable, Comp.run, PMF.map_bind, run_fst, run_sim, PMF.map_comp]
  congr; funext k
  refine congrArg (PMF.map _) ?_
  obtain ⟨m, le, h⟩ : ∃ m, ([] : Log D fun _ => A).length + m ≤ n ∧ (C (pub k)).Cost signs m := ⟨n, by simp, h _⟩
  generalize C (pub k) = c, ([] : Log D fun _ => A) = T, ([] : Log Q R) = L at *
  induction c generalizing m T L with
  | pure a => rfl
  | sample p c ih => exact congrArg _ (funext fun b => ih b _ _ _ le (cost_sample.1 h b))
  | query q c ih =>
    obtain ⟨one, h⟩ := cost_query.1 h
    rcases q with q | d
    · simp only [Comp.run, partly, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, Function.comp_def]
      exact congrArg _ (funext fun o => ih _ _ _ _ le (h _))
    · simp only [signs, Sum.elim_inr] at one h
      simp only [Comp.run, partly, ro]
      cases Log.get T d with
      | some a => simp only [PMF.pure_map, PMF.pure_bind]; exact ih _ _ _ _ (by omega) (h a)
      | none =>
        simp only [if_pos (show T.length < n by omega), PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, Function.comp_def]
        exact congrArg _ (funext fun a => ih _ _ _ _ (by simp only [List.length_cons]; omega) (h a))

/-- For a function without coins, the advantage with `n` values is the sum of `n` advantages with one challenge. -/
theorem oneOf_sum (hF : ∀ k d, (F k d).Det) {n} (h : ∀ p, (C p).Cost signs n) :
    (rom O (withKey gen pub F C) true).toReal - (rom O (withTable gen pub U C) true).toReal =
      ∑ j ∈ Finset.range n, ((rom O (withKey gen pub F fun p => challenged U true (oneOf U j (C p))) true).toReal -
        (rom O (withKey gen pub F fun p => challenged U false (oneOf U j (C p))) true).toReal) := by
  simp only [withKey_oneOf, if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_range_sub', partly_zero gen pub F U O C hF, partly_all gen pub F U O C h]

end Games
