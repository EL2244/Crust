import Vrf.Math.Rounds.Witness.Uses
/-! # Statements that fix the mark, the premises, the walk and the bound -/
noncomputable section
namespace Vrf.Rounds.Wit
open Classical Common Nizk Function
/-- The mark stays once it is set, whatever is called later. -/
def Stays : Prop := ∀ (G Z D α β : Type) (RG : G → Type) (V : Z → Type) (Γ : Game V D) ν (E : Env G RG) (p : World RG V α)
  (f : α → World RG V β), chance (Γ.run ν E p) (·.2.2) ≤ chance (Γ.run ν E (p >>= f)) (·.2.2)
/-- Three points. Those in d carry the one digest, which the point 2 names. The point a, if any, also reads the point 0. -/
def probe (d : List (Fin 3)) (a : Option (Fin 3)) (lucky : Table (Val (Z := Fin 3)) → Fin 3 → Fin 32 → Prop) : Luck (Val (Z := Fin 3)) Unit :=
  ⟨⟨fun z _ => if z ∈ d then some () else none, fun z => if z = 2 then .univ else ∅⟩, fun z => if a = some z then [0] else [], lucky⟩
/-- Each game meets the premises, and would fail them if they did not leave out, in this order: new tables with a clash; tables
where a side point is unknown, that are won, that have a clash, or that are not ready; and such tables in the clause steady.
A game that is won from the start breaks the bound. -/
def Premises : Prop := ({ flat with Won := crowd.Won } : Game ..).Ok ν 0 1 0 1 ∧
  (probe [] (some 2) fun T z _ => z = 2 ∧ T 0 = none).Ok ν 0 1 1 ∧
  (probe [0] none fun T z v => z = 0 ∧ v = 0 ∨ z = 2 ∧ T 0 = some 0).Ok ν (1 / 32) 1 1 ∧
  (probe [0, 1] none fun T z _ => z = 2 ∧ T 0 ≠ none ∧ T 1 ≠ none).Ok ν 0 1 1 ∧
  (probe [1] (some 1) fun T z _ => z = 2 ∧ T 1 ≠ none ∧ T 0 = none).Ok ν 0 1 1 ∧
  (probe [1] (some 1) fun T z v => z = 2 ∧ T 1 ≠ none ∧ T 0 = some v).Ok ν (1 / 32) 1 1 ∧
  bound 0 0 0 0 1 < marked (⟨loose, fun z => [z], fun _ => True⟩ : Game (Val (Z := Unit)) Unit) [()]
/-- No statement is true. The verifier reads the points of l and accepts. -/
def asks (l : List Bool) : System (fun (_ : Bool) (_ : Unit) => False) (Val (Z := Bool)) Unit Unit where
  prove _ _ := pure none
  verify _ _ := (fun _ => true) <$> read l
  once := False
  σ := Unit
  start := ()
  set _ _ := none
  simulate _ _ := pure (none, ())
  secret _ := ()
  guess _ _ := []
  extract _ _ _ := none
/-- The simulator programs the point of its statement, which the check of that statement reads. -/
def mine : System (fun (_ : Bool) (_ : Unit) => False) (Val (Z := Bool)) Unit Unit := { asks [] with
  verify := fun s _ => (fun v : Fin 32 => decide (v = 0)) <$> call s, σ := Table (Val (Z := Bool)), start := fun _ => none,
  set := id, simulate := fun s u => pure (some (), update u s (some 0)), guess := fun _ _ => [] }
/-- Ends and Yields leave out tables with a clash and tables that are not ready. A log gives the whole table where cells are
single points, and any part of it where they are not. A simulator may program what the check of its own statement reads. -/
def Logged : Prop := (flat.Ends (asks [false, true]) ∧ flat.Yields (asks [false, true])) ∧
  (let Γ : Game .. := { twin with Won := crowd.Won }; Γ.Ends (asks [true]) ∧ Γ.Yields (asks [true])) ∧
  (∀ L T, flat.Logs L T ↔ table L = T) ∧ (∀ L T, twin.Logs L T ↔ Grows (table L) T) ∧ Apart mine
/-- A walk reads all messages and lists the newest move first, and it ends at a state with no valid challenge. A table
gives no result for a draw. The bound has the stated terms. -/
def Walks : Prop := (∀ (G : Type) (RG : G → Type) (E : Env (G ⊕ (Unit ⊕ Unit × Bool)) (Two RG fun _ => Unit)),
    let X (c : Option Unit) : Chain Unit Bool Unit Unit Unit := ⟨id, fun _ => c, fun _ t => t.map Prod.fst ≠ [true, true, false]⟩
    E.Pr ((X (some ())).escapes (pure ((), [false, true, true]))) = 1 ∧ E.Pr ((X (some ())).escapes (pure ((), [false, true]))) = 0 ∧
    E.Pr ((X none).escapes (pure ((), [false, true, true]))) = 0) ∧
  (∀ T : Table (Val (Z := Unit)), look T (sample (unif Unit)) = none) ∧
  bound (1 / 7) (1 / 11) 2 3 5 = 5 / 7 + 5 / 2 * 15 ^ 2 / 11 ∧ bound (1 / 2 ^ 128) (1 / 2 ^ 256) 2 1 (2 ^ 64) < 1 / 2 ^ 63

theorem stays : Stays := fun G Z D α β RG V Γ ν E p f => by
  rw [chance_eq, chance_eq]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  simp only [Game.run, mean_bind, mean_map, mean_lawWith_seq]
  refine mean_mono _ fun u _ => mean_mono _ fun r _ => ?_
  by_cases h : r.2.2.2
  · refine (ind_le_one _).trans (le_mean _ fun y hy => (ind_pos ?_).ge)
    refine lawWith_inv (Inv := fun u : (Γ.env ν E).σ => u.2.2) (fun c u m y hy => ?_) _ h y hy
    rcases c with g | z
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact m
    · obtain ⟨_, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact .inl m
  · exact (ind_neg h).trans_le zero_le
theorem kept {d a l T T' z} (q : (probe d a l).Quiet ((probe d a l).names 2) T T') (m : z ∈ d) (h : T' z ≠ none) : T z ≠ none := fun n => by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  exact (q.2 z () n ⟨v, hv, if_pos m⟩).1 (by simp [probe])
theorem unknown {Z : Type} {V : Z → Type} {T T' : Table V} (g : Grows T T') {z} (h : T' z = none) : T z = none :=
  by_contra fun n => g.ne_none n h
theorem premises : Premises := by
  have few (d a l z) : ((probe d a l).names z).card ≤ 1 := Finset.card_le_univ _
  have known {T : Table (Val (Z := Fin 3))} {z} (h : T z ≠ none) := Option.ne_none_iff_exists'.1 h
  refine ⟨⟨fun _ _ => chance_le_one _ _, fun _ => by simp [flat], by simp [flat], by simp [flat],
      fun _ => List.length_filter_le _ [_], by simp [crowd], ?_⟩,
    ⟨fun _ _ => chance_le_one _ _, few _ _ _, by simp [probe, Links.Loose], ?_, ?_⟩,
    ⟨fun _ _ => chance_le_one _ _, few _ _ _, by simp [probe], ?_, ?_⟩, ⟨fun _ _ => chance_le_one _ _, few _ _ _, by simp [probe], ?_, ?_⟩,
    ⟨fun _ _ => chance_le_one _ _, few _ _ _, by simp [probe, Links.Loose], ?_, ?_⟩,
    ⟨fun _ _ => chance_le_one _ _, few _ _ _, by simp [probe, Links.Loose], ?_, ?_⟩, ?_⟩
  · refine fun _ _ _ _ _ _ => (chance_none _ fun T _ h => h.2.1 ?_).le
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h.1.1
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h.1.2
    exact ⟨false, true, (), by simp, ⟨v, hv, rfl⟩, w, hw, rfl⟩
  · exact fun T T' z v _ _ q h => ⟨h.1, unknown q.1 h.2⟩
  · exact fun T z _ _ _ k _ => (chance_none _ fun _ _ h => k 0 (by simp [probe, h.1]) h.2).le
  · rintro T T' z v - - q (h | ⟨rfl, h⟩)
    · exact .inl h
    · obtain ⟨w, hw⟩ := known (kept q (z := 0) (by simp) (by simp [h]))
      exact .inr ⟨rfl, by rw [hw, ← h, q.1 _ _ hw]⟩
  · intro T z _ _ nw _ _
    rw [← chance_hit 0, chance_eq, chance_eq]
    refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun v _ h => h.elim (·.2) fun h => (nw ⟨0, 0, h.2, .inl ⟨rfl, rfl⟩⟩).elim)
  · rintro T T' z v - - q ⟨rfl, a, b⟩
    exact ⟨rfl, kept q (by simp) a, kept q (by simp) b⟩
  · refine fun T z _ nc _ _ _ => (chance_none _ fun _ _ h => nc ?_).le
    obtain ⟨v, hv⟩ := known h.2.1
    obtain ⟨w, hw⟩ := known h.2.2
    exact ⟨0, 1, (), by simp, ⟨v, hv, rfl⟩, w, hw, rfl⟩
  · rintro T T' z v - - q ⟨rfl, a, b⟩
    exact ⟨rfl, kept q (by simp) a, unknown q.1 b⟩
  · exact fun T z r _ _ _ _ => (chance_none _ fun _ _ h => r 1 h.2.1 0 (by simp [Luck.game, probe]) h.2.2).le
  · rintro T T' z v r - q ⟨rfl, a, b⟩
    have a' := kept q (by simp) a
    obtain ⟨w, hw⟩ := known (r 1 a' 0 (by simp [Luck.game, probe]))
    exact ⟨rfl, a', by rw [hw, ← b, q.1 _ _ hw]⟩
  · intro T z _ _ _ _ _
    rw [← chance_hit ((T 0).getD 0), chance_eq, chance_eq]
    exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun v _ h => by simp [h.2.2])
  · rw [marked_one _ (by simp), chance_all _ fun _ _ => .inl trivial]; simp [bound]
theorem logged : Logged := by
  have one {T : Table (Val (Z := Bool))} {z l s} (h : look T ((asks (z :: l)).verify s ()) = some true) :
      T z ≠ none ∧ look T ((asks l).verify s ()) = some true := by
    simp only [asks, read, look_map, look_bind, look_call] at h ⊢
    cases e : T z <;> simp_all
  have a : flat.Ends (asks [false, true]) := fun s _ T _ nc _ h => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (one h).1
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (one (one h).2).1
    exact (nc ⟨false, true, (), by simp, ⟨v, hv, rfl⟩, w, hw, rfl⟩).elim
  have b : ({ twin with Won := crowd.Won } : Game ..).Ends (asks [true]) := fun s _ T r _ nw h =>
    (nw ⟨r true (one h).1 false (by simp [twin]), (one h).1⟩).elim
  refine ⟨⟨a, fun s π T L r c w l h => (a s π T r c w (look_mono l.1 h)).elim fun _ => False.elim⟩,
    ⟨b, fun s π T L r c w l h => (b s π T r c w (look_mono l.1 h)).elim fun _ => False.elim⟩,
    fun L T => ⟨fun h => funext fun z => h.2 z (by simp [flat, eq_comm]), fun h => h ▸ ⟨.refl _, fun _ _ => rfl⟩⟩,
    fun L T => ⟨And.left, fun h => ⟨h, fun z k => ?_⟩⟩, fun s z => z = s, fun s u z => ?_, fun s s' π n => ⟨?_, fun _ => trivial⟩⟩
  · have := k (!z) (by cases z <;> simp [twin]); simp at this
  · by_cases e : z = s
    · exact .inr (by simp [e])
    · exact .inl (update_of_ne e ..)
  · simpa [eq_comm] using show ¬ s = s' from n
theorem walks : Walks := ⟨fun _ _ E => ⟨pr_one E fun _ _ _ _ => ⟨by simp, _, rfl, by simp⟩,
  pr_zero E fun _ _ _ h => h.2.elim fun _ h => h.2 (Option.some.inj h.1 ▸ by simp), pr_zero E fun _ _ h => h.2.elim fun _ h => nomatch h.1⟩,
  fun _ => rfl, by norm_num [bound], by norm_num [bound]⟩
end Vrf.Rounds.Wit
