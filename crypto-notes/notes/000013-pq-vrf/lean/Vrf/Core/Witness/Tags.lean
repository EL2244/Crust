import Vrf.Core.Witness.Groups
/-! # The tag: gaps, uniqueness, rare sets and prediction -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Quantum Vrf.Core.Proof
open scoped ENNReal
variable {n N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
variable {h : Fin N × K → C} {h' : Outs N K C Y}
/-- Each link waits or lives with the key that it was opened to. -/
def Linked (l : List ((Fin N → C) × LinkSide (Fin N → C) (Fin N → C))) : Prop := ∀ e ∈ l, e.2 = .waiting e.1 ∨ e.2 = .live e.1
omit [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
theorem desk_shape (c) (s : (tag N K C Y).Desk) (ok : Linked s.1) :
    (∃ (β : Type) (q : Prog _ _ β) (f : β → _), (tag N K C Y).desk c s = f <$> q ∧ ∀ b, Linked (f b).2.1 ∧ (f b).2.2 = s.2) ∨
    ∃ k x p f, (tag N K C Y).desk c s = f <$> (vrf N K C Y).verify k x p ∧
      ∀ y, Linked (f y).2.1 ∧ (f y).2.2 = (y.map (k, x, ·)).toList ++ s.2 := by
  have set (j k) : Linked (s.1.set j (k, .live k)) := fun e m => (List.mem_or_eq_of_mem_set m).elim (ok e) fun u => .inr (u ▸ rfl)
  rcases c with x | k | ⟨j, r⟩ | ⟨j, x, p⟩
  · exact .inl ⟨_, _, _, rfl, fun _ => ⟨ok, rfl⟩⟩
  · exact .inl ⟨_, pure (), fun _ => ((), s.1 ++ [(k, .waiting k)], s.2), rfl, fun _ =>
      ⟨fun e m => (List.mem_append.1 m).elim (ok e) fun u => .inl (List.mem_singleton.1 u ▸ rfl), rfl⟩⟩
  · rcases hj : s.1[j]? with _ | ⟨k, w | v | _⟩ <;> simp only [Tag.desk, hj]
    any_goals exact .inl ⟨_, pure (), fun _ => (none, s), rfl, fun _ => ⟨ok, rfl⟩⟩
    obtain rfl : w = k := by simpa using ok _ (List.mem_of_getElem? hj)
    exact .inl ⟨_, pure (), fun _ => (some (true, ()), s.1.set j (w, .live w), s.2), rfl, fun _ => ⟨set j w, rfl⟩⟩
  · rcases hj : s.1[j]? with _ | ⟨k, w | v | _⟩ <;> simp only [Tag.desk, hj]
    any_goals exact .inl ⟨_, pure (), fun _ => (none, s), rfl, fun _ => ⟨ok, rfl⟩⟩
    obtain rfl : v = k := by simpa using ok _ (List.mem_of_getElem? hj)
    exact .inr ⟨v, x, p, _, Functor.map_map .., fun _ => ⟨set j v, rfl⟩⟩
theorem desk_calls (c s) : Law.Calls (fun _ => true) ((tag N K C Y).desk c s) 2 := by
  rcases c with x | k | ⟨j, r⟩ | ⟨j, x, p⟩
  · exact calls_map_call (R := Answer N K C Y) x (·, s) one_le_two
  · trivial
  · rcases hj : s.1[j]? with _ | ⟨k, w | v | _⟩ <;> simp only [Tag.desk, hj] <;> trivial
  · rcases hj : s.1[j]? with _ | ⟨k, w | v | _⟩ <;> simp only [Tag.desk, hj]
    any_goals trivial
    exact Many.calls_fmap _ (Many.calls_fmap _ (verify_calls ..).law)
theorem desk_at {win : (tag N K C Y).Desk → Prog _ _ Prop} (A)
    (H : ∀ s, (∀ c ∈ s.2, ∃ p, h (c.2.1, p) = c.1 c.2.1 ∧ c.2.2 = h' ((c.1, c.2.1), p)) → Holds (join h h') Not (win s)) :
    Holds (join h h') Not (((tag N K C Y).judged win).run A ()) := by
  refine (Holds.serve (host := (tag N K C Y).desk) (I := fun s : (tag N K C Y).Desk => Linked s.1 ∧ ∀ c ∈ s.2, ∃ p, h (c.2.1, p) = c.1 c.2.1 ∧ c.2.2 = h' ((c.1, c.2.1), p))
    (fun x s hs => ?_) (A ()) (s := ([], [])) ⟨fun _ m => (nomatch m), fun _ m => nomatch m⟩).bind fun r u => H _ u.2
  rcases desk_shape x s hs.1 with ⟨_, q, f, e, u⟩ | ⟨k, x, p, f, e, u⟩ <;> rw [e]
  · exact (Holds.any _).map fun b _ => ⟨(u b).1, (u b).2 ▸ hs.2⟩
  · refine (verify_at k x p).map fun y hy => ⟨(u y).1, fun c m => (List.mem_append.1 ((u y).2 ▸ m)).elim (fun m => ?_) (hs.2 c)⟩
    split_ifs at hy with a <;> subst hy <;> simp at m
    exact m ▸ ⟨p, a, rfl⟩
theorem tag_wrong (A) : (tag N K C Y).wrong (rom N K C Y) (truth N K C Y) A ≤ clash N K C := by
  refine le_clash fun h h' ap => desk_at A fun s u => (Holds.anyOf_imp (P := (· ∉ s.2)) fun c => ?_).mono fun a v w => let ⟨c, m, n⟩ := v w; n m
  by_cases m : c ∈ s.2
  · obtain ⟨p, e, y⟩ := u c m
    exact (truth_at ap e).map fun t ht ne => (ne (y ▸ ht)).elim
  · exact (Holds.any _).mono fun _ _ _ => m
theorem tag_gap (xs) : (tag N K C Y).gapAt (rom N K C Y) xs = 0 := by
  refine eq_zero fun h h' => keygen_at.bind fun k u => ?_
  simp only [pure_bind, Option.elim_some]
  induction xs with
  | nil => exact .pure id
  | cons x xs ih =>
    refine (eval_at k.1 k.2 x.1).bind fun o ho => ((verify_at k.1 x.1 (k.2 x.1)).map (P' := (· = ((o, ()), some k.1))) fun v hv => ?_).bind
      fun z hz => ?_
    · rw [hv, if_pos (u _), ho]
    · subst hz; rw [if_neg (by simp [ho])]; exact ih
theorem tag_hits {q : ℕ} {W ε A} (e0 : 0 ≤ ε) (hW : ∀ c x, mass (unif Y) (W c x) ≤ ε) (hA : Law.Calls (fun _ => true) (A ()) q) :
    (tag N K C Y).hits (rom N K C Y) W A ≤ 2 * q * ε := by
  let I (s : (tag N K C Y).Desk) (T : Tab (Answer N K C Y)) := Linked s.1 ∧ ∀ c ∈ s.2, ∃ p, T (.inr ((c.1, c.2.1), p)) = some c.2.2
  have inv (p : Prog _ (Two (Answer N K C Y) (Tag.Move.Reply (tag N K C Y))) Unit) : ∀ s T, I s T →
      ∀ r ∈ (lawWith (ro (coins N K C Y)) (p.serve (tag N K C Y).desk s) T).support, I r.1.2 r.2 := by
    induction p using Prog.induction_do with
    | hp a => intro s T u r hr; rw [mem_lawWith_pure.1 hr]; exact u
    | hs β l f ih =>
      intro s T u r hr
      rw [serve_seq, serve_sample, bind_map_left] at hr
      obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
      exact ih _ s _ ((mem_lawWith_sample.1 hb).2 ▸ u) r hr
    | hc x f ih =>
      intro s T u r hr
      rw [serve_seq, serve_call] at hr
      obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
      refine ih _ _ _ ?_ r hr
      rcases desk_shape x s u.1 with ⟨_, q, f, e, v⟩ | ⟨k, x, p, f, e, v⟩ <;> rw [e] at hb <;> obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hb
      · exact ⟨(v _).1, fun c m => (u.2 c ((v _).2 ▸ m)).imp fun _ t => ro_keeps _ _ t z hz⟩
      · refine ⟨(v _).1, fun c m => (List.mem_append.1 ((v _).2 ▸ m)).elim (fun m => ?_) fun m => (u.2 c m).imp fun _ t => ro_keeps _ _ t z hz⟩
        obtain ⟨y, hy, rfl⟩ : ∃ y, z.1 = some y ∧ (k, x, y) = c := by simpa using m
        exact ⟨p, verify_ro z hz hy⟩
  refine Env.pr_le_ofReal _ (by positivity) ((law_ro _).le.trans ?_)
  have := ro_rare (coins N K C Y) (W := fun | .inl _, _ => False | .inr z, y => y ∈ W z.1.1 z.1.2) (ε := .ofReal ε) ?_
    ((A ()).serve (tag N K C Y).desk ([], []) >>= fun r => pure (∃ c ∈ r.2.2, c.2.2 ∈ W c.1 c.2.1))
    (Hop.calls_add (m := 0) (calls_serve_mul desk_calls hA _) fun _ => trivial) fun _ => none
  · refine (mean_ind_mono _ fun r hr w => ?_).trans (this.trans (le_of_eq ?_))
    · obtain ⟨a, ha, hr⟩ := (mem_lawWith_seq (p := (A ()).serve (tag N K C Y).desk ([], []))).1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      obtain ⟨c, m, w⟩ := w
      obtain ⟨p, t⟩ := (inv _ ([], []) _ ⟨fun _ m => (nomatch m), fun _ m => nomatch m⟩ a ha).2 c m
      exact ⟨_, _, t, w⟩
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; simp
  · rintro (z | z)
    · simp
    · exact (mean_ind _ _).le.trans ((ENNReal.ofReal_toReal ((mean_ind (unif Y) _).symm ▸ mean_ind_ne_top _ _)).ge.trans
        (ENNReal.ofReal_le_ofReal (hW z.1.1 z.1.2)))
theorem tag_links (m A) : ((tag N K C Y).system n).chance (rom N K C Y) (((tag N K C Y).system n).predicts m) A ≤
    (users n N K C Y).chance (rom N K C Y) ((users n N K C Y).predicts m) ((links n N K C Y _).run A) := by
  refine le_tables fun h h' => ?_
  let Rel (s : ((tag N K C Y).system n).State) (t : (Fin n → List Unit) × (users n N K C Y).State) := t.2.1 = s.1 ∧
    t.2.2.1 = (fun i => ((s.2.1 i).1, (s.2.1 i).2.1)) ∧ t.1 = (fun i => (s.2.1 i).2.2) ∧ ∀ e, System.Fresh s.2.2 e → System.Fresh t.2.2.2 e
  rw [run_run]
  simp only [System.game, Code.run, bind_map_left]
  rw [fixed_then, fixed_then]
  refine mean_mono _ fun k _ => le_serve (Rel := Rel) ?_ ?_ (A _) ⟨rfl, rfl, rfl, fun e _ => fresh_users.2 (by simp [System.acts])⟩
  · rintro x ⟨_, σ, l⟩ ⟨_, pk, _, l'⟩ ⟨e₁, e₂, e₃, u⟩
    dsimp only at e₁ e₂ e₃ u; subst e₁ e₂ e₃
    rcases x with x | e | (⟨i, r⟩ | ⟨i, j, x, a⟩) | p
    · exact ⟨_, _, .plain (fun _ => trivial) rfl, .plain (fun _ => trivial) ⟨rfl, rfl, rfl, rfl, u⟩⟩
    · exact ⟨_, _, .plain (fun _ => trivial) rfl, .plain (fun _ => trivial) ⟨rfl, rfl, rfl, rfl, fun e f =>
        fresh_output.2 ⟨u e (fresh_output.1 f).1, (fresh_output.1 f).2⟩⟩⟩
    · refine ⟨_, _, .pure rfl, .pure ⟨rfl, rfl, funext fun j => ?_, funext fun j => ?_, fun e f => u e (fresh_act.1 f).1⟩⟩ <;>
        by_cases e : j = i <;> simp [e]
    · rcases hj : (σ i).2.2[j]? with _ | z <;> simp only [nest, links, System.host, hj, Option.elim]
      · exact ⟨_, _, .pure rfl, .pure ⟨rfl, rfl, rfl, rfl, fun e f => u e (fresh_act.1 f).1⟩⟩
      · refine ⟨_, _, .pure rfl, .pure ⟨rfl, rfl, funext fun j => ?_, funext fun j' => ?_, fun ⟨i', x'⟩ f => ?_⟩⟩
        · by_cases e : j = i <;> simp [e]
        · by_cases e : j' = i
          · subst e; simp only [update_self]; exact List.ext_getElem (by simp) fun _ _ _ => rfl
          · simp [e]
        · have ne : ¬ (i' = i ∧ x' = x) := by
            rintro ⟨rfl, rfl⟩; exact (fresh_act.1 f).2 ⟨_, List.suffix_rfl, j, a, .head _⟩
          exact fresh_after (u _ (fresh_act.1 f).1) nofun (by simpa using ne)
    · exact p.elim
  · rintro a ⟨_, σ, l⟩ ⟨_, pk, _, l'⟩ ⟨e₁, e₂, e₃, u⟩
    dsimp only at e₁ e₂ e₃ u; subst e₁ e₂ e₃
    refine le_of_holds (Holds.anyOf_imp (P := fun c => System.Fresh l c.1 ∧ some (h' ((pk c.1.1, c.1.2), (σ c.1.1).1 c.1.2)) = some c.2)
      fun c => (eval_at _ _ _).map fun y hy w => ⟨w.1, hy ▸ w.2⟩) fun ⟨c, m, w⟩ =>
      Holds.anyOf_of m ((eval_at _ _ _).map fun y hy => ⟨u _ w.1, hy.trans w.2⟩)
theorem tags : Tags n N K C Y := by
  refine ⟨tag_gap, tag_wrong, fun A => ((forksAreWrong _ _ _ (Lifting.tabled_random _ _)).2.1 _ _ A).trans (tag_wrong A),
    fun _ _ _ _ => tag_hits, tag_links, fun m q d h M A hA hM => (tag_links m _).trans ?_⟩
  have := many_via (m := m) (w := 1) (l := 0) (links n N K C Y _) (fun _ _ => rfl) (fun _ => trivial) ?_ (fun _ _ => trivial) A hA hM
  · rwa [one_mul, add_zero] at this
  rintro (e | (⟨i, r⟩ | ⟨i, j, x, a⟩) | p) s
  · exact calls_map_call _ _ le_rfl
  · trivial
  · simp only [links]
    cases (s i)[j]?
    exacts [trivial, calls_map_call _ _ le_rfl]
  · exact p.elim
end Vrf.Core.Table
