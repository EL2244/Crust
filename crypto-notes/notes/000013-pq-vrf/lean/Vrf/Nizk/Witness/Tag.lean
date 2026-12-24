import Vrf.Nizk.Witness.Broken
/-! # Proofs that are a hash of the witness -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common Function Vrf.Nizk.System
open scoped ENNReal
attribute [-instance] instDecidableEqProd
variable {S W Y : Type} [Fintype Y] [Nonempty Y] (rel : S → W → Prop)
theorem tag_some {s : S} {u : (tag rel Y).σ} {y} (h : u s = some y) : (tag rel Y).simulate s u = pure (some y, u) := by
  show (match u s with | some y => _ | none => _) = _
  rw [h]; rfl
theorem tag_none {s : S} {u : (tag rel Y).σ} (h : u s = none) :
    (tag rel Y).simulate s u = .draw (unif Y) fun y => .ret (some y, update u s (some y)) := by
  show (match u s with | some y => _ | none => _) = _
  rw [h]; rfl
theorem tag_lawful : (tag rel Y).Lawful 1 1 0 0 where
  refl _ := rfl
  start _ := rfl
  plain _ _ := trivial
  guesses _ _ := le_rfl
  prove _ _ := ⟨le_rfl, fun _ => trivial⟩
  verify _ _ := trivial
  simulate s u := by
    cases e : u s
    · rw [tag_none rel e]; exact fun _ _ => trivial
    · rw [tag_some rel e]; trivial
theorem tag_hit {u} : (tag rel Y).Hit u ↔ ∃ x ∈ u.1, ∃ z ∈ u.2.2, z.1 = x := by simp [Hit, tag, eq_comm]
theorem tag_hides : (tag rel Y).Hides (fun _ => unif Y) fun _ _ => 0 := fun G RG E B q n f => by
  refine ((tag rel Y).slack_le_of_steps E _ le_rfl (Inv := fun _ T u T' =>
    (∀ x ∈ u.1, T x ≠ none ∧ T x = u.2.1 x.1) ∧ (∀ x ∉ u.1, T x = T' x) ∧ (∀ s, u.2.1 s ≠ none → ∃ w, (s, w) ∈ u.1) ∧
    ∀ x, T' x ≠ none → ∃ z ∈ u.2.2, z.1 = x) (fun c u h => ?_) (fun _ _ _ _ i => i) (fun z _ T u T' ⟨a, b, c, d⟩ => ?_)
    (fun s w _ T u T' ok ⟨a, b, c, d⟩ => ?_) f ⟨by simp, by simp, fun _ h => (h rfl).elim, by simp⟩).trans (by simp)
  · obtain ⟨x, hx, z, hz, e⟩ := (tag_hit rel).1 h
    cases c <;> simp only [simHost]
    · exact Hop.leaves_map _ fun _ => h
    · exact Hop.leaves_map _ fun _ => (tag_hit rel).2 ⟨x, hx, z, List.mem_cons_of_mem _ hz, e⟩
    · split
      · exact Hop.leaves_map _ fun _ => (tag_hit rel).2 ⟨x, List.mem_cons_of_mem _ hx, z, hz, e⟩
      · exact h
  · rw [show (tag rel Y).patched u.2.1 z = call z from rfl, lawWith_call]
    by_cases m : z ∈ u.1
    · exact .of_forall _ fun _ _ _ => .inl ((tag_hit rel).2 ⟨z, m, _, List.mem_cons_self, rfl⟩)
    have more (x) (h : ∃ y ∈ u.2.2, y.1 = x) (v : Y) : ∃ y ∈ (⟨z, v⟩ : Σ _ : S × W, Y) :: u.2.2, y.1 = x :=
      h.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    cases j : T' z with
    | some v =>
      rw [ro_some _ j, ro_some _ ((b z m).trans j)]
      exact .pure (.inr ⟨rfl, a, b, c, fun x h => more x (d x h) v⟩)
    | none =>
      rw [ro_none _ j, ro_none _ ((b z m).trans j)]
      refine coupled_maps _ fun v _ => .inr ⟨rfl, fun x hx => ?_, fun x hx => ?_, c, fun x h => ?_⟩
      · simpa [update_of_ne (show x ≠ z from fun e => m (e ▸ hx))] using a x hx
      · by_cases e : x = z
        · subst e; simp
        · simp [e, b x hx]
      · by_cases e : x = z
        · exact ⟨_, List.mem_cons_self, e.symm⟩
        · exact more x (d x (by simpa [e] using h)) v
  · rw [show (tag rel Y).prove s w = some <$> call (s, w) from rfl, lawWith_map, lawWith_call, ENNReal.ofReal_zero]
    by_cases m : (s, w) ∈ u.1
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (a _ m).1
      rw [ro_some _ hy, PMF.pure_map, tag_some rel ((a _ m).2.symm.trans hy)]
      exact .pure (.inr ⟨rfl, List.forall_mem_cons.2 ⟨a _ m, a⟩, fun x h => b x fun k => h (List.mem_cons_of_mem _ k),
        fun s' h => (c s' h).imp fun _ => List.mem_cons_of_mem _, d⟩)
    by_cases j : T' (s, w) = none
    swap
    · exact .of_forall _ fun _ _ _ => .inl ((tag_hit rel).2 ⟨_, List.mem_cons_self, d _ j⟩)
    have new (x) (hx : x ∈ u.1) : x.1 ≠ s := fun e => m (ok.2 trivial x hx e ▸ hx)
    have un : u.2.1 s = none := by_contra fun h => (c s h).elim fun _ k => new _ k rfl
    rw [ro_none _ ((b _ m).trans j), tag_none rel un, PMF.map_comp]
    refine coupled_maps _ (g := fun y => ((some y, update u.2.1 s (some y)), T')) fun v _ => .inr ⟨rfl, List.forall_mem_cons.2
      ⟨⟨by simp, (show _ = some v by simp).trans (update_self s (some v) u.2.1).symm⟩, fun x hx => ?_⟩, fun x h => ?_, fun s' h => ?_, d⟩
    · have e : update T (s, w) (some v) x = T x := update_of_ne (fun e : x = (s, w) => m (e ▸ hx)) ..
      exact ⟨e.trans_ne (a x hx).1, e.trans ((a x hx).2.trans (Eq.symm (update_of_ne (new x hx) ..)))⟩
    · rw [List.mem_cons, not_or] at h; simp [h.1, b x h.2]
    · by_cases e : s' = s
      · exact ⟨w, e ▸ List.mem_cons_self⟩
      · exact (c s' ((update_of_ne e (some v) u.2.1).symm.trans_ne h)).imp fun _ => List.mem_cons_of_mem _
theorem two_equal : mean (unif Y) (fun y => mean (unif Y) fun y' => ind (y = y')) = .ofReal (1 / Fintype.card Y) := by
  rw [mean_comm]; simp [mean_ind_eq, ENNReal.ofReal_inv_of_pos, Fintype.card_pos]
theorem tag_holds : Tag := fun S W Y _ _ rel => by
  refine ⟨tag_lawful rel, fun G RG E B q _ => (pr_zero _ ?_).le, tag_hides rel, fun G α RG E X q n m _ => (pr_zero _ ?_).le,
    fun s w h ε l H => ?_, fun s w w' h h' ne ε l H => ?_⟩
  · exact Hop.leaves_bind (Hop.leaves_true _) fun x _ _ a => by
      have := a.2; simp only [decide_eq_false_iff_not] at this; exact this ⟨_, a.1⟩
  · refine leaves_map_iff.2 (leaves_serve (Inv := fun t : (tag rel Y).State => ¬ t.failed) (fun c t h => ?_) X id)
    have k := (tag rel Y).step (RG := RG) true c t
    cases c with
    | other g => exact leaves_mono k fun _ k => k ▸ h
    | hash z => exact leaves_mono k fun _ k => k.2.2.2.1 ▸ h
    | simulate s => exact leaves_mono k fun _ k => k.2.2.2 ▸ h
    | check s π => exact fun l => l.elim h fun l => l.2 (solve_iff.2 (of_decide_eq_true l.1.1))
    | guesses => exact h
  · let B : Asker (fun _ : Empty => Unit) (fun _ : S × W => Y) S W Y Prop :=
      call (Ask.prove s w) >>= fun o => (o = some ·) <$> call (Ask.hash (s, w))
    have a : (unguessed (tag rel Y)).Admits [] s w := ⟨h, by simp⟩
    have := H _ _ .closed B 1 1 ((Asker.Fits.prove _ _).bind fun _ => (Asker.Fits.hash _).map _)
    have e : (unguessed (tag rel Y)).real B = own (.ask (s, w) fun y => .ask (s, w) fun y' => .ret (y = y')) := by
      simp only [B, real, serve_seq, serve_map, serve_call, realHost, if_pos a]; simp [unguessed, tag]; rfl
    have e' : (fun r => r.1 ∨ (unguessed (tag rel Y)).Hit r.2) <$> B.serve (unguessed (tag rel Y)).simHost ([], fun _ => none, []) =
        own (.draw (unif Y) fun y => .ask (s, w) fun y' => .ret (y = y')) := by
      simp only [B, serve_seq, serve_map, serve_call, simHost, if_pos a]; simp [unguessed, tag, Hit, patched]; rfl
    rw [slack_eq, e] at this
    erw [e'] at this
    simp only [Env.Pr, rom_own, ← mean_ind_true, lazy, mean_bind, update_self, mean_pure, ind_true, mean_const, two_equal] at this
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
    exact l.not_ge this
  · let B : Asker (fun _ : Empty => Unit) (fun _ : S × W => Y) S W Y Prop :=
      call (Ask.prove s w) >>= fun o => (¬ o = ·) <$> call (Ask.prove s w')
    have a : (often (tag rel Y)).Admits [] s w := ⟨h, False.elim⟩
    have a' : (often (tag rel Y)).Admits [(s, w)] s w' := ⟨h', False.elim⟩
    have := H _ _ .closed B 0 2 ((Asker.Fits.prove _ _).bind fun _ => (Asker.Fits.prove _ _).map _)
    have e : (often (tag rel Y)).real B = Not <$> own (.ask (s, w) fun y => .ask (s, w') fun y' => .ret (y = y')) := by
      simp only [B, real, serve_seq, serve_map, serve_call, realHost, if_pos a, bind_map_left, if_pos a']; simp [often, tag]; rfl
    rw [slack_eq, e, Env.pr_not, pr_zero _ (p := _ <$> Prog.serve _ _ _) (by
      simp only [B, serve_seq, serve_map, serve_call, simHost, if_pos a, bind_map_left, if_pos a']
      intro y; simp [often, tag, Hit, Prog.bind, Prog.via]; exact fun h => h.elim id fun ⟨_, _, _, _, h⟩ => List.not_mem_nil h)] at this
    simp only [Env.Pr, rom_own, ← mean_ind_true, lazy, mean_bind, mean_pure,
      update_of_ne (show (s, w') ≠ (s, w) from fun e => ne (Prod.mk.inj e).2.symm), two_equal] at this
    rw [ENNReal.toReal_ofReal (by positivity), sub_zero] at this
    exact l.not_ge this
end Vrf.Nizk.Witness
