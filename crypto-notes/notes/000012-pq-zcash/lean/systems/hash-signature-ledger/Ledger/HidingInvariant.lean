import Ledger.IdealToBound
import Ledger.NeverOutputsTrue
/-! safe_side: the hiding invariant with sampled values and found equalities added. -/
namespace Hide.SafeSide
open Function
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat} {ω : K τ Nat → Nat} {b : Bool} {L : List (Tm τ × Nat)} {ans : List Nat} {u : ℚ}
  {fs : List (Tm τ × Tm τ)}
structure IV (fs : List (Tm τ × Tm τ)) (ω : K τ Nat → Nat) (σ : St τ) (L : List (Tm τ × Nat)) (ans : List Nat) : Prop where
  wf : WF σ (Gs ω σ)
  uq : ∀ c c' i, (c, Ref.s i) ∈ σ.tab → (c', Ref.s i) ∈ σ.tab → c = c'
  dr : σ.drawn = L.map (·.2)
  nd : (0 :: σ.drawn).Nodup
  ds : ∀ v ∈ 0 :: σ.drawn, v ∈ σ.seen
  l1 : ∀ e ∈ L, Res (SI ω σ) e.1 (.w e.2)
  l2 : ∀ c v, ((c, Ref.w v) ∈ σ.tab ∨ ∃ p : K τ Nat, c = p.map .w ∧ σ.prog p = some v) → ∃ e ∈ L, KeyR (SI ω σ) e.1 c ∧ e.2 = v
  an : ∀ v ∈ ans, v ∈ σ.seen ∧ (v ∈ σ.drawn → ∃ p, σ.prog p = some v)
  pv : ∀ c ∈ σ.pts, ω c ∈ σ.seen ∧ ω c ∉ σ.drawn
  ft : ∀ p ∈ fs, ∃ r, Res (SI ω σ) p.1 r ∧ Res (SI ω σ) p.2 r
theorem IV.toHide {σ : St τ} (i : IV fs ω σ L ans) : Hide.IV ω σ L ans := ⟨i.wf, i.uq, i.dr, i.nd, i.ds, i.l1, i.l2, i.an⟩
/-- a step without a draw -/
theorem IV.step {σ σ' : St τ} (i : IV fs ω σ L ans) {f : Ref → Ref} (hf : ∀ n, f (.w n) = .w n) (w : WF σ' (Gs ω σ'))
    (uq : ∀ c c' i, (c, Ref.s i) ∈ σ'.tab → (c', Ref.s i) ∈ σ'.tab → c = c') (d : σ'.drawn = σ.drawn) (s : σ.seen ⊆ σ'.seen)
    (pv : ∀ c ∈ σ'.pts, c ∈ σ.pts ∨ (ω c ∈ σ'.seen ∧ ω c ∉ σ.drawn))
    (h : ∀ c r, SI ω σ c r → SI ω σ' (c.map f) (f r)) (pg : ∀ p v, σ.prog p = some v → σ'.prog p = some v)
    (l2 : ∀ c v, ((c, Ref.w v) ∈ σ'.tab ∨ ∃ p : K τ Nat, c = p.map .w ∧ σ'.prog p = some v) →
      ∃ c0, c = c0.map f ∧ ((c0, Ref.w v) ∈ σ.tab ∨ ∃ p : K τ Nat, c0 = p.map .w ∧ σ.prog p = some v)) : IV fs ω σ' L ans :=
  ⟨w, uq, d ▸ i.dr, d ▸ i.nd, fun v hv => s (i.ds v (d ▸ hv)), fun e he => hf e.2 ▸ Res.map hf h _ _ (i.l1 e he),
    fun c v g => by
      obtain ⟨c0, rfl, g2⟩ := l2 c v g; obtain ⟨e, he, k, ev⟩ := i.l2 c0 v g2; exact ⟨e, he, k.map hf h, ev⟩,
    fun v hv => ⟨s (i.an v hv).1, fun g => ((i.an v hv).2 (d ▸ g)).imp fun p => pg p v⟩,
    fun c hc => d ▸ (pv c hc).elim (fun m => ⟨s (i.pv c m).1, (i.pv c m).2⟩) id,
    fun p hp => have ⟨r, a, b⟩ := i.ft p hp; ⟨f r, Res.map hf h _ _ a, Res.map hf h _ _ b⟩⟩
theorem IV.see {σ : St τ} (i : IV fs ω σ L ans) (l) : IV fs ω (σ.see l) L ans :=
  i.step (f := fun x => x) (fun _ => rfl) (i.wf.see l) i.uq rfl Finset.subset_union_left (fun _ => .inl) (idm fun _ _ h => h) (fun _ _ h => h)
    fun c _ g => ⟨c, (K.map_id' c).symm, g⟩
theorem ue_look (hu : 0 ≤ u) {σ : St τ} (i : IV fs ω σ L ans) (cl : Closed σ) {t a} (ha : ∀ n ∈ a, n ∈ σ.seen)
    {k : Nat → St τ → O τ} (h : ∀ v σ', IV fs ω σ' L (v :: ans) → Closed σ' → ExtInv ω σ σ' → SI ω σ' ((K.call t a).map .w) (.w v) →
      prg N b (k v σ') (Tω ω) ≤ u) : prg N b (σ.look (.call t a) k) (Tω ω) ≤ u := by
  have key : ∀ v, simT σ.prog (Gs ω (σ.got (.call t a) v)) = update (simT σ.prog (Gs ω σ)) (.call t a) (some v) →
      (simT σ.prog (Gs ω σ) (.call t a) = none ∨ simT σ.prog (Gs ω σ) (.call t a) = some v) →
      (v ∈ σ.drawn → ∃ p, σ.prog p = some v) → (σ.prog (.call t a) = none → v = ω (.call t a) ∧ v ∉ σ.drawn) →
      prg N b (k v (σ.got (.call t a) v)) (Tω ω) ≤ u := fun v e o d d' => by
    have m : ∀ c r, SI ω σ c r → SI ω (σ.got (.call t a) v) c r := fun c r h => h.imp_right fun ⟨t', vs, v', x, g, y⟩ =>
      ⟨t', vs, v', x, (congrFun e _).trans (upd_keep o g), y⟩
    have j := i.step (σ' := σ.got (.call t a) v) (f := fun x => x) (fun _ => rfl)
      ((i.wf.add ha (.refl _) (cl.ne t a) rfl rfl rfl e).got _ _) i.uq rfl (Finset.subset_insert _ _) (fun c hc => by
        simp only [St.got] at hc ⊢; split at hc
        · rcases Finset.mem_insert.1 hc with rfl | hc
          · obtain ⟨rfl, z⟩ := d' ‹_›; exact .inr ⟨Finset.mem_insert_self _ _, z⟩
          · exact .inl hc
        · exact .inl hc) (idm m) (fun _ _ h => h)
      fun c _ g => ⟨c, (K.map_id' c).symm, g⟩
    refine h v _ ⟨j.wf, j.uq, j.dr, j.nd, j.ds, j.l1, j.l2, fun x hx => ?_, j.pv, j.ft⟩ cl ⟨⟨fun _ h => h, le_rfl⟩, m, rfl⟩
      (.inr ⟨t, a, v, rfl, (congrFun e _).trans (update_self ..), rfl⟩)
    rcases List.mem_cons.1 hx with rfl | hx
    exact ⟨Finset.mem_insert_self _ _, d⟩; exact j.an x hx
  unfold St.look LeakSimulator.H
  cases hp : σ.prog (.call t a) with
  | some v =>
    simp only [St.flag, prg]; rw [if_neg (by simp)]
    have s : simT σ.prog (Gs ω σ) (.call t a) = some v := by simp [simT, hp]
    refine key v ?_ (.inr s) (fun _ => ⟨_, hp⟩) (by simp [hp])
    rw [← s, update_eq_self]; congr 1; funext c; simp [Gs, St.got, hp]
  | none =>
    simp only [St.flag, prg, Tω]; split
    · exact hu
    · rename_i x
      refine key _ (by rw [gs_ins (σ := σ) (p := .call t a) (by simp [St.got, hp]), simT_G hp]) ?_ (fun d => absurd (by simp [d]) x) fun _ => ⟨rfl, fun d => absurd (by simp [d]) x⟩
      simp only [simT, hp, Gs, Option.none_or]; split <;> simp
theorem IV.drop {σ : St τ} {v} (j : IV fs ω σ L (v :: ans)) : IV fs ω σ L ans :=
  ⟨j.wf, j.uq, j.dr, j.nd, j.ds, j.l1, j.l2, fun x hx => j.an x (List.mem_cons_of_mem _ hx), j.pv, j.ft⟩
theorem ue_node (hu : 0 ≤ u) {σ : St τ} (w : IV fs ω σ L ans) (cl : Closed σ) {c : K τ Ref} (hc : ∀ r ∈ c.args, Live σ r)
    {k : Ref → St τ → O τ} (h : ∀ r σ', IV fs ω σ' L ans → Closed σ' → ExtInv ω σ σ' → Live σ' r → SI ω σ' c r →
      prg N b (k r σ') (Tω ω) ≤ u) : prg N b (node c σ k) (Tω ω) ≤ u := by
  have w1 := w.see (c.args.filterMap Ref.word)
  have ok := ok_see hc
  have ex : ExtInv ω σ (σ.see (c.args.filterMap Ref.word)) := ExtInv.rfl (a := σ)
  have cl1 : Closed (σ.see (c.args.filterMap Ref.word)) := cl
  unfold node
  generalize σ.see (c.args.filterMap Ref.word) = ρ at *
  cases hp : c.plain with
  | some p =>
    obtain ⟨rfl, t, a, rfl⟩ := plain_some hp
    exact ue_look hu w1 cl1 (fun n hn => ok (.w n) (List.mem_map_of_mem hn)) fun v σ' w' cl' e s =>
      h (.w v) _ w'.drop cl' (ex.trans e) (by rintro i ⟨⟩) s
  | none =>
    cases hl : ρ.tab.lookup c with
    | some r =>
      simp only [hl]
      have hm : (c, r) ∈ ρ.tab := by
        obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.1 hl; rw [e]; simp
      exact h r ρ w1 cl1 ex (w1.wf.ok _ hm).2 (.inl hm)
    | none =>
      simp only [hl]
      have nn : ρ.next ∉ ρ.sec := fun x => lt_irrefl _ (w1.wf.lt _ x)
      have m : ∀ base c' r, Step ρ.tab base c' r → Step ((c, .s ρ.next) :: ρ.tab) base c' r :=
        fun _ _ _ h => h.imp_left (List.mem_cons_of_mem _)
      refine h (.s ρ.next) _ (w1.step (f := fun x => x) (fun _ => rfl) (w1.wf.new ok hp hl) ?_ rfl subset_rfl (fun _ => .inl) (idm (m _))
        (fun _ _ h => h) fun c' _ g => ⟨c', (K.map_id' c').symm, g.imp_left fun g => by simpa using g⟩)
        (fun e he => by rcases List.mem_cons.1 he with rfl | he; exact hp; exact cl1 e he)
        (ex.trans ⟨⟨fun i hi => List.mem_cons_of_mem _ hi, Nat.le_succ _⟩, m _, ?_⟩) (by rintro i ⟨⟩; simp) (.inl (by simp))
      · intro c1 c2 j g1 g2
        rcases List.mem_cons.1 g1 with g1 | g1 <;> rcases List.mem_cons.1 g2 with g2 | g2
        · cases g1; cases g2; rfl
        · cases g1; exact absurd ((w1.wf.ok _ g2).2 _ rfl) nn
        · cases g2; exact absurd ((w1.wf.ok _ g1).2 _ rfl) nn
        · exact w1.uq _ _ _ g1 g2
      · unfold nOf; congr 1; funext x; congr 1; funext v
        refine propext ⟨fun g => (Res.new (m := ρ.next) ?_ ?_ x _ g).resolve_right nofun, Res.mono (m _)⟩
        · rintro c' r (g | g)
          · rcases List.mem_cons.1 g with g | g
            · cases g; exact .inr rfl
            · exact .inl (.inl g)
          · exact .inl (.inr g)
        · rintro c' r (g | ⟨t, vs, _, rfl, _⟩) x
          · exact nn ((w1.wf.ok _ g).1 _ x)
          · simp [K.map, K.args] at x
mutual
theorem ue_ev (hu : 0 ≤ u) : ∀ (x : Tm τ) {σ : St τ} (_ : IV fs ω σ L ans) (_ : Closed σ) {k : Ref → St τ → O τ}
    (_ : ∀ r σ', IV fs ω σ' L ans → Closed σ' → ExtInv ω σ σ' → Live σ' r → Res (SI ω σ') x r → prg N b (k r σ') (Tω ω) ≤ u),
    prg N b (evI x σ k) (Tω ω) ≤ u
  | .w n, σ, w, cl, k, h => by simp only [evI]; exact h (.w n) σ w cl .rfl (by rintro i ⟨⟩) rfl
  | .atom i, σ, w, cl, k, h => by simp only [evI]; exact ue_node hu w cl (c := .atom i) (by simp [K.args]) h
  | .h t a, σ, w, cl, k, h => by
    simp only [evI]
    exact ue_evs hu a w cl fun rs σ' w' cl' ex lv g => ue_node hu w' cl' (c := .call t rs) lv
      fun r σ2 w2 cl2 ex2 l2 s => h r σ2 w2 cl2 (ex.trans ex2) l2 ⟨rs, g.mono ex2.2.1, s⟩
theorem ue_evs (hu : 0 ≤ u) : ∀ (a : List (Tm τ)) {σ : St τ} (_ : IV fs ω σ L ans) (_ : Closed σ) {k : List Ref → St τ → O τ}
    (_ : ∀ rs σ', IV fs ω σ' L ans → Closed σ' → ExtInv ω σ σ' → (∀ r ∈ rs, Live σ' r) → Ress (SI ω σ') a rs →
      prg N b (k rs σ') (Tω ω) ≤ u), prg N b (evIs a σ k) (Tω ω) ≤ u
  | [], σ, w, cl, k, h => by simp only [evIs]; exact h [] σ w cl .rfl (by simp) rfl
  | x :: a, σ, w, cl, k, h => by
    simp only [evIs]
    refine ue_ev hu x w cl fun r σ' w' cl' ex lv g => ue_evs hu a w' cl' fun rs σ2 w2 cl2 ex2 lv2 g2 =>
      h (r :: rs) σ2 w2 cl2 (ex.trans ex2) (fun y hy => ?_) ⟨r, rs, rfl, g.mono ex2.2.1, g2⟩
    rcases List.mem_cons.1 hy with rfl | hy
    exact lv.ext ex2.1; exact lv2 y hy
end
theorem ue_settle (hu : 0 ≤ u) {k : St τ → O τ} (h : ∀ σ', IV fs ω σ' L ans → Closed σ' → prg N b (k σ') (Tω ω) ≤ u) :
    ∀ (n : Nat) (σ : St τ), IV fs ω σ L ans → σ.tab.length ≤ n → prg N b (settle n σ k) (Tω ω) ≤ u
  | 0, σ, w, hn => h σ w fun e he => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)] at he; cases he
  | n + 1, σ, w, hn => by
    unfold settle
    cases hp : pick σ.tab with
    | none => exact h σ w (pick_none _ hp)
    | some x =>
      obtain ⟨p, r, l⟩ := x
      obtain ⟨t, a, rfl, hm, ha, sub, hk, len, sp, f1, f2⟩ := w.wf.pick hp
      have fr : simT σ.prog (Gs ω σ) (.call t a) = none := by simp [simT, f1, f2]
      cases r with
      | w v =>
        refine ue_settle hu h n { σ with tab := l, prog := update σ.prog (.call t a) (some v) }
          (w.step (f := fun x => x) (fun _ => rfl) (w.wf.add ha sub hk rfl rfl rfl simT_P)
            (fun _ _ _ g g' => w.uq _ _ _ (sub.subset g) (sub.subset g')) rfl subset_rfl (fun _ => .inl) (idm ?_)
            (fun _ _ g => upd_keep (.inl f1) g) fun c u g => ⟨c, (K.map_id' c).symm, ?_⟩) (by simp only; omega)
        · rintro c r (g | ⟨t', vs, v', x, g, y⟩)
          · rcases sp _ g with g | g
            · cases g; exact .inr ⟨t, a, v, rfl, by simp [simT], rfl⟩
            · exact .inl g
          · exact .inr ⟨t', vs, v', x, (congrFun simT_P _).trans (upd_keep (.inl fr) g), y⟩
        · rcases g with g | ⟨p, rfl, g⟩
          · exact .inl (sub.subset g)
          · by_cases e : p = .call t a
            · subst e; simp at g; exact .inl (g ▸ hm)
            · exact .inr ⟨p, rfl, by simpa [update_of_ne e] using g⟩
      | s i =>
        simp only [St.note, prg, LeakSimulator.H, f1, St.flag, Tω]; split
        · exact hu
        · rename_i hv; simp only [decide_eq_true_eq] at hv
          have e : simT σ.prog (Gs ω { σ with tab := l, pts := insert (.call t a) σ.pts }) =
              update (simT σ.prog (Gs ω σ)) (.call t a) (some (ω (.call t a))) := by
            rw [gs_ins (σ := σ) (p := .call t a) rfl, simT_G f1]
          refine ue_settle hu h n _ (w.step (f := Ref.put i (ω (.call t a))) (put_w _ _)
            ((w.wf.add (σ' := { σ with tab := l, pts := insert (.call t a) σ.pts }) ha sub hk rfl rfl rfl e).put hv)
            (put_uq sub.subset w.uq _ _) rfl (Finset.subset_insert _ _) (fun c hc => by
              rcases Finset.mem_insert.1 hc with rfl | hc
              · exact .inr ⟨Finset.mem_insert_self _ _, fun d => hv (w.ds _ (.tail _ d))⟩
              · exact .inl hc) ?_ (fun _ _ g => g) ?_) (by simp [St.put]; omega)
          · rintro c r (g | ⟨t', vs, v', rfl, g, rfl⟩)
            · rcases sp _ g with g | g
              · cases g; exact .inr ⟨t, a, _, put_pl .., (congrFun e _).trans (update_self ..), by simp [Ref.put]⟩
              · exact .inl (List.mem_map.2 ⟨_, g, rfl⟩)
            · exact .inr ⟨t', vs, v', put_pl .., (congrFun e _).trans (upd_keep (.inl fr) g), put_w ..⟩
          · rintro c u (g | ⟨p, rfl, g⟩)
            · obtain ⟨c0, rfl, g | ⟨g, _⟩⟩ := put_mem g
              · exact ⟨c0, rfl, .inl (sub.subset g)⟩
              · exact absurd (w.uq _ _ _ (sub.subset g) hm) (hk _ g)
            · exact ⟨_, (put_pl ..).symm, .inr ⟨p, rfl, g⟩⟩
theorem IV.draw {σ : St τ} (w : IV fs ω σ L ans) {x i v} (g : Res (SI ω σ) x (.s i)) (hv : v ∉ σ.seen) :
    IV ((x, .w v) :: fs) ω ({ σ with drawn := v :: σ.drawn }.put i v) ((x, v) :: L) ans := by
  have m : ∀ c r, SI ω σ c r → SI ω ({ σ with drawn := v :: σ.drawn }.put i v) (c.map (Ref.put i v)) (r.put i v) := by
    rintro c r (g | ⟨t', vs, v', rfl, g, rfl⟩)
    · exact .inl (List.mem_map.2 ⟨_, g, rfl⟩)
    · exact .inr ⟨t', vs, v', put_pl .., g, put_w ..⟩
  have toHide : ∀ c u, ((c, Ref.w u) ∈ σ.tab ∨ ∃ p : K τ Nat, c = p.map .w ∧ σ.prog p = some u) → ∃ e ∈ (x, v) :: L,
      KeyR (SI ω ({ σ with drawn := v :: σ.drawn }.put i v)) e.1 (c.map (Ref.put i v)) ∧ e.2 = u := fun c u g => by
    obtain ⟨e, he, k, ev⟩ := w.l2 c u g; exact ⟨e, List.mem_cons_of_mem _ he, k.map (put_w _ _) m, ev⟩
  refine ⟨(w.wf.mono (σ' := { σ with drawn := v :: σ.drawn }) rfl rfl rfl rfl subset_rfl).put hv,
    put_uq (fun _ h => h) w.uq _ _, congrArg (v :: ·) w.dr, ?_, fun u hu => ?_, fun e he => ?_, ?_, fun u hu => ?_,
    fun c hc => ⟨Finset.mem_insert_of_mem (w.pv c hc).1, fun d => (List.mem_cons.1 d).elim (fun e => hv (e ▸ (w.pv c hc).1)) (w.pv c hc).2⟩,
    List.forall_mem_cons.2 ⟨⟨.w v, by simpa [Ref.put] using Res.map (put_w i v) m _ _ g, rfl⟩, fun p hp =>
      have ⟨r, a, b⟩ := w.ft p hp; ⟨_, Res.map (put_w i v) m _ _ a, Res.map (put_w i v) m _ _ b⟩⟩⟩
  · exact (List.Perm.swap ..).nodup_iff.2 (List.nodup_cons.2 ⟨fun x => hv (w.ds _ x), w.nd⟩)
  · rcases List.mem_cons.1 ((List.Perm.swap ..).mem_iff.1 hu) with rfl | hu
    exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (w.ds u hu)
  · rcases List.mem_cons.1 he with rfl | he
    · simpa [Ref.put] using Res.map (put_w i v) m _ _ g
    · exact put_w i v e.2 ▸ Res.map (put_w i v) m _ _ (w.l1 e he)
  · rintro c u (g' | ⟨p, rfl, g'⟩)
    · obtain ⟨c0, rfl, g2 | ⟨g2, ⟨⟩⟩⟩ := put_mem g'
      · exact toHide _ _ (.inl g2)
      · obtain ⟨c1, k, s | ⟨_, _, _, _, _, ⟨⟩⟩⟩ := g.key
        cases w.uq _ _ _ s g2
        exact ⟨_, List.mem_cons_self, k.map (put_w _ _) m, rfl⟩
    · simpa only [put_pl] using toHide _ _ (.inr ⟨p, rfl, g'⟩)
  · refine ⟨Finset.mem_insert_of_mem (w.an u hu).1, fun d => (w.an u hu).2 ?_⟩
    rcases List.mem_cons.1 d with rfl | d
    exact absurd (w.an _ hu).1 hv; exact d
theorem IV.add {σ : St τ} (j : IV fs ω σ L ans) {x y r} (a : Res (SI ω σ) x r) (c : Res (SI ω σ) y r) :
    IV ((x, y) :: fs) ω σ L ans :=
  ⟨j.wf, j.uq, j.dr, j.nd, j.ds, j.l1, j.l2, j.an, j.pv, List.forall_mem_cons.2 ⟨⟨r, a, c⟩, j.ft⟩⟩
theorem IV.keep {σ : St τ} (i : IV fs ω σ L ans) (cl : Closed σ) : Keep L (nOf (ST ω σ)) fs := by
  have f := i.toHide.func cl; have q := i.toHide.uniq
  intro p hp
  obtain ⟨r, a, c⟩ := i.ft p hp
  refine ⟨k2 f q _ _ _ (a.mono (si_st _)) (c.mono (si_st _)), fun nw e he g => ?_⟩
  cases Res.func f _ _ _ (a.mono (si_st _)) ((n_w f).1 g)
  have key : ∀ c, SI ω σ c (.w e.2) → KeyR (SI ω σ) e.1 c := fun c s => by
    have : ∃ e' ∈ L, KeyR (SI ω σ) e'.1 c ∧ e'.2 = e.2 := by
      rcases s with s | ⟨t, vs, v, rfl, s, ⟨⟩⟩
      · exact i.l2 _ _ (.inl s)
      · cases hp : σ.prog (.call t vs) with
        | some v => simp [simT, hp] at s; exact i.l2 _ _ (.inr ⟨_, rfl, s ▸ hp⟩)
        | none =>
          simp [simT, hp, Gs] at s
          exact absurd (s.2 ▸ i.dr ▸ List.mem_map_of_mem he) (i.pv _ s.1).2
    obtain ⟨e', he', k, ev⟩ := this
    cases List.inj_on_of_nodup_map (i.dr ▸ (List.nodup_cons.1 i.nd).2) he' he ev; exact k
  obtain ⟨x, _⟩ := p; obtain ⟨y, v⟩ := e
  cases x with
  | w => exact (nw trivial).elim
  | atom j =>
    have k := key _ a
    cases y with
    | w => exact k
    | atom => cases k; rfl
    | h => obtain ⟨_, _, ⟨⟩⟩ := k
  | h t l =>
    simp only [Res] at a; obtain ⟨rs, a, s⟩ := a
    have k := key _ s
    cases y with
    | w => exact k
    | atom => cases k
    | h t' a' => obtain ⟨rs', k, ⟨⟩⟩ := k; exact ⟨rfl, k2s f q _ _ _ (a.mono (si_st σ)) (k.mono (si_st σ))⟩
theorem sf_play (hN : 0 < N) (p : Play τ) : ∀ (σ : St τ) L ans fs, IV fs ω σ L ans → Closed σ →
    Safe ω p L ans (nOf (ST ω σ)) fs → prg N true (ideal p σ) (Tω ω) ≤ 0 := by
  have dr : ∀ (x : Tm τ) (k : Nat → Play τ), (∀ v (σ : St τ) L ans fs, IV fs ω σ L ans → Closed σ →
      Safe ω (k v) L ans (nOf (ST ω σ)) fs → prg N true (ideal (k v) σ) (Tω ω) ≤ 0) → ∀ (σ : St τ) L ans fs,
      IV fs ω σ L ans → Closed σ → Safe ω (.dec x k) L ans (nOf (ST ω σ)) fs → prg N true (ideal (.dec x k) σ) (Tω ω) ≤ 0 := by
    intro x k ih σ L ans fs w cl ub
    rw [ideal]
    refine ue_ev le_rfl x w cl fun r σ' w' cl' ex _ g => ?_
    rw [← ex.2.2] at ub
    have f := w'.toHide.func cl'
    cases r with
    | w v => exact ih v σ' L ans _ (w'.add (y := .w v) g rfl) cl' (ub.1 v ((w'.add (y := .w v) g rfl).keep cl'))
    | s i =>
      have h2 := ub.2 fun o => by
        have := n_sec f (g.mono (si_st _)); revert o this
        cases nOf (ST ω σ') x <;> simp [Tm.IsW]
      refine le_trans (avg_mono (g := fun _ => 0) fun v hv => ?_) (avg_const hN 0).le
      simp only [St.draw, St.flag, prg]; split
      · exact le_rfl
      · rename_i o
        exact ue_settle le_rfl (fun σ2 w2 cl2 => ih v σ2 _ _ _ w2 cl2 (h2 v _ (w2.toHide.fix cl2) (w2.keep cl2))) _ _
          (w'.draw g (by simpa using o)) (by simp [St.put])
  induction p with
  | ret a => intro _ _ _ _ _ _ h; cases show a = false from h; exact le_rfl
  | ask t a k ih =>
    intro σ L ans fs w cl ub
    refine ue_look (σ := σ.see a) le_rfl (w.see a) cl (fun n hn => Finset.mem_union_right _ (by simpa using hn))
      fun v σ' w' cl' ex s => ih v σ' _ _ _ w' cl' ?_
    have e : nOf (ST ω σ') = nOf (ST ω σ) := ex.2.2
    rw [← e] at ub
    exact ub v (w'.toHide.fix cl') ((n_w (w'.toHide.func cl')).2 ⟨_, ress_w _ a, si_st _ _ _ s⟩)
  | shw x k ih =>
    intro σ L ans u w cl ub
    have e : ideal (.shw x k) σ = ideal (.dec x k) σ := by rw [ideal, ideal]; congr 1
    rw [e]; exact dr x k ih σ L ans u w cl ub
  | dec x k ih => exact dr x k ih
  | test x y k ih =>
    intro σ L ans fs w cl ub; rw [ideal]
    refine ue_ev le_rfl x w cl fun r σ' w' cl' ex _ g => ue_ev le_rfl y w' cl' fun r' σ2 w2 cl2 ex2 _ g2 => ?_
    rw [← (ex.trans ex2).2.2] at ub
    have f := w2.toHide.func cl2
    have g1 := (g.mono ex2.2.1).mono (si_st _); have g3 := g2.mono (si_st _)
    have : r = r' ↔ nOf (ST ω σ2) x = nOf (ST ω σ2) y :=
      ⟨fun e => k2 f w2.toHide.uniq _ _ _ g1 (e ▸ g3), fun e => Res.func f _ _ _ (k1 f _ _ _ e g1) g3⟩
    simp only [Safe] at ub
    by_cases e : r = r'
    · have w3 := w2.add (g.mono ex2.2.1) (e ▸ g2)
      rw [if_pos (this.1 e), @decide_eq_true _ (_) (this.1 e)] at ub
      rw [decide_eq_true e]; exact ih _ _ L ans _ (w3.see _) cl2 (ub (w3.keep cl2))
    · rw [if_neg (mt this.2 e), @decide_eq_false _ (_) (mt this.2 e)] at ub
      rw [decide_eq_false e]; exact ih _ _ L ans _ (w2.see _) cl2 (ub (w2.keep cl2))
end SafeSide
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat}
/-- a safe play never outputs true without a flag (Bad) -/
theorem safe_off (hN : 0 < N) (p : Play τ) (h : ∀ ω n, Fix ω [] [] n → Safe ω p [] [] n []) (ω) :
    prg N true (ideal p .init) (Tω ω) ≤ 0 := by
  have cl : Closed (τ := τ) .init := by simp [Closed, St.init]
  have i := iv_init (ω := ω)
  exact SafeSide.sf_play hN p _ _ _ _ ⟨i.wf, i.uq, i.dr, i.nd, i.ds, i.l1, i.l2, i.an, by simp [St.init], by simp⟩ cl
    (h ω _ (i.fix cl))
theorem safe_side (hN : 0 < N) (p : Play τ) (hb : Bounded N Q Z (ideal p .init) fun _ => none)
    (hc : Counted N Q (ideal p .init) fun _ => none) (h : ∀ ω n, Fix ω [] [] n → Safe ω p [] [] n []) :
    pr N true (ideal p .init) (fun _ => none) ≤ Q * Z / N ∧ pr N true (real p) (fun _ => none) ≤ 2 * Q * Z / N := by
  have z : Ex N ((ideal p .init).supp N) (fun ω => prg N true (ideal p .init) (Tω ω)) ≤ 0 :=
    (Ex_mono' hN _ fun ω _ => safe_off hN p h ω).trans (Ex_const hN _ 0).le
  have h1 := real_le hN true p hb hc _ (fun _ h => h)
  have h2 := pr_le_prg hN true _ _ hb hc
  have h3 := bad_le (Q := Q) (Z := Z) hN p
  rw [prg_eager hN true _ _ _ (by simp) fun c hc _ => hc] at h2
  change _ ≤ Ex N _ (fun ω => prg N true (ideal p .init) (Tω ω)) + _ at h2
  constructor <;> linarith
end Hide
