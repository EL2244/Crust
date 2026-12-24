import Ledger.SoundStepLemmas
/-! The generic theorem `sound`. -/
namespace Hide
open Function
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat} {b : Bool}

omit [DecidableEq τ] in
theorem Ext.trans {a b c : St τ} (h : Ext a b) (h' : Ext b c) : Ext a c := ⟨fun _ x => h'.1 (h.1 x), h.2.trans h'.2⟩
omit [DecidableEq τ] in
theorem Live.ext {a b : St τ} {r} (h : Live a r) (e : Ext a b) : Live b r := fun i hi => e.1 (h i hi)
mutual
theorem le_ev (hN : 0 < N) : ∀ (x : Tm τ) {σ : St τ} {G} (_ : WF σ G) (_ : Closed σ)
    {k : Ref → St τ → O τ} {kr : (Nat → Nat) → Nat → O τ} (_ : Dep σ.next kr)
    (_ : ∀ r σ' G', WF σ' G' → Closed σ' → Ext σ σ' → Live σ' r → Le N Q Z b σ' G' (k r σ') fun ω => kr ω (inst ω r)),
    Le N Q Z b σ G (evI x σ k) fun ω => evR x (kr ω)
  | .w n, σ, G, w, cl, k, kr, _, h => by
    simp only [evI, evR]; exact h (.w n) σ G w cl ⟨fun _ h => h, le_rfl⟩ (by rintro i ⟨⟩)
  | .atom i, σ, G, w, cl, k, kr, d, h => by
    simp only [evI, evR]; exact le_node hN w cl (c := .atom i) (by simp [K.args]) d h
  | .h t a, σ, G, w, cl, k, kr, d, h => by
    simp only [evI, evR]
    refine le_evs hN a w cl (kr := fun ω vs => .ask (.call t vs) (kr ω)) (fun ω m v hm => by simp only [d ω m v hm]) ?_
    intro rs σ' G' w' cl' ex lv
    exact le_node hN w' cl' (c := .call t rs) lv (fun ω m v hm => d ω m v (ex.2.trans hm))
      fun r σ2 G2 w2 cl2 ex2 => h r σ2 G2 w2 cl2 (ex.trans ex2)
theorem le_evs (hN : 0 < N) : ∀ (a : List (Tm τ)) {σ : St τ} {G} (_ : WF σ G) (_ : Closed σ)
    {k : List Ref → St τ → O τ} {kr : (Nat → Nat) → List Nat → O τ} (_ : Dep σ.next kr)
    (_ : ∀ rs σ' G', WF σ' G' → Closed σ' → Ext σ σ' → (∀ r ∈ rs, Live σ' r) →
      Le N Q Z b σ' G' (k rs σ') fun ω => kr ω (rs.map (inst ω))),
    Le N Q Z b σ G (evIs a σ k) fun ω => evRs a (kr ω)
  | [], σ, G, w, cl, k, kr, _, h => by
    simp only [evIs, evRs]; exact h [] σ G w cl ⟨fun _ h => h, le_rfl⟩ (by simp)
  | x :: a, σ, G, w, cl, k, kr, d, h => by
    simp only [evIs, evRs]
    refine le_ev hN x w cl (kr := fun ω v => evRs a fun vs => kr ω (v :: vs)) (fun ω m v hm => by simp only [d ω m v hm]) ?_
    intro r σ' G' w' cl' ex lv
    refine le_evs hN a w' cl' (kr := fun ω vs => kr ω (inst ω r :: vs))
      (fun ω m v hm => by simp only [d ω m v (ex.2.trans hm), inst_upd w' lv hm]) ?_
    intro rs σ2 G2 w2 cl2 ex2 lv2
    refine h (r :: rs) σ2 G2 w2 cl2 (ex.trans ex2) fun y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    exact lv.ext ex2; exact lv2 y hy
end

omit [DecidableEq τ] in
theorem put_inj {σ : St τ} {i v} (hv : v ∉ σ.seen) {r r'} (h : Ok σ r) (h' : Ok σ r') (e : r.put i v = r'.put i v) : r = r' := by
  unfold Ref.put at e
  split at e <;> split at e
  · simp [*]
  · subst e; exact absurd h' hv
  · subst e; exact absurd h hv
  · exact e
omit [DecidableEq τ] in
theorem WF.put {σ : St τ} {G} (w : WF σ G) {i v} (hv : v ∉ σ.seen) : WF (σ.put i v) G := by
  have lv : ∀ r, Live σ r → Live (σ.put i v) (r.put i v) := by
    intro r hr j hj; unfold Ref.put at hj; split at hj; cases hj
    subst hj; rename_i h; exact (List.mem_erase_of_ne (by rintro rfl; exact h rfl)).2 (hr j rfl)
  refine ⟨fun e he => ?_, fun c hc => ⟨(w.dom c hc).1, fun n hn => Finset.mem_insert_of_mem ((w.dom c hc).2 n hn)⟩,
    ?_, fun e he c hc => ?_, w.sn.erase _, fun j hj => w.lt j (List.mem_of_mem_erase hj)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    refine ⟨fun r hr => ?_, lv _ (w.ok x hx).2⟩
    simp only [K.args_map] at hr
    obtain ⟨r, hr2, rfl⟩ := List.mem_map.1 hr
    have o := (w.ok x hx).1 r hr2
    have := lv r o.live
    cases r with
    | w n => exact Finset.mem_insert_of_mem o
    | s j =>
      by_cases e : j = i
      · subst e; simp [Ref.put, Ok, St.put]
      · have e' : (Ref.s j).put i v = .s j := by simp [Ref.put, e]
        rw [e'] at this ⊢; exact this j rfl
  · have : (σ.put i v).tab.map (·.1) = (σ.tab.map (·.1)).map (K.map (Ref.put i v)) := by simp [St.put]
    rw [this]
    refine w.nd.map_on fun c hc c' hc' e => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc'
    exact K.map_inj _ _ (fun r hr r' hr' => put_inj hv ((w.ok x hx).1 r hr) ((w.ok y hy).1 r' hr')) e
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    by_contra hn
    refine hn (w.sep x hx c (K.map_inj (f := Ref.put i v) _ _
      (fun r hr r' hr' => put_inj hv ((w.ok x hx).1 r hr) (ok_w (w.dom c hn).2 r' hr')) ?_))
    rw [K.map_map]; exact hc.trans (K.map_congr _ fun n _ => by simp [Ref.put])
theorem tb_put (σ : St τ) (base ω i v) : tb (update ω i v) base σ.tab = tb ω base (σ.put i v).tab :=
  tb_congr (Ref.put i v) _ fun _ _ => ⟨fun _ _ => inst_put .., inst_put ..⟩

theorem le_note (hN : 0 < N) {σ : St τ} {G I R}
    (h : σ.seen.card + σ.sec.length ≤ Q → σ.next ≤ Z → Le N Q Z b σ G I R) : Le N Q Z b σ G (σ.note I) R := by
  simp only [Le, St.note, prc]; split
  · rename_i x; exact h x.1 x.2
  · refine add_nonneg (Phi_nonneg hN fun _ => pr_nonneg hN _ _ _) ?_
    unfold cst; positivity

theorem le_settle (hN : 0 < N) {k : St τ → O τ} {R : O τ}
    (h : ∀ σ' G', WF σ' G' → Closed σ' → Le N Q Z b σ' G' (k σ') fun _ => R) :
    ∀ (n : Nat) (σ : St τ) G, WF σ G → σ.tab.length ≤ n → Le N Q Z b σ G (settle n σ k) fun _ => R
  | 0, σ, G, w, hn => h σ G w fun e he => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)] at he; cases he
  | n + 1, σ, G, w, hn => by
    unfold settle
    cases hp : pick σ.tab with
    | none => exact h σ G w (pick_none _ hp)
    | some x =>
      obtain ⟨p, r, l⟩ := x
      obtain ⟨l1, l2, c, e, rfl, hc⟩ := pick_some _ hp
      obtain ⟨rfl, t, a, rfl⟩ := plain_some hc
      have hm : ((K.call t a).map Ref.w, r) ∈ σ.tab := by rw [e]; simp
      have ha : ∀ n ∈ a, n ∈ σ.seen := fun n hn => (w.ok _ hm).1 (.w n) (List.mem_map_of_mem hn)
      have sub : (l1 ++ l2).Sublist σ.tab := by rw [e]; simp
      have hk : ∀ x ∈ l1 ++ l2, x.1 ≠ (K.call t a).map .w := by
        have := w.nd; rw [e, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at this
        exact fun x hx y => this.1 (List.mem_map.2 ⟨x, hx, y⟩)
      have len : (l1 ++ l2).length ≤ n := by rw [e] at hn; simp at hn ⊢; omega
      have mv : ∀ ω, Good σ.seen σ.sec ω → tb ω (update (simT σ.prog G) (.call t a) (some (inst ω r))) (l1 ++ l2)
          = tb ω (simT σ.prog G) σ.tab := fun ω g => by
        rw [e, tb_app, tb_app, tb, inst_w, tb_upd]
        exact fun x hx y => hk x (by simp [hx]) (key_inj g (w.ok x (by simp [e, hx])).1 (w.ok _ hm).1 (by rw [y, inst_w]))
      cases r with
      | w v =>
        simp only [LeakSimulator.hear]
        have := le_settle hN h n { σ with tab := l1 ++ l2, prog := update σ.prog (.call t a) (some v) } G
          (w.add ha sub hk rfl rfl rfl simT_P) len
        refine this.trans (add_le_add (Phi_mono subset_rfl (fun _ => pr_nonneg hN _ _ _) fun ω g => le_of_eq ?_) le_rfl)
        simp only [simT_P]; rw [← mv ω g]; rfl
      | s i =>
        refine le_note hN fun hq hz => ?_
        have fr := w.sep _ hm (.call t a) rfl
        simp only [simT, Option.or_eq_none_iff] at fr
        simp only [LeakSimulator.H, fr.1, Le, prc, fr.2, St.flag]
        refine le_trans (reveal (Q := Q) (seen := σ.seen) hN ((w.ok _ hm).2 i rfl) (by omega) hz _ (fun _ => prc_le hN _ _)
          (fun ω => pr N b R (tb ω (update (simT σ.prog G) (.call t a) (some (ω i))) (l1 ++ l2)))
          (fun _ => pr_nonneg hN _ _ _) fun v hv => ?_)
          (add_le_add (Phi_mono subset_rfl (fun _ => pr_nonneg hN _ _ _) fun ω g => le_of_eq (by rw [← mv ω g]; rfl)) le_rfl)
        have w2 : WF { σ with tab := l1 ++ l2, pts := insert (.call t a) σ.pts } (update G (.call t a) (some v)) := w.add ha sub hk rfl rfl rfl (simT_G fr.1)
        have := le_settle hN h n _ _ (w2.put (i := i) hv) (by simpa [St.put] using len)
        simp only [update_self, ← simT_G fr.1, tb_put { σ with tab := l1 ++ l2, pts := insert (.call t a) σ.pts }]
        exact this

theorem le_draw (hN : 0 < N) {σ : St τ} {G} (w : WF σ G) {i} (hi : i ∈ σ.sec) {k : Nat → St τ → O τ} {R : Nat → O τ}
    (h : ∀ v σ' G', WF σ' G' → Closed σ' → Le N Q Z b σ' G' (k v σ') fun _ => R v) :
    Le N Q Z b σ G (σ.note <| .coin fun v => σ.draw i v (k v)) fun ω => R (ω i) := by
  refine le_note hN fun hq hz => ?_
  simp only [Le, prc, St.draw, St.flag]
  refine reveal (Q := Q) (seen := σ.seen) hN hi (by omega) hz _ (fun _ => prc_le hN _ _) _
    (fun _ => pr_nonneg hN _ _ _) fun v hv => ?_
  have := le_settle hN (h v) σ.tab.length _ _ ((w.mono (σ' := { σ with drawn := v :: σ.drawn }) rfl rfl rfl rfl subset_rfl).put (i := i) hv) (by simp [St.put])
  simp only [update_self, tb_put σ]
  exact this

theorem le_play (hN : 0 < N) (p : Play τ) : ∀ (σ : St τ) G, WF σ G → Closed σ →
    Le N Q Z b σ G (ideal p σ) fun _ => real p := by
  induction p with
  | ret a =>
    intro σ G w _
    refine le_note hN fun hq hz => ?_
    simp only [Le, prc, real, pr]; split
    · exact final hN hz _ _ w.sn hq
    · exact add_nonneg (Phi_nonneg hN fun _ => le_rfl) (by unfold cst; positivity)
  | ask t a k ih =>
    intro σ G w cl
    exact Le.see hN a (le_look (σ := σ.see a) hN (w.see a) cl (fun n hn => Finset.mem_union_right _ (by simpa using hn))
      (kr := fun _ v => real (k v)) fun v G' w' => ih v _ G' w' cl)
  | shw x k ih =>
    intro σ G w cl
    rw [ideal, real]
    refine le_ev hN x w cl (kr := fun _ v => real (k v)) (fun _ _ _ _ => rfl) fun r σ' G' w' cl' _ lv => ?_
    cases r with
    | w v => exact ih v σ' G' w' cl'
    | s i => exact le_draw hN w' (lv i rfl) (k := fun v => ideal (k v)) (R := fun v => real (k v)) fun v => ih v
  | dec x k ih =>
    intro σ G w cl
    rw [ideal, real]
    refine le_ev hN x w cl (kr := fun _ v => real (k v)) (fun _ _ _ _ => rfl) fun r σ' G' w' cl' _ lv => ?_
    cases r with
    | w v => exact ih v σ' G' w' cl'
    | s i => exact le_draw hN w' (lv i rfl) (k := fun v => ideal (k v)) (R := fun v => real (k v)) fun v => ih v
  | test x y k ih =>
    intro σ G w cl
    refine le_ev hN x w cl (kr := fun _ u => evR y fun v => real (k (u = v))) (fun _ _ _ _ => rfl) fun r σ' G' w' cl' _ lv => ?_
    refine le_ev hN y w' cl' (kr := fun ω v => real (k (inst ω r = v)))
      (fun ω m v hm => by simp only [inst_upd w' lv hm]) fun r' σ2 G2 w2 cl2 ex lv2 => ?_
    apply Le.see hN ([r, r'].filterMap Ref.word)
    have ok := ok_see (σ := σ2) (l := [r, r']) (by simp [lv.ext ex, lv2])
    refine (ih _ _ G2 (w2.see _) cl2).congr hN fun ω g => ?_
    have : (inst ω r = inst ω r') ↔ r = r' := ⟨inst_inj g (ok r (by simp)) (ok r' (by simp)), fun e => e ▸ rfl⟩
    simp only [this]

/-- Any play; no premise on the honest code. -/
theorem sound (hN : 0 < N) (p : Play τ) (hb : Bounded N Q Z (ideal p .init) fun _ => none) :
    |pr N true (real p) (fun _ => none) - pr N true (ideal p .init) (fun _ => none)| ≤ Q * Z / N := by
  have key : ∀ b, pr N b (ideal p .init) (fun _ => none) ≤ pr N b (real p) (fun _ => none) + Q * Z / N := fun b => by
    have := le_play (Q := Q) (Z := Z) (b := b) hN p .init (fun _ => none)
      ⟨by simp [St.init], by simp [St.init, simT], by simp [St.init], by simp [St.init], by simp [St.init], by simp [St.init]⟩
      (by simp [Closed, St.init])
    rw [Le, prc_eq _ _ hb] at this
    have e : simT (τ := τ) (fun _ => none) (fun _ => none) = fun _ => none := rfl
    simpa [Phi, St.init, Ex, Good, tb, cst, e, mul_comm] using this
  have h1 := key true; have h2 := key false
  have h3 := pr_add hN (real p) (fun _ => none); have h4 := pr_add hN (ideal p .init) (fun _ => none)
  rw [abs_le]; constructor <;> linarith
end Hide
