import Ledger.HidingPotential
/-! Step lemmas for `sound`. -/
namespace Hide
open Function
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat} {b : Bool}

def Ok (σ : St τ) : Ref → Prop | .w n => n ∈ σ.seen | .s i => i ∈ σ.sec
def Live (σ : St τ) (r : Ref) : Prop := ∀ i, r = .s i → i ∈ σ.sec
structure WF (σ : St τ) (G : Table τ) : Prop where
  ok : ∀ e ∈ σ.tab, (∀ r ∈ e.1.args, Ok σ r) ∧ Live σ e.2
  dom : ∀ c, simT σ.prog G c ≠ none → (∃ t a, c = .call t a) ∧ ∀ n ∈ c.args, n ∈ σ.seen
  nd : (σ.tab.map (·.1)).Nodup
  sep : ∀ e ∈ σ.tab, ∀ c : K τ Nat, e.1 = c.map .w → simT σ.prog G c = none
  sn : σ.sec.Nodup
  lt : ∀ i ∈ σ.sec, i < σ.next
def Closed (σ : St τ) : Prop := ∀ e ∈ σ.tab, e.1.plain = none
def Le (N Q Z : Nat) (b : Bool) (σ : St τ) (G : Table τ) (I : O τ) (R : (Nat → Nat) → O τ) : Prop :=
  prc N Q Z b I G ≤ Phi N σ.seen σ.sec (fun ω => pr N b (R ω) (tb ω (simT σ.prog G) σ.tab))
    + cst N Q Z σ.next σ.sec.length

omit [DecidableEq τ] in
theorem inst_inj {σ : St τ} {ω} (g : Good σ.seen σ.sec ω) {r r'} (h : Ok σ r) (h' : Ok σ r')
    (e : inst ω r = inst ω r') : r = r' := by
  cases r <;> cases r' <;> simp only [inst, Ok] at *
  · rw [e]
  · exact absurd (e ▸ h) (g.1 _ h')
  · exact absurd (e ▸ h') (g.1 _ h)
  · rw [g.2 _ h _ h' e]
omit [DecidableEq τ] in
theorem key_inj {σ : St τ} {ω} (g : Good σ.seen σ.sec ω) {c c' : K τ Ref} (h : ∀ r ∈ c.args, Ok σ r)
    (h' : ∀ r ∈ c'.args, Ok σ r) (e : c.map (inst ω) = c'.map (inst ω)) : c = c' :=
  K.map_inj c c' (fun x hx y hy => inst_inj g (h x hx) (h' y hy)) e
omit [DecidableEq τ] in
theorem ok_w {σ : St τ} {p : K τ Nat} (h : ∀ n ∈ p.args, n ∈ σ.seen) : ∀ r ∈ (p.map Ref.w).args, Ok σ r := by
  intro r hr; rw [K.args_map] at hr; obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hr; exact h n hn
omit [DecidableEq τ] in
theorem Ok.see {σ : St τ} {r} (l) (h : Ok σ r) : Ok (σ.see l) r := by
  cases r; exact Finset.mem_union_left _ h; exact h
omit [DecidableEq τ] in
theorem WF.see {σ : St τ} {G} (h : WF σ G) (l) : WF (σ.see l) G :=
  ⟨fun e he => ⟨fun r hr => ((h.ok e he).1 r hr).see l, (h.ok e he).2⟩,
   fun c hc => ⟨(h.dom c hc).1, fun n hn => Finset.mem_union_left _ ((h.dom c hc).2 n hn)⟩, h.nd, h.sep, h.sn, h.lt⟩
omit [DecidableEq τ] in
theorem ok_see {σ : St τ} {l : List Ref} (h : ∀ r ∈ l, Live σ r) : ∀ r ∈ l, Ok (σ.see (l.filterMap Ref.word)) r := by
  intro r hr; cases r with
  | s i => exact h _ hr i rfl
  | w n => exact Finset.mem_union_right _ (by simp; exact ⟨_, hr, rfl⟩)
theorem Le.see (hN : 0 < N) {σ : St τ} {G I R} (l) (h : Le N Q Z b (σ.see l) G I R) : Le N Q Z b σ G I R :=
  h.trans (add_le_add (Phi_mono Finset.subset_union_left (fun _ => pr_nonneg hN _ _ _) fun _ _ => le_rfl) le_rfl)
theorem Le.congr (hN : 0 < N) {σ : St τ} {G I R R'} (h : Le N Q Z b σ G I R)
    (e : ∀ ω, Good σ.seen σ.sec ω → pr N b (R ω) (tb ω (simT σ.prog G) σ.tab) = pr N b (R' ω) (tb ω (simT σ.prog G) σ.tab)) :
    Le N Q Z b σ G I R' :=
  h.trans (add_le_add (Phi_mono subset_rfl (fun _ => pr_nonneg hN _ _ _) fun ω g => (e ω g).le) le_rfl)

theorem simT_G {prog G : Table τ} {c v} (h : prog c = none) :
    simT prog (update G c (some v)) = update (simT prog G) c (some v) := by
  funext x; by_cases e : x = c
  · subst e; simp [simT, h]
  · simp [simT, update_of_ne e]
theorem simT_P {prog G : Table τ} {c v} : simT (update prog c (some v)) G = update (simT prog G) c (some v) := by
  funext x; by_cases e : x = c
  · subst e; simp [simT]
  · simp [simT, update_of_ne e]

/-- Adding a plain point that is no key keeps the invariant. -/
theorem WF.add {σ σ' : St τ} {G G'} (h : WF σ G) {t a v} (ha : ∀ n ∈ a, n ∈ σ.seen)
    (sub : σ'.tab.Sublist σ.tab) (hk : ∀ e ∈ σ'.tab, e.1 ≠ (K.call t a).map .w)
    (e1 : σ'.sec = σ.sec) (e2 : σ'.seen = σ.seen) (e3 : σ'.next = σ.next)
    (e : simT σ'.prog G' = update (simT σ.prog G) (.call t a) (some v)) : WF σ' G' := by
  refine ⟨fun e he => ?_, fun c hc => ?_, h.nd.sublist (sub.map _), fun x hx c hc => ?_, e1 ▸ h.sn, by rw [e1, e3]; exact h.lt⟩
  · have := h.ok e (sub.subset he)
    refine ⟨fun r hr => ?_, fun i hi => e1 ▸ this.2 i hi⟩
    have := this.1 r hr
    cases r <;> simp only [Ok, e1, e2] at * <;> exact this
  · rw [e] at hc; rw [e2]
    by_cases e : c = .call t a
    · subst e; exact ⟨⟨_, _, rfl⟩, ha⟩
    · rw [update_of_ne e] at hc; exact h.dom c hc
  · rw [e, update_of_ne, h.sep x (sub.subset hx) c hc]
    rintro rfl; exact hk x hx hc

theorem le_H (hN : 0 < N) {σ : St τ} {G} (w : WF σ G) (cl : Closed σ) {t a} (ha : ∀ n ∈ a, n ∈ σ.seen)
    {k : Nat → O τ} {kr : (Nat → Nat) → Nat → O τ}
    (h : ∀ v G', WF σ G' → Le N Q Z b σ G' (k v) fun ω => kr ω v) :
    Le N Q Z b σ G (LeakSimulator.H σ.prog (.call t a) k) fun ω => .ask (.call t a) (kr ω) := by
  have hk : ∀ e ∈ σ.tab, e.1 ≠ (K.call t a).map .w := fun e he x => by
    have := cl e he; rw [x, plain_call] at this; cases this
  have nk : ∀ ω, Good σ.seen σ.sec ω → ∀ e ∈ σ.tab, e.1.map (inst ω) ≠ .call t a := fun ω g e he x =>
    hk e he (key_inj g (w.ok e he).1 (ok_w (p := .call t a) ha) (by rw [x, inst_w]))
  cases hp : σ.prog (.call t a) with
  | some v =>
    simp only [LeakSimulator.H, hp]
    exact (h v G w).congr hN fun ω g => by simp only [pr, tb_not _ (nk ω g), simT, hp, Option.some_or]
  | none =>
    simp only [LeakSimulator.H, hp]
    cases hg : G (.call t a) with
    | some v =>
      have := (h v G w).congr (R' := fun ω => .ask (.call t a) (kr ω)) hN fun ω g => by
        simp only [pr, tb_not _ (nk ω g), simT, hp, hg, Option.none_or]
      simpa only [Le, prc, hg] using this
    | none =>
      simp only [Le, prc, hg]
      refine le_trans (avg_mono fun v _ => h v _ (w.add ha (.refl _) hk rfl rfl rfl (simT_G hp))) ?_
      rw [avg_add, avg_const hN, ← Phi_avg hN]
      refine add_le_add (Phi_mono subset_rfl (fun _ => pr_nonneg hN _ _ _) fun ω g => le_of_eq ?_) le_rfl
      have : tb ω (simT σ.prog G) σ.tab (.call t a) = none := by rw [tb_not _ (nk ω g)]; simp [simT, hp, hg]
      simp only [pr, this, simT_G hp, tb_upd _ (nk ω g)]

omit [DecidableEq τ] in
theorem WF.mono {σ σ' : St τ} {G} (h : WF σ G) (e1 : σ'.tab = σ.tab) (e2 : σ'.sec = σ.sec) (e3 : σ'.next = σ.next)
    (e4 : σ'.prog = σ.prog) (s : σ.seen ⊆ σ'.seen) : WF σ' G := by
  refine ⟨fun e he => ⟨fun r hr => ?_, fun i hi => e2 ▸ (h.ok e (e1 ▸ he)).2 i hi⟩, fun c hc =>
    ⟨(h.dom c (e4 ▸ hc)).1, fun n hn => s ((h.dom c (e4 ▸ hc)).2 n hn)⟩, e1 ▸ h.nd, by rw [e1, e4]; exact h.sep,
    e2 ▸ h.sn, by rw [e2, e3]; exact h.lt⟩
  have := (h.ok e (e1 ▸ he)).1 r hr
  cases r; exact s this; simpa only [Ok, e2] using this
theorem WF.got {σ : St τ} {G} (h : WF σ G) (p v) : WF (σ.got p v) G := h.mono rfl rfl rfl rfl (Finset.subset_insert _ _)
theorem le_look (hN : 0 < N) {σ : St τ} {G} (w : WF σ G) (cl : Closed σ) {t a} (ha : ∀ n ∈ a, n ∈ σ.seen)
    {k : Nat → St τ → O τ} {kr : (Nat → Nat) → Nat → O τ}
    (h : ∀ v G', WF (σ.got (.call t a) v) G' → Le N Q Z b (σ.got (.call t a) v) G' (k v (σ.got (.call t a) v)) fun ω => kr ω v) :
    Le N Q Z b σ G (σ.look (.call t a) k) fun ω => .ask (.call t a) (kr ω) :=
  le_H hN w cl ha fun v G' w' => (h v G' (w'.got _ _)).trans
    (add_le_add (Phi_mono (Finset.subset_insert _ _) (fun _ => pr_nonneg hN _ _ _) fun _ _ => le_rfl) le_rfl)

def Dep {α} (n : Nat) (f : (Nat → Nat) → α) : Prop := ∀ ω m v, n ≤ m → f (update ω m v) = f ω
def Ext (σ σ' : St τ) : Prop := σ.sec ⊆ σ'.sec ∧ σ.next ≤ σ'.next
omit [DecidableEq τ] in
theorem inst_upd {σ : St τ} {G} (w : WF σ G) {r} (h : Live σ r) {m} (hm : σ.next ≤ m) (ω v) :
    inst (update ω m v) r = inst ω r := by
  cases r with
  | w => rfl
  | s i => have := w.lt i (h i rfl); simp only [inst]; rw [update_of_ne (by omega)]
omit [DecidableEq τ] in
theorem Ok.live {σ : St τ} {r} (h : Ok σ r) : Live σ r := by rintro i rfl; exact h

theorem le_node (hN : 0 < N) {σ : St τ} {G} (w : WF σ G) (cl : Closed σ) {c : K τ Ref} (hc : ∀ r ∈ c.args, Live σ r)
    {k : Ref → St τ → O τ} {kr : (Nat → Nat) → Nat → O τ} (d : Dep σ.next kr)
    (h : ∀ r σ' G', WF σ' G' → Closed σ' → Ext σ σ' → Live σ' r → Le N Q Z b σ' G' (k r σ') fun ω => kr ω (inst ω r)) :
    Le N Q Z b σ G (node c σ k) fun ω => .ask (c.map (inst ω)) (kr ω) := by
  apply Le.see hN (c.args.filterMap Ref.word)
  have w1 := w.see (c.args.filterMap Ref.word)
  have ok := ok_see hc
  have ex : Ext σ (σ.see (c.args.filterMap Ref.word)) := ⟨fun _ h => h, le_rfl⟩
  have cl1 : Closed (σ.see (c.args.filterMap Ref.word)) := cl
  have d1 : Dep (σ.see (c.args.filterMap Ref.word)).next kr := d
  unfold node
  generalize σ.see (c.args.filterMap Ref.word) = ρ at *
  cases hp : c.plain with
  | some p =>
    obtain ⟨rfl, t, a, rfl⟩ := plain_some hp
    simp only [inst_w]
    refine le_look hN w1 cl1 (fun n hn => ok (.w n) (List.mem_map_of_mem hn)) fun v G' w' => ?_
    exact h (.w v) _ G' w' cl1 ex (by rintro i ⟨⟩)
  | none =>
    cases hl : ρ.tab.lookup c with
    | some r =>
      simp only [hl]
      have hm : (c, r) ∈ ρ.tab := by
        obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.1 hl; rw [e]; simp
      refine (h r ρ G w1 cl1 ex (w1.ok _ hm).2).congr hN fun ω g => ?_
      simp only [pr, tb_look _ (fun e he x => key_inj g (w1.ok e he).1 ok x) hl]
    | none =>
      simp only [hl]
      have hk : ∀ e ∈ ρ.tab, e.1 ≠ c := fun e he x => by
        have := List.lookup_eq_none_iff.1 hl e he; simp [x] at this
      have np : ∀ p : K τ Nat, c = p.map .w → simT ρ.prog G p = none := fun p x => by
        by_contra hn
        obtain ⟨⟨t, a, rfl⟩, _⟩ := w1.dom p hn
        rw [x, plain_call] at hp; cases hp
      have up : ∀ r, Ok ρ r → Ok { ρ with tab := (c, .s ρ.next) :: ρ.tab, sec := ρ.next :: ρ.sec, next := ρ.next + 1 } r := by
        intro r hr; cases r; exact hr; exact List.mem_cons_of_mem _ hr
      have nn : ρ.next ∉ ρ.sec := fun x => lt_irrefl _ (w1.lt _ x)
      have w2 : WF { ρ with tab := (c, .s ρ.next) :: ρ.tab, sec := ρ.next :: ρ.sec, next := ρ.next + 1 } G := by
        refine ⟨fun e he => ?_, w1.dom, ?_, fun e he => ?_, List.nodup_cons.2 ⟨nn, w1.sn⟩, fun i hi => ?_⟩
        · rcases List.mem_cons.1 he with rfl | he
          · exact ⟨fun r hr => up r (ok r hr), by rintro i ⟨⟩; simp⟩
          · exact ⟨fun r hr => up r ((w1.ok e he).1 r hr), fun i hi => List.mem_cons_of_mem _ ((w1.ok e he).2 i hi)⟩
        · refine List.nodup_cons.2 ⟨fun x => ?_, w1.nd⟩
          obtain ⟨e, he, x⟩ := List.mem_map.1 x; exact hk e he x
        · rcases List.mem_cons.1 he with rfl | he
          · exact np
          · exact w1.sep e he
        · rcases List.mem_cons.1 hi with rfl | hi
          · simp
          · have := w1.lt i hi; simp only; omega
      have := h (.s ρ.next) _ G w2 (fun e he => by
          rcases List.mem_cons.1 he with rfl | he; exact hp; exact cl1 e he)
        ⟨fun i hi => List.mem_cons_of_mem _ (ex.1 hi), Nat.le_succ_of_le ex.2⟩ (by rintro i ⟨⟩; simp)
      refine this.trans (add_le_add ?_ (le_of_eq (by simp only [cst, List.length_cons]; congr 3; omega)))
      have step : Phi N ρ.seen ρ.sec (fun ω => avg N fun v => pr N b (kr ω v)
            (update (tb ω (simT ρ.prog G) ρ.tab) (c.map (inst ω)) (some v))) ≤
          Phi N ρ.seen ρ.sec (fun ω => pr N b (.ask (c.map (inst ω)) (kr ω)) (tb ω (simT ρ.prog G) ρ.tab)) := by
        refine Phi_mono subset_rfl (fun _ => pr_nonneg hN _ _ _) fun ω g => le_of_eq ?_
        have : tb ω (simT ρ.prog G) ρ.tab (c.map (inst ω)) = none := by
          rw [tb_not _ fun e he x => hk e he (key_inj g (w1.ok e he).1 ok x)]
          by_contra hn
          exact hn (np _ (key_inj g ok (ok_w (w1.dom _ hn).2) (by rw [inst_w])))
        simp only [pr, this]
      refine le_trans ?_ step
      rw [Phi_avg hN]
      simp only [Phi, Ex]
      refine avg_mono fun v _ => Ex_mono _ fun ω => ?_
      split
      · rename_i g
        have u : ∀ i ∈ ρ.sec, update ω ρ.next v i = ω i := fun i hi => update_of_ne (by rintro rfl; exact nn hi) _ _
        have g' : Good ρ.seen ρ.sec ω := ⟨fun i hi => u i hi ▸ g.1 i (List.mem_cons_of_mem _ hi),
          fun i hi j hj x => g.2 i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) (by rw [u i hi, u j hj, x])⟩
        simp only [g', ite_true, tb, inst, update_self, d1 ω _ v le_rfl]
        rw [K.map_congr c fun r hr => inst_upd w1 (ok r hr).live le_rfl ω v,
          tb_congr (ω := ω) id ρ.tab fun e he => ⟨fun r hr => inst_upd w1 ((w1.ok e he).1 r hr).live le_rfl ω v,
            inst_upd w1 (w1.ok e he).2 le_rfl ω v⟩]
        have : (ρ.tab.map fun e => (e.1.map id, id e.2)) = ρ.tab := by
          conv_rhs => rw [← List.map_id ρ.tab]
          exact List.map_congr_left fun e _ => by rw [show e.1.map id = e.1 from K.map_id' _]; rfl
        rw [this]
      · split; exact pr_nonneg hN _ _ _; exact le_rfl
end Hide
