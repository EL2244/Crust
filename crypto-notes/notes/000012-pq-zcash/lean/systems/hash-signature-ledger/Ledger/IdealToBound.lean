import Ledger.LeakNormalForm
/-! From the ideal game off Bad to UB; one side and two sides. -/
namespace Hide
open Function
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat} {ω : K τ Nat → Nat} {b : Bool} {L : List (Tm τ × Nat)} {ans : List Nat} {u : ℚ}

def Step (tab : List (K τ Ref × Ref)) (base : Table τ) : Rel τ := fun c r =>
  (c, r) ∈ tab ∨ ∃ t vs v, c = (K.call t vs).map .w ∧ base (.call t vs) = some v ∧ r = .w v
def Gs (ω : K τ Nat → Nat) (σ : St τ) : Table τ := fun c => if c ∈ σ.pts then some (ω c) else none
def Tω (ω : K τ Nat → Nat) : Table τ := fun c => some (ω c)
def SI (ω : K τ Nat → Nat) (σ : St τ) : Rel τ := Step σ.tab (simT σ.prog (Gs ω σ))
def ST (ω : K τ Nat → Nat) (σ : St τ) : Rel τ := Step σ.tab (simT σ.prog (Tω ω))
structure IV (ω : K τ Nat → Nat) (σ : St τ) (L : List (Tm τ × Nat)) (ans : List Nat) : Prop where
  wf : WF σ (Gs ω σ)
  uq : ∀ c c' i, (c, Ref.s i) ∈ σ.tab → (c', Ref.s i) ∈ σ.tab → c = c'
  dr : σ.drawn = L.map (·.2)
  nd : (0 :: σ.drawn).Nodup
  ds : ∀ v ∈ 0 :: σ.drawn, v ∈ σ.seen
  l1 : ∀ e ∈ L, Res (SI ω σ) e.1 (.w e.2)
  l2 : ∀ c v, ((c, Ref.w v) ∈ σ.tab ∨ ∃ p : K τ Nat, c = p.map .w ∧ σ.prog p = some v) → ∃ e ∈ L, KeyR (SI ω σ) e.1 c ∧ e.2 = v
  an : ∀ v ∈ ans, v ∈ σ.seen ∧ (v ∈ σ.drawn → ∃ p, σ.prog p = some v)
theorem si_st (σ : St τ) : ∀ c r, SI ω σ c r → ST ω σ c r := fun c r h => h.imp_right fun ⟨t, vs, v, a, g, e⟩ =>
  ⟨t, vs, v, a, by
    simp only [simT, Gs, Tω] at g ⊢
    cases hp : σ.prog (.call t vs) <;> simp [hp] at g ⊢
    exact g.2; exact g, e⟩
omit [DecidableEq τ] in
theorem w_inj {p p' : K τ Nat} (h : p.map Ref.w = p'.map Ref.w) : p = p' := K.map_inj _ _ (fun _ _ _ _ e => by cases e; rfl) h
theorem IV.func {σ : St τ} (i : IV ω σ L ans) (cl : Closed σ) : Func (ST ω σ) := by
  rintro c r r' (g | ⟨t, vs, v, rfl, g, rfl⟩) (g' | ⟨t', vs', v', e, g', rfl⟩)
  · exact congrArg Prod.snd (List.inj_on_of_nodup_map i.wf.nd g g' rfl)
  · exact absurd e (cl.ne _ _ _ g)
  · exact absurd rfl (cl.ne _ _ _ g')
  · rw [w_inj e, g'] at g; cases g; rfl
theorem IV.uniq {σ : St τ} (i : IV ω σ L ans) : Uniq (ST ω σ) := by
  rintro c c' j (g | ⟨_, _, _, _, _, ⟨⟩⟩) (g' | ⟨_, _, _, _, _, ⟨⟩⟩); exact i.uq _ _ _ g g'
theorem IV.fix {σ : St τ} (i : IV ω σ L ans) (cl : Closed σ) : Fix ω L ans (nOf (ST ω σ)) := by
  have f := i.func cl; have q := i.uniq
  have same : ∀ {t a rs y}, Ress (ST ω σ) a rs → KeyR (SI ω σ) y (.call t rs) → Same (nOf (ST ω σ)) (.h t a) y := by
    intro t a rs y g k
    cases y with
    | w => exact k
    | atom => cases k
    | h t' a' => obtain ⟨rs', k, ⟨⟩⟩ := k; exact ⟨rfl, k2s f q _ _ _ g (k.mono (si_st σ))⟩
  have opened : ∀ {t a} {vs : List Nat}, Ress (ST ω σ) a (vs.map .w) → Opened (nOf (ST ω σ)) (.h t a) := by
    intro t a vs g x hx
    have := k2s f q _ _ _ g (ress_w _ vs); rw [map_n_w] at this
    obtain ⟨v, _, e⟩ := List.mem_map.1 (this ▸ List.mem_map_of_mem (f := nOf (ST ω σ)) hx)
    rw [← e]; trivial
  refine ⟨fun _ => rfl, fun e he x s => (n_w f).2 ?_, fun j h => ?_, fun t a vs h e => (n_w f).2 ?_,
    fun t a h o => n_h _ fun v g => ?_, i.dr ▸ i.nd, fun e he h => ?_⟩
  · have := (i.l1 e he).mono (si_st σ)
    obtain ⟨y, v⟩ := e
    cases x <;> cases y <;> simp only [Same] at s
    · exact s ▸ this
    · simp only [Res] at this ⊢; obtain ⟨rs, g1, g2⟩ := this; exact ⟨rs, k1s f _ _ _ s.2.symm g1, s.1 ▸ g2⟩
  · rcases n_cases (ST ω σ) (.atom j) with ⟨v, a⟩ | ⟨_, ⟨⟩, a⟩ | ⟨_, _, ⟨⟩, _⟩
    · rcases (n_w f).1 a with g | ⟨_, _, _, ⟨⟩, _⟩
      obtain ⟨⟨y, _⟩, he, k, _⟩ := i.l2 _ _ (.inl g)
      refine absurd ?_ (h _ he)
      cases y with
      | w => exact k
      | atom => cases k; rfl
      | h => obtain ⟨_, _, ⟨⟩⟩ := k
    · exact a
  · have g := k1s f _ _ _ ((map_n_w _ vs).trans e.symm) (ress_w _ vs)
    refine ⟨_, g, .inr ⟨t, vs, _, rfl, ?_, rfl⟩⟩
    cases hp : σ.prog (.call t vs) with
    | none => simp [simT, hp, Tω]
    | some v => obtain ⟨e, he, k, _⟩ := i.l2 _ v (.inr ⟨_, rfl, hp⟩); exact absurd (same g k) (h e he)
  · obtain ⟨rs, g1, g | ⟨_, vs, _, ⟨⟩, _⟩⟩ := (n_w f).1 g
    · obtain ⟨e, he, k, _⟩ := i.l2 _ v (.inl g); exact h e he (same g1 k)
    · exact o (opened g1)
  · obtain ⟨p, hp⟩ := (i.an _ h).2 (i.dr ▸ List.mem_map_of_mem he)
    obtain ⟨e', he', k, ev⟩ := i.l2 _ _ (.inr ⟨p, rfl, hp⟩)
    cases List.inj_on_of_nodup_map (i.dr ▸ (List.nodup_cons.1 i.nd).2) he' he ev
    obtain ⟨⟨t, a, rfl⟩, _⟩ := i.wf.dom p (by simp [simT, hp])
    obtain ⟨y, _⟩ := e
    cases y with
    | w => exact k.elim
    | atom => cases k
    | h t' a' => obtain ⟨rs', k, ⟨⟩⟩ := k; exact opened (k.mono (si_st σ))

/-- a step without a draw -/
theorem IV.step {σ σ' : St τ} (i : IV ω σ L ans) {f : Ref → Ref} (hf : ∀ n, f (.w n) = .w n) (w : WF σ' (Gs ω σ'))
    (uq : ∀ c c' i, (c, Ref.s i) ∈ σ'.tab → (c', Ref.s i) ∈ σ'.tab → c = c') (d : σ'.drawn = σ.drawn) (s : σ.seen ⊆ σ'.seen)
    (h : ∀ c r, SI ω σ c r → SI ω σ' (c.map f) (f r)) (pg : ∀ p v, σ.prog p = some v → σ'.prog p = some v)
    (l2 : ∀ c v, ((c, Ref.w v) ∈ σ'.tab ∨ ∃ p : K τ Nat, c = p.map .w ∧ σ'.prog p = some v) →
      ∃ c0, c = c0.map f ∧ ((c0, Ref.w v) ∈ σ.tab ∨ ∃ p : K τ Nat, c0 = p.map .w ∧ σ.prog p = some v)) : IV ω σ' L ans :=
  ⟨w, uq, d ▸ i.dr, d ▸ i.nd, fun v hv => s (i.ds v (d ▸ hv)), fun e he => hf e.2 ▸ Res.map hf h _ _ (i.l1 e he),
    fun c v g => by
      obtain ⟨c0, rfl, g2⟩ := l2 c v g; obtain ⟨e, he, k, ev⟩ := i.l2 c0 v g2; exact ⟨e, he, k.map hf h, ev⟩,
    fun v hv => ⟨s (i.an v hv).1, fun g => ((i.an v hv).2 (d ▸ g)).imp fun p => pg p v⟩⟩
theorem IV.see {σ : St τ} (i : IV ω σ L ans) (l) : IV ω (σ.see l) L ans :=
  i.step (f := fun x => x) (fun _ => rfl) (i.wf.see l) i.uq rfl Finset.subset_union_left (idm fun _ _ h => h) (fun _ _ h => h)
    fun c _ g => ⟨c, (K.map_id' c).symm, g⟩
def ExtInv (ω : K τ Nat → Nat) (σ σ' : St τ) : Prop :=
  Ext σ σ' ∧ (∀ c r, SI ω σ c r → SI ω σ' c r) ∧ nOf (ST ω σ') = nOf (ST ω σ)
theorem ExtInv.trans {a b c : St τ} (h : ExtInv ω a b) (h' : ExtInv ω b c) : ExtInv ω a c :=
  ⟨h.1.trans h'.1, fun _ _ x => h'.2.1 _ _ (h.2.1 _ _ x), h'.2.2.trans h.2.2⟩
theorem ExtInv.rfl {a : St τ} : ExtInv ω a a := ⟨⟨fun _ h => h, le_rfl⟩, fun _ _ h => h, _root_.rfl⟩
theorem gs_ins {σ σ' : St τ} {p} (h : σ'.pts = insert p σ.pts) : Gs ω σ' = update (Gs ω σ) p (some (ω p)) := by
  funext c; by_cases e : c = p
  · subst e; simp [Gs, h]
  · simp [Gs, h, e]
theorem upd_keep {T : Table τ} {p c v u} (h : T p = none ∨ T p = some u) (g : T c = some v) : update T p (some u) c = some v := by
  by_cases e : c = p
  · subst e; rw [g] at h; simp at h; simp [h]
  · rw [update_of_ne e, g]

theorem ue_look (hu : 0 ≤ u) {σ : St τ} (i : IV ω σ L ans) (cl : Closed σ) {t a} (ha : ∀ n ∈ a, n ∈ σ.seen)
    {k : Nat → St τ → O τ} (h : ∀ v σ', IV ω σ' L (v :: ans) → Closed σ' → ExtInv ω σ σ' → SI ω σ' ((K.call t a).map .w) (.w v) →
      prg N b (k v σ') (Tω ω) ≤ u) : prg N b (σ.look (.call t a) k) (Tω ω) ≤ u := by
  have key : ∀ v, simT σ.prog (Gs ω (σ.got (.call t a) v)) = update (simT σ.prog (Gs ω σ)) (.call t a) (some v) →
      (simT σ.prog (Gs ω σ) (.call t a) = none ∨ simT σ.prog (Gs ω σ) (.call t a) = some v) →
      (v ∈ σ.drawn → ∃ p, σ.prog p = some v) → prg N b (k v (σ.got (.call t a) v)) (Tω ω) ≤ u := fun v e o d => by
    have m : ∀ c r, SI ω σ c r → SI ω (σ.got (.call t a) v) c r := fun c r h => h.imp_right fun ⟨t', vs, v', x, g, y⟩ =>
      ⟨t', vs, v', x, (congrFun e _).trans (upd_keep o g), y⟩
    have j := i.step (σ' := σ.got (.call t a) v) (f := fun x => x) (fun _ => rfl)
      ((i.wf.add ha (.refl _) (cl.ne t a) rfl rfl rfl e).got _ _) i.uq rfl (Finset.subset_insert _ _) (idm m) (fun _ _ h => h)
      fun c _ g => ⟨c, (K.map_id' c).symm, g⟩
    refine h v _ ⟨j.wf, j.uq, j.dr, j.nd, j.ds, j.l1, j.l2, fun x hx => ?_⟩ cl ⟨⟨fun _ h => h, le_rfl⟩, m, rfl⟩
      (.inr ⟨t, a, v, rfl, (congrFun e _).trans (update_self ..), rfl⟩)
    rcases List.mem_cons.1 hx with rfl | hx
    exact ⟨Finset.mem_insert_self _ _, d⟩; exact j.an x hx
  unfold St.look LeakSimulator.H
  cases hp : σ.prog (.call t a) with
  | some v =>
    simp only [St.flag, prg]; rw [if_neg (by simp)]
    have s : simT σ.prog (Gs ω σ) (.call t a) = some v := by simp [simT, hp]
    refine key v ?_ (.inr s) fun _ => ⟨_, hp⟩
    rw [← s, update_eq_self]; congr 1; funext c; simp [Gs, St.got, hp]
  | none =>
    simp only [St.flag, prg, Tω]; split
    · exact hu
    · rename_i x
      refine key _ (by rw [gs_ins (σ := σ) (p := .call t a) (by simp [St.got, hp]), simT_G hp]) ?_ fun d => absurd (by simp [d]) x
      simp only [simT, hp, Gs, Option.none_or]; split <;> simp
theorem IV.drop {σ : St τ} {v} (j : IV ω σ L (v :: ans)) : IV ω σ L ans :=
  ⟨j.wf, j.uq, j.dr, j.nd, j.ds, j.l1, j.l2, fun x hx => j.an x (List.mem_cons_of_mem _ hx)⟩
theorem ue_node (hu : 0 ≤ u) {σ : St τ} (w : IV ω σ L ans) (cl : Closed σ) {c : K τ Ref} (hc : ∀ r ∈ c.args, Live σ r)
    {k : Ref → St τ → O τ} (h : ∀ r σ', IV ω σ' L ans → Closed σ' → ExtInv ω σ σ' → Live σ' r → SI ω σ' c r →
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
      refine h (.s ρ.next) _ (w1.step (f := fun x => x) (fun _ => rfl) (w1.wf.new ok hp hl) ?_ rfl subset_rfl (idm (m _))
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
theorem ue_ev (hu : 0 ≤ u) : ∀ (x : Tm τ) {σ : St τ} (_ : IV ω σ L ans) (_ : Closed σ) {k : Ref → St τ → O τ}
    (_ : ∀ r σ', IV ω σ' L ans → Closed σ' → ExtInv ω σ σ' → Live σ' r → Res (SI ω σ') x r → prg N b (k r σ') (Tω ω) ≤ u),
    prg N b (evI x σ k) (Tω ω) ≤ u
  | .w n, σ, w, cl, k, h => by simp only [evI]; exact h (.w n) σ w cl .rfl (by rintro i ⟨⟩) rfl
  | .atom i, σ, w, cl, k, h => by simp only [evI]; exact ue_node hu w cl (c := .atom i) (by simp [K.args]) h
  | .h t a, σ, w, cl, k, h => by
    simp only [evI]
    exact ue_evs hu a w cl fun rs σ' w' cl' ex lv g => ue_node hu w' cl' (c := .call t rs) lv
      fun r σ2 w2 cl2 ex2 l2 s => h r σ2 w2 cl2 (ex.trans ex2) l2 ⟨rs, g.mono ex2.2.1, s⟩
theorem ue_evs (hu : 0 ≤ u) : ∀ (a : List (Tm τ)) {σ : St τ} (_ : IV ω σ L ans) (_ : Closed σ) {k : List Ref → St τ → O τ}
    (_ : ∀ rs σ', IV ω σ' L ans → Closed σ' → ExtInv ω σ σ' → (∀ r ∈ rs, Live σ' r) → Ress (SI ω σ') a rs →
      prg N b (k rs σ') (Tω ω) ≤ u), prg N b (evIs a σ k) (Tω ω) ≤ u
  | [], σ, w, cl, k, h => by simp only [evIs]; exact h [] σ w cl .rfl (by simp) rfl
  | x :: a, σ, w, cl, k, h => by
    simp only [evIs]
    refine ue_ev hu x w cl fun r σ' w' cl' ex lv g => ue_evs hu a w' cl' fun rs σ2 w2 cl2 ex2 lv2 g2 =>
      h (r :: rs) σ2 w2 cl2 (ex.trans ex2) (fun y hy => ?_) ⟨r, rs, rfl, g.mono ex2.2.1, g2⟩
    rcases List.mem_cons.1 hy with rfl | hy
    exact lv.ext ex2.1; exact lv2 y hy
end
theorem put_w (i v n) : Ref.put i v (.w n) = .w n := by simp [Ref.put]
omit [DecidableEq τ] in
theorem put_pl (i v) (p : K τ Nat) : (p.map Ref.w).map (Ref.put i v) = p.map .w := by
  rw [K.map_map]; exact K.map_congr _ fun n _ => put_w ..
omit [DecidableEq τ] in
theorem put_mem {l : List (K τ Ref × Ref)} {i v c r} (h : (c, r) ∈ l.map fun e => (e.1.map (Ref.put i v), e.2.put i v)) :
    ∃ c0, c = c0.map (Ref.put i v) ∧ ((c0, r) ∈ l ∨ (c0, .s i) ∈ l ∧ r = .w v) := by
  obtain ⟨⟨c0, r0⟩, he, ⟨⟩⟩ := List.mem_map.1 h
  refine ⟨c0, rfl, ?_⟩
  by_cases e : r0 = .s i
  · subst e; exact .inr ⟨he, by simp [Ref.put]⟩
  · exact .inl (by simpa [Ref.put, e] using he)
omit [DecidableEq τ] in
theorem put_uq {l l' : List (K τ Ref × Ref)} (s : l' ⊆ l) (uq : ∀ c c' i, (c, Ref.s i) ∈ l → (c', Ref.s i) ∈ l → c = c') (i v) :
    ∀ c c' j, (c, Ref.s j) ∈ l'.map (fun e => (e.1.map (Ref.put i v), e.2.put i v)) →
      (c', Ref.s j) ∈ l'.map (fun e => (e.1.map (Ref.put i v), e.2.put i v)) → c = c' := by
  intro c c' j g g'
  obtain ⟨c0, rfl, g | ⟨_, ⟨⟩⟩⟩ := put_mem g
  obtain ⟨c1, rfl, g' | ⟨_, ⟨⟩⟩⟩ := put_mem g'
  rw [uq _ _ _ (s g) (s g')]
theorem ue_settle (hu : 0 ≤ u) {k : St τ → O τ} (h : ∀ σ', IV ω σ' L ans → Closed σ' → prg N b (k σ') (Tω ω) ≤ u) :
    ∀ (n : Nat) (σ : St τ), IV ω σ L ans → σ.tab.length ≤ n → prg N b (settle n σ k) (Tω ω) ≤ u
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
            (fun _ _ _ g g' => w.uq _ _ _ (sub.subset g) (sub.subset g')) rfl subset_rfl (idm ?_)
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
            (put_uq sub.subset w.uq _ _) rfl (Finset.subset_insert _ _) ?_ (fun _ _ g => g) ?_) (by simp [St.put]; omega)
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
theorem IV.draw {σ : St τ} (w : IV ω σ L ans) {x i v} (g : Res (SI ω σ) x (.s i)) (hv : v ∉ σ.seen) :
    IV ω ({ σ with drawn := v :: σ.drawn }.put i v) ((x, v) :: L) ans := by
  have m : ∀ c r, SI ω σ c r → SI ω ({ σ with drawn := v :: σ.drawn }.put i v) (c.map (Ref.put i v)) (r.put i v) := by
    rintro c r (g | ⟨t', vs, v', rfl, g, rfl⟩)
    · exact .inl (List.mem_map.2 ⟨_, g, rfl⟩)
    · exact .inr ⟨t', vs, v', put_pl .., g, put_w ..⟩
  have old : ∀ c u, ((c, Ref.w u) ∈ σ.tab ∨ ∃ p : K τ Nat, c = p.map .w ∧ σ.prog p = some u) → ∃ e ∈ (x, v) :: L,
      KeyR (SI ω ({ σ with drawn := v :: σ.drawn }.put i v)) e.1 (c.map (Ref.put i v)) ∧ e.2 = u := fun c u g => by
    obtain ⟨e, he, k, ev⟩ := w.l2 c u g; exact ⟨e, List.mem_cons_of_mem _ he, k.map (put_w _ _) m, ev⟩
  refine ⟨(w.wf.mono (σ' := { σ with drawn := v :: σ.drawn }) rfl rfl rfl rfl subset_rfl).put hv,
    put_uq (fun _ h => h) w.uq _ _, congrArg (v :: ·) w.dr, ?_, fun u hu => ?_, fun e he => ?_, ?_, fun u hu => ?_⟩
  · exact (List.Perm.swap ..).nodup_iff.2 (List.nodup_cons.2 ⟨fun x => hv (w.ds _ x), w.nd⟩)
  · rcases List.mem_cons.1 ((List.Perm.swap ..).mem_iff.1 hu) with rfl | hu
    exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (w.ds u hu)
  · rcases List.mem_cons.1 he with rfl | he
    · simpa [Ref.put] using Res.map (put_w i v) m _ _ g
    · exact put_w i v e.2 ▸ Res.map (put_w i v) m _ _ (w.l1 e he)
  · rintro c u (g' | ⟨p, rfl, g'⟩)
    · obtain ⟨c0, rfl, g2 | ⟨g2, ⟨⟩⟩⟩ := put_mem g'
      · exact old _ _ (.inl g2)
      · obtain ⟨c1, k, s | ⟨_, _, _, _, _, ⟨⟩⟩⟩ := g.key
        cases w.uq _ _ _ s g2
        exact ⟨_, List.mem_cons_self, k.map (put_w _ _) m, rfl⟩
    · simpa only [put_pl] using old _ _ (.inr ⟨p, rfl, g'⟩)
  · refine ⟨Finset.mem_insert_of_mem (w.an u hu).1, fun d => (w.an u hu).2 ?_⟩
    rcases List.mem_cons.1 d with rfl | d
    exact absurd (w.an _ hu).1 hv; exact d
omit [DecidableEq τ] in
theorem UB.nonneg (hN : 0 < N) (p : Play τ) : ∀ {L ans n u}, UB N ω b p L ans n u → 0 ≤ u := by
  have a : ∀ {x : Tm τ} {u : ℚ} {A : (Nat → ℚ) → Nat → Prop}, (∀ v, x = .w v → 0 ≤ u) →
      (¬ x.IsW → ∃ f : Nat → ℚ, avg N f ≤ u ∧ ∀ v < N, 0 ≤ f v ∧ A f v) → 0 ≤ u := fun {x u A} h h' => by
    by_cases g : x.IsW
    · cases x; exact h _ rfl; exact g.elim; exact g.elim
    · obtain ⟨f, h1, h2⟩ := h' g
      exact le_trans ((avg_const hN 0).ge.trans (avg_mono fun v hv => (h2 v hv).1)) h1
  induction p with
  | ret a => intro _ _ _ _ h; refine le_trans ?_ h; split <;> simp
  | ask => exact fun h => h.1
  | test x y k ih => exact fun h => ih _ h
  | shw x k ih => exact fun h => a (fun v e => ih v (h.1 v e)) h.2
  | dec x k ih => exact fun h => a (fun v e => ih v (h.1 v e)) h.2
theorem ue_play (hN : 0 < N) (p : Play τ) : ∀ (σ : St τ) L ans u, IV ω σ L ans → Closed σ →
    UB N ω b p L ans (nOf (ST ω σ)) u → prg N b (ideal p σ) (Tω ω) ≤ u := by
  have dr : ∀ (x : Tm τ) (k : Nat → Play τ), (∀ v (σ : St τ) L ans u, IV ω σ L ans → Closed σ →
      UB N ω b (k v) L ans (nOf (ST ω σ)) u → prg N b (ideal (k v) σ) (Tω ω) ≤ u) → ∀ (σ : St τ) L ans u, IV ω σ L ans → Closed σ →
      UB N ω b (.dec x k) L ans (nOf (ST ω σ)) u → prg N b (ideal (.dec x k) σ) (Tω ω) ≤ u := by
    intro x k ih σ L ans u w cl ub
    rw [ideal]
    refine ue_ev (ub.nonneg hN) x w cl fun r σ' w' cl' ex _ g => ?_
    rw [← ex.2.2] at ub
    have f := w'.func cl'
    cases r with
    | w v => exact ih v σ' L ans u w' cl' (ub.1 v ((n_w f).2 (g.mono (si_st _))))
    | s i =>
      obtain ⟨F, h1, h2⟩ := ub.2 fun o => by
        have := n_sec f (g.mono (si_st _)); revert o this
        cases nOf (ST ω σ') x <;> simp [Tm.IsW]
      refine le_trans (avg_mono fun v hv => ?_) h1
      simp only [St.draw, St.flag, prg]; split
      · exact (h2 v hv).1
      · rename_i o
        exact ue_settle (h2 v hv).1 (fun σ2 w2 cl2 => ih v σ2 _ _ _ w2 cl2 ((h2 v hv).2 _ (w2.fix cl2))) _ _
          (w'.draw g (by simpa using o)) (by simp [St.put])
  induction p with
  | ret a => exact fun _ _ _ _ _ _ h => h
  | ask t a k ih =>
    intro σ L ans u w cl ub
    refine ue_look (σ := σ.see a) ub.1 (w.see a) cl (fun n hn => Finset.mem_union_right _ (by simpa using hn))
      fun v σ' w' cl' ex s => ih v σ' _ _ u w' cl' ?_
    have e : nOf (ST ω σ') = nOf (ST ω σ) := ex.2.2
    rw [← e] at ub
    exact ub.2 v (w'.fix cl') ((n_w (w'.func cl')).2 ⟨_, ress_w _ a, si_st _ _ _ s⟩)
  | shw x k ih =>
    intro σ L ans u w cl ub
    have e : ideal (.shw x k) σ = ideal (.dec x k) σ := by rw [ideal, ideal]; congr 1
    rw [e]; exact dr x k ih σ L ans u w cl ub
  | dec x k ih => exact dr x k ih
  | test x y k ih =>
    intro σ L ans u w cl ub; rw [ideal]
    refine ue_ev (ub.nonneg hN) x w cl fun r σ' w' cl' ex _ g => ue_ev (ub.nonneg hN) y w' cl' fun r' σ2 w2 cl2 ex2 _ g2 =>
      ih _ _ L ans u (w2.see _) cl2 ?_
    rw [← (ex.trans ex2).2.2] at ub
    have f := w2.func cl2
    have g1 := (g.mono ex2.2.1).mono (si_st _); have g3 := g2.mono (si_st _)
    have : r = r' ↔ nOf (ST ω σ2) x = nOf (ST ω σ2) y :=
      ⟨fun e => k2 f w2.uniq _ _ _ g1 (e ▸ g3), fun e => Res.func f _ _ _ (k1 f _ _ _ e g1) g3⟩
    rw [decide_eq_decide.2 this]; exact ub

theorem iv_init : IV ω .init [] [] :=
  ⟨wf_init, by simp [St.init], rfl, by simp [St.init], by simp [St.init], by simp, by simp [St.init], by simp⟩
theorem Ex_mono' {ι} [DecidableEq ι] (hN : 0 < N) (s : List ι) : ∀ {f g : (ι → Nat) → ℚ},
    (∀ ω, (∀ c, ω c < N) → f ω ≤ g ω) → Ex N s f ≤ Ex N s g := by
  induction s with
  | nil => exact fun h => h _ fun _ => hN
  | cons x s ih =>
    refine fun h => avg_mono fun v hv => ih fun ω o => h _ fun c => ?_
    by_cases e : c = x
    · subst e; simpa
    · rw [update_of_ne e]; exact o c
theorem Ex_add {ι} [DecidableEq ι] (s : List ι) : ∀ (f g : (ι → Nat) → ℚ), Ex N s (fun ω => f ω + g ω) = Ex N s f + Ex N s g := by
  induction s with
  | nil => intros; rfl
  | cons x s ih => intro f g; simp only [Ex, ih, avg_add]
theorem real_le (hN : 0 < N) (b) (p : Play τ) (hb : Bounded N Q Z (ideal p .init) fun _ => none)
    (hc : Counted N Q (ideal p .init) fun _ => none) (s) (hs : (ideal p .init).supp N ⊆ s) :
    pr N b (real p) (fun _ => none) ≤ Ex N s (fun ω => prg N b (ideal p .init) (Tω ω)) + 2 * Q * Z / N := by
  have h1 := abs_le.1 (sound hN p hb)
  have h2 := pr_le_prg hN b _ _ hb hc
  have h3 := bad_le (Q := Q) (Z := Z) hN p
  have h4 := pr_add hN (real p) (fun _ => none); have h5 := pr_add hN (ideal p .init) (fun _ => none)
  rw [prg_eager hN b _ _ s (by simp) fun c hc _ => hs hc] at h2
  have e : (2 * Q * Z / N : ℚ) = Q * Z / N + Q * Z / N := by ring
  change _ ≤ Ex N s (fun ω => prg N b (ideal p .init) (Tω ω)) + _ at h2
  cases b <;> linarith [h1.1, h1.2]
theorem one_side (hN : 0 < N) (p : Play τ) (hb : Bounded N Q Z (ideal p .init) fun _ => none)
    (hc : Counted N Q (ideal p .init) fun _ => none) (u : ℚ)
    (h : ∀ ω, (∀ c, ω c < N) → ∀ n, Fix ω [] [] n → UB N ω b p [] [] n u) :
    pr N b (real p) (fun _ => none) ≤ u + 2 * Q * Z / N := by
  have cl : Closed (τ := τ) .init := by simp [Closed, St.init]
  refine (real_le hN b p hb hc _ (fun _ h => h)).trans (add_le_add ((Ex_mono' hN _ fun ω o => ?_).trans (Ex_const hN _ u).le) le_rfl)
  exact ue_play hN p _ _ _ _ iv_init cl (h ω o _ (iv_init.fix cl))
theorem two_sides {Z0 Z1} (hN : 0 < N) (p0 p1 : Play τ)
    (b0 : Bounded N Q Z0 (ideal p0 .init) fun _ => none) (c0 : Counted N Q (ideal p0 .init) fun _ => none)
    (b1 : Bounded N Q Z1 (ideal p1 .init) fun _ => none) (c1 : Counted N Q (ideal p1 .init) fun _ => none)
    (h : ∀ ω, (∀ c, ω c < N) → ∃ u0 u1, (∀ n, Fix ω [] [] n → UB N ω true p0 [] [] n u0 ∧ UB N ω false p1 [] [] n u1) ∧
      u0 + u1 ≤ 1) :
    pr N true (real p0) (fun _ => none) - pr N true (real p1) (fun _ => none) ≤ 2 * Q * (Z0 + Z1) / N := by
  have cl : Closed (τ := τ) .init := by simp [Closed, St.init]
  have h0 := real_le hN true p0 b0 c0 ((ideal p0 .init).supp N ++ (ideal p1 .init).supp N) (List.subset_append_left _ _)
  have h1 := real_le hN false p1 b1 c1 ((ideal p0 .init).supp N ++ (ideal p1 .init).supp N) (List.subset_append_right _ _)
  have h2 := pr_add hN (real p1) (fun _ => none)
  have h3 := (Ex_add _ _ _).ge.trans ((Ex_mono' (g := fun _ => 1) hN ((ideal p0 .init).supp N ++ (ideal p1 .init).supp N)
    (f := fun ω => prg N true (ideal p0 .init) (Tω ω) + prg N false (ideal p1 .init) (Tω ω)) fun ω o => by
      obtain ⟨u0, u1, g, s⟩ := h ω o
      have := g _ (iv_init.fix cl)
      exact le_trans (add_le_add (ue_play hN p0 _ _ _ _ iv_init cl this.1) (ue_play hN p1 _ _ _ _ iv_init cl this.2)) s).trans
    (Ex_const hN _ 1).le)
  have e : (2 * Q * (Z0 + Z1) / N : ℚ) = 2 * Q * Z0 / N + 2 * Q * Z1 / N := by ring
  linarith
end Hide
