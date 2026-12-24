import LightWallet.Credit
namespace LightWalletModel
variable (P : Prim)
def words (a : W) (e : Nat) : Act → List W
  | .spend x => [x.nf a e] | .out k g bl v => [CM k (pad g bl) v, pad g bl]
/-- block roots differ at or below a nonzero root of each (roots opened under each anchor) -/
def Off (A B : Anc) : Prop := ∃ b b1 b2, b ≤ b1 ∧ b ≤ b2 ∧ A.lv.getD b1 [] ≠ [] ∧ B.lv.getD b2 [] ≠ [] ∧
  A.lv.getD b [] ≠ B.lv.getD b []
/-- plan r is barred at test t of bundle q: it shares an input with q's line or is dead -/
inductive Dead (p : Par) (y : Keys) (t : Test) (q : Bun) : Req → Prop
  | share {r w} : q.D ≠ (build P y r).D → w ∈ (build P y r).ins →
      Desc P y (fun ev => ev.ok P y p t ∧ (ev.b P y).D ≠ (build P y r).D) q w → Dead p y t q r
  | shareId {r d} : q.D ≠ (build P y r).D → d ∈ r.ids → d ∈ q.ids → Dead p y t q r
  | rival {r ev w} : Safe P p y t q true ev → (ev.b P y).D ≠ (build P y r).D →
      w ∈ (build P y r).ins → w ∈ (ev.b P y).ins → Dead p y t q r
  | rivalId {r ev d} : Safe P p y t q true ev → (ev.b P y).D ≠ (build P y r).D →
      d ∈ r.ids → d ∈ (ev.b P y).ids → Dead p y t q r
  | place {r e k g bl v} {b u a o : Nat} {x : Note} : t.lent = false → (build P y r).acts[a]? = some (y.avk, Act.spend x) →
      (build P y r).acts[o]? = some (y.avk, Act.out k g bl v) → ((t.anc p).lv.getD b [])[u]? = some (x.nf y.avk e) →
      (∀ z : Nat, z + a = u + o → ((t.anc p).lv.getD b [])[z]? ≠ some (CM k (pad g bl) v)) → Dead p y t q r
  | absent {r a} {x : Note} : t.lent = false → r.emax + 1 < (t.anc p).hist.length → (a, Act.spend x) ∈ (build P y r).acts →
      (∀ e, p.lo r ≤ e → e ≤ r.emax + 1 → x.nf a e ∉ (t.anc p).hist.getD e []) → Dead p y t q r
  | off {r As} : p.ancs r = some As → (∀ A ∈ As, t.lent = false ∧ Off A (t.anc p)) → Dead p y t q r
structure Env (p : Par) (t : Test) (C : Chain) (i : Nat) (f : Form) : Prop where
  link : Link p t C i
  depth : t.bel = true → Depth p t C i
structure Led (p : Par) (y : Keys) (Pr : Req → Prop) (C : Chain) : Prop where
  valid : Valid p C
  auth : Auth P y Pr C
  lo : ∀ r j f, Mined C j f → Twin (build P y r) f.b → p.lo r ≤ j / p.E
  ancs : ∀ r As j f, p.ancs r = some As → Mined C j f → Twin (build P y r) f.b → ∃ A ∈ As, ∃ l, A = ancAt p C l
theorem twin_eq {y Pr C j f r} (hA : Auth P y Pr C) (hm : Mined C j f)
    (t : (build P y r).D = f.b.D) : f.b = build P y r := by
  obtain ⟨r', _, hb⟩ := pressed P hA hm (g := f.b.last) (by simp [Bun.grps]) (by rw [← (BD_inj t).1]; rfl)
  rw [hb] at t ⊢; exact (build_eq P t).symm
theorem word_filed {p C V j f a z} (hV : Valid p C) (hm : Mined C j f) (hm' : Mined V j f) (hz : (a, z) ∈ f.b.acts) :
    j / p.E ≤ f.e + 1 ∧ ∃ w ∈ words a (j / p.E) z, w ∈ Tf p V (j / p.E) := by
  obtain ⟨_, h2, h3⟩ := hV.life j f hm
  have hE : 0 < p.E := by rcases Nat.eq_zero_or_pos p.E with h | h; · simp [h] at h3
                          · exact h
  have a1 : f.e ≤ j / p.E := (Nat.le_div_iff_mul_le hE).2 h2
  have a2 : j / p.E < f.e + 2 := (Nat.div_lt_iff_lt_mul hE).2 h3
  refine ⟨by omega, if j / p.E = f.e then (z.pair a f.e).1 else (z.pair a f.e).2, ?_, ?_⟩
  · by_cases c : j / p.E = f.e
    · cases z <;> simp [c, words, Act.pair]
    · have : j / p.E = f.e + 1 := by omega
      cases z <;> simp [this, words, Act.pair]
  · refine List.mem_flatMap.2 ⟨j % p.E, List.mem_range.2 (Nat.mod_lt _ hE), ?_⟩
    rw [Nat.div_add_mod']
    exact List.mem_flatMap.2 ⟨f, hm', List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, hz, rfl⟩, rfl⟩⟩
theorem hist_get {p C l e} (he : e < (ancAt p C l).hist.length) : (ancAt p C l).hist.getD e [] = Tf p C e := by
  simp [ancAt] at he; simp [ancAt, List.getD, he]
theorem lv_get {p C l b w} (hb : w ∈ (ancAt p C l).lv.getD b []) : (ancAt p C l).lv.getD b [] = (blk C b).leaves ∧
    (ancAt p C l).has w := by
  by_cases c : b < l <;> simp [ancAt, List.getD, c] at hb ⊢
  exact ⟨_, List.mem_map.2 ⟨b, List.mem_range.2 c, rfl⟩, hb⟩
theorem leaf_at {C j f} (hm : Mined C j f) : ∃ n : Nat, ∀ (a : Nat) (z : W × Act), f.b.acts[a]? = some z →
    (blk C j).leaves[n + a]? = some (z.2.pair z.1 f.e).1 := by
  obtain ⟨fs, gs, e⟩ := List.append_of_mem hm
  refine ⟨(fs.flatMap Form.leaves).length, fun a z hz => ?_⟩
  have ha := (List.getElem?_eq_some_iff.1 hz).1
  simp only [Blk.leaves, e, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Form.leaves, List.append_assoc,
    List.getElem?_append_left (by simpa [Form.pairs] using ha)]
  simp [Form.pairs, hz]
theorem nf_leaf {p C b j f a e} {x : Note} (hV : Valid p C) (hm : Mined C j f) (hx : x.cm a ∈ f.b.ins)
    (hl : x.nf a e ∈ (blk C b).leaves) : b = j ∧ e = f.e := by
  rcases List.mem_append.1 hl with h1 | h1
  · obtain ⟨f1, m1, h2⟩ := List.mem_flatMap.1 h1
    have h3 := (List.mem_append.1 h2).resolve_right (by simp [Note.nf, Bun.feeCm, CM])
    simp only [Form.pairs, List.map_map, List.mem_map] at h3
    obtain ⟨⟨a', u⟩, hu, h3⟩ := h3
    cases u with
    | out => simp [Act.pair, Note.nf, CM] at h3
    | spend x' =>
      have hin := ins_mem.2 ⟨a', x', hu, rfl⟩
      obtain ⟨_, _, l1⟩ := in_leaf hV m1 hin
      obtain ⟨_, _, l2⟩ := in_leaf hV hm hx
      simp [Act.pair, Note.nf] at h3
      obtain ⟨rfl, h4, h5, h6, h7⟩ := h3
      unfold Note.cm at *; rw [h4, h5, h6] at l1 hin
      rw [(hV.leaf1 _ _ _ _ _ _ _ l1 l2).2] at hin
      obtain ⟨rfl, rfl⟩ := hV.once _ _ _ _ m1 hm _ (.inl ⟨hin, hx⟩)
      exact ⟨rfl, h7.symm⟩
  · simp [Note.nf, CM] at h1
/-- if C mines a form of q that comes from test t, no twin of a plan barred at t is ever on C -/
theorem dead_sound {p y Pr C i t f r} (L : Led P p y Pr C) (hm : Mined C i f) (E : Env p t C i f)
    (hd : Dead P p y t f.b r) : ∀ j f', Mined C j f' → ¬ Twin (build P y r) f'.b := by
  obtain ⟨hV, hA, hL, hO⟩ := L
  have safe : ∀ {ev}, Safe P p y t f.b true ev → _ := fun hs =>
    safe_mined P hV hA hm E.link E.depth hs
  induction hd with
  | share hne hw hd =>
    intro j f' hm' tw
    obtain ⟨j2, f2, _, hm2, hw2, hc⟩ := desc_spent P hV hA hm E.depth (fun _ h => h.1) hd
    obtain ⟨_, rfl⟩ := hV.once _ _ _ _ hm' hm2 _ (.inl ⟨tw.ins ▸ hw, hw2⟩)
    rcases hc with rfl | ⟨ev, ho, hr⟩
    · exact hne tw.2.symm
    · exact ho.2 (hr.1.2.trans tw.2.symm)
  | shareId hne h1 h2 =>
    intro j f' hm' tw
    have := twin_ids P hA hm' tw.2
    obtain ⟨_, rfl⟩ := hV.once _ _ _ _ hm' hm _ (.inr ⟨by rw [this]; exact h1, h2⟩)
    exact hne tw.2.symm
  | rival hs hne h1 h2 =>
    intro j f' hm' tw
    obtain ⟨j2, f2, _, hm2, hr⟩ := safe hs
    obtain ⟨_, rfl⟩ := hV.once _ _ _ _ hm' hm2 _ (.inl ⟨tw.ins ▸ h1, hr.1.ins ▸ h2⟩)
    exact hne (hr.1.2.trans tw.2.symm)
  | @rivalId ev d hs hne h1 h2 =>
    intro j f' hm' tw
    obtain ⟨j2, f2, _, hm2, hr⟩ := safe hs
    have e1 := twin_ids P hA hm' tw.2
    have e2 : f2.b.ids = (ev.b P y).ids := by
      rcases hr.2.2.2 with h | ⟨r2, φ, _, rfl, _⟩
      · rw [h]
      · exact twin_ids P hA hm2 hr.1.2
    obtain ⟨_, rfl⟩ := hV.once _ _ _ _ hm' hm2 d (.inr ⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩)
    exact hne (hr.1.2.trans tw.2.symm)
  | @place e k g bl v b u a o x hl h1 h2 h3 h4 =>
    intro j f' hm' tw
    obtain ⟨l, _, e0⟩ := E.link hl
    rw [e0] at h3 h4
    have e1 := (lv_get (List.mem_of_getElem? h3)).1
    rw [e1] at h3 h4
    rw [tw.acts] at h1 h2
    obtain ⟨rfl, rfl⟩ := nf_leaf hV hm' (ins_mem.2 ⟨_, _, List.mem_of_getElem? h1, rfl⟩) (List.mem_of_getElem? h3)
    obtain ⟨n, hn⟩ := leaf_at hm'
    have : u = n + a := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h3).1 (hV.nodup _)).1 (h3.trans (hn a _ h1).symm)
    exact h4 (n + o) (by omega) (hn o _ h2)
  | absent hl hx hz hw =>
    intro j f' hm' tw
    have he : f'.b.emax = r.emax := (BD_inj tw.2).2.2.2.symm
    obtain ⟨h1, w, h2, h3⟩ := word_filed hV hm' hm' (tw.acts ▸ hz)
    have := (hV.life j f' hm').1
    obtain ⟨l, _, e⟩ := E.link hl
    rw [e] at hx hw
    cases List.mem_singleton.1 h2
    exact hw _ (hL _ _ _ hm' tw) (by omega) (by rwa [hist_get (by omega)])
  | off ha hb =>
    intro j f' hm' tw
    obtain ⟨A, hA', l', e'⟩ := hO _ _ _ _ ha hm' tw
    obtain ⟨hl, b, b1, b2, h1, h2, h3, h4, h5⟩ := hb _ hA'
    obtain ⟨l, _, e⟩ := E.link hl
    rw [e] at h4 h5; rw [e'] at h3 h5
    have c1 : b1 < l' := Classical.byContradiction fun c => by simp [ancAt, List.getD, c] at h3
    have c2 : b2 < l := Classical.byContradiction fun c => by simp [ancAt, List.getD, c] at h4
    simp [ancAt, List.getD, show b < l by omega, show b < l' by omega] at h5
/-- lying tip: t.V is arbitrary, no depth premise; Link is needed only if this is no loan -/
theorem barred_unmined {p y Pr C i t f r j f'} (L : Led P p y Pr C) (hm : Mined C i f)
    (hB : t.bel = false) (hL : Link p t C i) (hd : Dead P p y t f.b r) (hm' : Mined C j f') :
    f'.b ≠ build P y r := fun e =>
  dead_sound P L hm ⟨hL, by simp [hB]⟩ hd j f' hm' (e ▸ ⟨rfl, rfl⟩)
/-- a press has one effect -/
theorem one_effect {p C i j f f'} (hV : Valid p C) (h1 : Mined C i f) (h2 : Mined C j f') (e : f.b.D = f'.b.D) :
    i = j ∧ f = f' := by
  have := hV.psi _ _ _ _ h1 h2 _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) _
    (List.mem_append_right _ (List.mem_singleton.2 rfl)) e
  exact ⟨this.1, this.2.1⟩
theorem sub_len : ∀ {l m : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => by simp
  | a :: l, m, hn, hs => by
    have ha := hs a (by simp)
    have hn' := List.nodup_cons.1 hn
    have := sub_len (m := m.erase a) hn'.2 fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact hn'.1 hx)).2 (hs x (by simp [hx]))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha; simp; omega
def Paid (y : Keys) (C : Chain) (r : Req) : Prop := ∃ j f, Mined C j f ∧ f.b = build P y r
/-- Paying once, as a count. plan k = the k-th request of the wallet's life, on account y k, kin = the plans of one debt class,
    shown k = kin listed on k's screen and not named. Host: every other earlier kin plan is barred at a test behind
    each form. User: presses k only if fewer than
    'debts' kin are shown. Then C pays at most 'debts' kin plans. -/
theorem once_count {p C} {y : Nat → Keys} {Pr : Nat → Req → Prop} (L : ∀ k, Led P p (y k) (Pr k) C) (plan : Nat → Req) (kin : Nat → Prop)
    (shown : Nat → List Nat) (debts : Nat)
    (host : ∀ k i f, kin k → Mined C i f → f.b = build P (y k) (plan k) → ∀ k', k' < k → kin k' →
      k' ∈ shown k ∨ ∃ t, Env p t C i f ∧ Dead P p (y k') t f.b (plan k'))
    (user : ∀ k, kin k → Paid P (y k) C (plan k) → (shown k).length < debts)
    (S : List Nat) (hS : S.Pairwise (· > ·)) (hk : ∀ k ∈ S, kin k ∧ Paid P (y k) C (plan k)) : S.length ≤ debts := by
  cases S with
  | nil => simp
  | cons k S =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hS
    obtain ⟨kk, pk⟩ := hk k (by simp)
    have := user k kk pk
    obtain ⟨i, f, hm, hb⟩ := pk
    have := sub_len (l := S) (m := shown k) (h2.imp fun h => Nat.ne_of_gt h) fun k' hk' => by
      obtain ⟨kk', j, f', hm', hb'⟩ := hk k' (by simp [hk'])
      rcases host k i f kk hm hb k' (h1 _ hk') kk' with h | ⟨t, E, hd⟩
      · exact h
      · exact absurd (hb' ▸ ⟨rfl, rfl⟩) (dead_sound P (L k') hm E hd j f' hm')
    simp; omega
end LightWalletModel
