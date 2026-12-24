import LightWallet.WalletModel
namespace LightWalletModel
variable (P : Prim)
@[simp] theorem val_n (k) : val (.n k) = k := rfl
theorem cm_inj {a a' : W} {x x' : Note} (e : x.cm a = x'.cm a') : a = a' ∧ x = x' := by
  cases x; cases x'; simp [Note.cm, CM, kk, pk] at e; simp [e]
theorem al_inj {a : W} {x y : Act} (e : x.al a = y.al a) : x = y := by
  cases x <;> cases y <;> simp [Act.al] at e
  · rw [(cm_inj e).2]
  · simp [CM, pad] at e; simp [e]
theorem map_inj' {α β} {f : α → β} (hf : ∀ x y, f x = f y → x = y) : ∀ {l l' : List α}, l.map f = l'.map f → l = l'
  | [], [], _ => rfl
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | a :: l, b :: l', e => by simp at e; rw [hf _ _ e.1, map_inj' hf e.2]
theorem D_inj {g g' : Grp} {a a'} (e : g.D a = g'.D a') : g = g' ∧ a = a' := by
  cases g; cases g'; simp [Grp.D] at e
  obtain ⟨rfl, e2, rfl, rfl⟩ := e
  rw [map_inj' (fun _ _ => al_inj) e2]; simp
theorem BD_inj {b b' : Bun} (e : b.D = b'.D) : b.last = b'.last ∧ b.kchg = b'.kchg ∧ b.w = b'.w ∧ b.emax = b'.emax := by
  have := D_inj e; simp [fa] at this; simp [this]
theorem Dpre_inj {b b' : Bun} (e : b.Dpre = b'.Dpre) : b.pre = b'.pre :=
  map_inj' (fun _ _ e => (D_inj e).1) e
/-- a press fixes outputs, fee note and memo -/
theorem tx_inj {b b' : Bun} (e : b.tx = b'.tx) : b = b' := by
  simp only [Bun.tx, Prod.mk.injEq] at e
  have h1 := Dpre_inj e.1; have h2 := BD_inj e.2.1
  cases b; cases b'; simp_all
theorem fp_inj {s s' : Str} (e : s.fp = s'.fp) : s = s' := by
  cases s; cases s'; simp only [Str.fp, h_inj, List.cons.injEq, L_inj] at e
  obtain ⟨_, rfl, e2, rfl, _⟩ := e
  rw [map_inj' (fun x y e => by cases x; cases y; simpa using e) e2]
theorem chan_inj {y y' s s' i i'} (e : chan P y s i = chan P y' s' i') : s = s' ∧ i = i' := by
  simp [chan, mkK] at e
  cases fp_inj e.2.1
  have := P.key_inj _ _ _ e.1; simp [coinK] at this; exact ⟨rfl, this.2⟩
theorem build_acts (y r) : (build P y r).acts = r.acts.map fun a => (y.avk, a.act P y) := by
  simp [build, Bun.acts, Bun.grps, Req.acts, RG.grp, List.flatMap_map, List.map_flatMap, Function.comp_def]
theorem zip_mm {α β γ} (f : α → β) (g : α → γ) (t) : ∀ l : List α, (l.map f).zip (l.map g ++ t) = l.map fun x => (f x, g x)
  | [] => by simp
  | a :: l => by simp [zip_mm f g t l]
theorem build_ents (y r) : (build P y r).ents = r.ents P y (build P y r).D := rfl
theorem build_ops (y r) : (build P y r).ops = r.acts.filterMap (RA.opn P y (build P y r).D) := rfl
theorem tags_D (y) (r : Req) (D D') : (r.ents P y D).map (·.tag) = (r.ents P y D').map (·.tag) := by
  simp only [Req.ents, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro a _; cases a <;> rfl
  · split <;> rfl
theorem zip_mem {y r} {f : Form} (hb : f.b = build P y r) {a} (ha : a ∈ r.acts) :
    ((a.act P y).pair y.avk f.e, a.ent P y f.b.D r.w) ∈ f.row.pairs.zip f.row.ents := by
  simp only [Form.row, Form.pairs, hb, build_acts, build_ents, Req.ents, List.map_map]
  rw [zip_mm]; exact List.mem_map.2 ⟨a, ha, rfl⟩
theorem pressed {y Pr C i f} (hA : Auth P y Pr C) (hm : Mined C i f) {g} (hg : g ∈ f.b.grps) (e : g.avk = y.avk) :
    ∃ r, Pr r ∧ f.b = build P y r := by
  obtain ⟨r, h1, h2⟩ := hA i f hm g hg e; exact ⟨r, h1, (tx_inj h2).symm⟩
def chgNote (y : Keys) (f : Form) := feeNote y (f.b.ents.map (·.tag)) (.c (L f.b.ids) (.n f.b.w) :: f.b.Dpre) f.b.D (f.b.w - f.fee)
theorem fee_cm {y r} (φ) : (build P y r).feeCm φ =
    (feeNote y ((build P y r).ents.map (·.tag)) (.c (L (build P y r).ids) (.n r.w) :: (build P y r).Dpre) (build P y r).D (r.w - φ)).cm y.avk := by
  rw [build_ents, tags_D P y r _ .nil]; rfl
theorem fee_fits {p y r C i f} (hV : Valid p C) (hm : Mined C i f) (hb : f.b.tx = (build P y r).tx) :
    (∃ en ∈ f.row.ents, tryF P y f.row en = some (chgNote y f)) ∧ (chgNote y f).cm y.avk = f.b.feeCm f.fee := by
  have hb := tx_inj hb
  have hc : (chgNote y f).cm y.avk = f.b.feeCm f.fee := by unfold chgNote; rw [hb, fee_cm]; rfl
  have : ∃ tag, ent P y.chg f.b.D tag f.b.w .nil ∈ f.b.ents := by
    rcases hV.some i f hm with h1 | h1
    · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ h1
      rw [hb, Bun.ins, build_acts] at hw
      simp only [List.mem_filterMap, List.mem_map] at hw
      obtain ⟨_, ⟨a, ha, rfl⟩, hw⟩ := hw
      cases a with
      | spend x tag => exact ⟨tag, by rw [hb, build_ents]; exact List.mem_append_left _ (List.mem_map.2 ⟨_, ha, rfl⟩)⟩
      | own => simp [RA.act] at hw
      | pay => simp [RA.act] at hw
    · refine ⟨r.idtag, ?_⟩
      rw [hb] at h1 ⊢; rw [build_ents]; apply List.mem_append_right
      have : r.ids ≠ [] := h1
      simp [this]; rfl
  obtain ⟨tag, ht⟩ := this
  refine ⟨⟨_, ht, ?_⟩, hc⟩
  have hc' := hc.symm
  simp only [chgNote] at hc' ⊢
  simp only [tryF, rowW, ent, Form.row, P.um, val_n]
  rw [ite_eq_left ⟨trivial, hc'⟩]
/-- finding the change (fee note) at w - fee of the mined form: any host; uses only 'a bundle has an input' -/
theorem find_chg {p y r C i f} (hV : Valid p C) (hm : Mined C i f) (hb : f.b.tx = (build P y r).tx)
    (hv : f.fee < f.b.w) : Rec P y C i (chgNote y f) ∧ (chgNote y f).cm y.avk = f.b.feeCm f.fee :=
  have h0 : 0 < f.b.w - f.fee := by omega
  have h := fee_fits P hV hm hb
  ⟨⟨f, hm, List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_filterMap.2 h.1), decide_eq_true h0⟩⟩, h.2⟩
/-- finding own outputs: any request (any host), uses only 'a bundle has an input' -/
theorem find_own {p y r C i f g bl v tag txt} (hV : Valid p C) (hm : Mined C i f) (hb : f.b.tx = (build P y r).tx)
    (ha : RA.own g bl v tag txt ∈ r.acts) (hv : 0 < v) :
    Rec P y C i (ownNote y (pad g bl) tag v false txt) := by
  refine ⟨f, hm, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_flatMap.2
    ⟨_, zip_mem P (tx_inj hb) ha, List.mem_append_left _ ?_⟩), decide_eq_true hv⟩⟩
  obtain ⟨en, h1, h2⟩ := (fee_fits P hV hm hb).1
  refine List.mem_filter.2 ⟨?_, List.any_eq_true.2 ⟨en, h1, by rw [h2]; rfl⟩⟩
  simp [fitO, RA.act, RA.ent, ent, Act.pair, P.um, ownNote, Note.cm]
theorem opens_opn (y q a i D) :
    opens P q D (opn P y (addr P q a) i D) = some (chan P y (addr P q a) i, a) := by
  have hi : i % 4 < V := Nat.mod_lt _ (by decide)
  have e1 : (4*a+i%4)/4 = a := by omega
  have e2 : (4*a+i%4)%4 = i%4 := by omega
  have e3 : (addr P q a).lab.getD (i%4) (.nil, .nil) = (labU P q a (i%4), labT P q a (i%4)) := by
    simp [addr, List.getD, hi]
  simp only [opens, opn, e3, labT, P.um, val_n, e1, e2, and_self, ite_true]
  have : (addr P q a).ek = P.ek (dk q a) := rfl
  simp only [chan, this, P.kem, Option.map]
theorem mined_rows {C i f} (hm : Mined C i f) : f.row ∈ rows C := by
  unfold Mined blk at hm
  rcases hx : C[i]? with _ | B
  · simp [List.getD, hx] at hm
  · simp [List.getD, hx] at hm
    exact List.mem_flatMap.2 ⟨B, List.mem_of_getElem? hx, List.mem_map.2 ⟨f, hm, rfl⟩⟩
def payNote (y q : Keys) (a i m : Nat) (psi : W) (v : Nat) (txt : W) : Note :=
  let K := chan P y (addr P q a) i
  ⟨q.sec (aidx a), rcmO K psi (name P K m) v (m == 0) txt, psi, v⟩
/-- the row of f holds the leaf and entry of number m on (s, i): the payer's host can test this -/
def Fits (y : Keys) (s : Str) (i m : Nat) (f : Form) (g bl : W) (v : Nat) (txt : W) : Prop :=
  (((RA.pay s i m g bl v txt).act P y).pair y.avk 0, (RA.pay s i m g bl v txt).ent P y .nil 0)
    ∈ f.row.pairs.zip f.row.ents
/-- number 0 with its opening, rebuilt -/
def Opens (y : Keys) (s : Str) (i : Nat) (f : Form) : Prop :=
  opn P y s i f.b.D ∈ f.b.ops ∧ ∃ g bl v txt, Fits P y s i 0 f g bl v txt
theorem fitK_pay (y q a i m g bl v txt) : fitK P q (chan P y (addr P q a) i, a)
    (((RA.pay (addr P q a) i m g bl v txt).act P y).pair y.avk 0, (RA.pay (addr P q a) i m g bl v txt).ent P y .nil 0) m
    = some (payNote P y q a i m (pad g bl) v txt) := by
  simp [fitK, fitO, RA.act, RA.ent, ent, Act.pair, P.um, payNote, Note.cm, addr]
theorem opened_mem {y q a i f} {R : List Row} (hr : Form.row f ∈ R) (ho : Opens P y (addr P q a) i f) :
    (chan P y (addr P q a) i, a) ∈ opened P q R := by
  obtain ⟨ho, g, bl, v, txt, hf⟩ := ho
  refine List.mem_flatMap.2 ⟨_, hr, List.mem_append_left _
    (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨_, ho, opens_opn P y q a i _⟩, ?_⟩)⟩
  exact List.any_eq_true.2 ⟨_, hf, by rw [fitK_pay]; rfl⟩
theorem creds_pay {y q a i m f g bl v txt Ks} (hf : Fits P y (addr P q a) i m f g bl v txt) (hM : m < P.M)
    (hv : 0 < v) (hK : (chan P y (addr P q a) i, a) ∈ Ks) :
    payNote P y q a i m (pad g bl) v txt ∈ creds P q Ks f.row :=
  List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hf, List.mem_append_right _
    (List.mem_flatMap.2 ⟨_, hK, List.mem_filterMap.2 ⟨m, List.mem_range.2 hM, fitK_pay ..⟩⟩)⟩), decide_eq_true hv⟩
theorem pay_fits {y r f s i m g bl v txt} (hb : Form.b f = build P y r) (ha : RA.pay s i m g bl v txt ∈ r.acts) :
    Fits P y s i m f g bl v txt := zip_mem P hb ha
theorem pay_opens {y r f s i g bl v txt} (hb : Form.b f = build P y r) (ha : RA.pay s i 0 g bl v txt ∈ r.acts) :
    Opens P y s i f :=
  ⟨by rw [hb, build_ops]; exact List.mem_filterMap.2 ⟨_, ha, rfl⟩, _, _, _, _, pay_fits P hb ha⟩
/-- a pressed payee note is credited as soon as ANY mined row opens its channel (own bundle, earlier, or late opening) -/
theorem find_open {y q r C j j0 f f0 a i m g bl v txt} (hm : Mined C j f) (hb : f.b.tx = (build P y r).tx)
    (ha : RA.pay (addr P q a) i m g bl v txt ∈ r.acts) (hM : m < P.M) (hv : 0 < v)
    (hm0 : Mined C j0 f0) (ho : Opens P y (addr P q a) i f0) :
    Rec P q C j (payNote P y q a i m (pad g bl) v txt) :=
  ⟨f, hm, creds_pay P (pay_fits P (tx_inj hb) ha) hM hv (opened_mem P (mined_rows hm0) ho)⟩
/-- finding number 0 to a shown fp: any host -/
theorem find_first {y q r C j f a s i g bl v txt} (hm : Mined C j f) (hb : f.b.tx = (build P y r).tx)
    (ha : RA.pay s i 0 g bl v txt ∈ r.acts) (hs : s.fp = (addr P q a).fp) (hM : 0 < P.M) (hv : 0 < v) :
    Rec P q C j (payNote P y q a i 0 (pad g bl) v txt) := by
  cases fp_inj hs; exact find_open P hm hb ha hM hv hm (pay_opens P (tx_inj hb) ha)
/-- a late opening: the payer's device makes a number 0 of any value from its keys, the string and i, in any request;
    once that bundle is mined, at any height, every payment on the channel is found -/
theorem find_late {y q r r0 C j j0 f f0 a s i m g bl v txt g0 bl0 v0 txt0} (hm : Mined C j f) (hb : f.b.tx = (build P y r).tx)
    (ha : RA.pay s i m g bl v txt ∈ r.acts) (hs : s.fp = (addr P q a).fp) (hM : m < P.M) (hv : 0 < v)
    (hm0 : Mined C j0 f0) (hb0 : f0.b.tx = (build P y r0).tx) (ha0 : RA.pay s i 0 g0 bl0 v0 txt0 ∈ r0.acts) :
    Rec P q C j (payNote P y q a i m (pad g bl) v txt) := by
  cases fp_inj hs; exact find_open P hm hb ha hM hv hm0 (pay_opens P (tx_inj hb0) ha0)
/-! leaves -/
theorem anc_leaf {p C l w} (hw : (ancAt p C l).has w) : ∃ j, j < l ∧ w ∈ (blk C j).leaves := by
  obtain ⟨_, h1, h2⟩ := hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h1
  exact ⟨j, List.mem_range.1 hj, h2⟩
def Leaf (C : Chain) (i : Nat) (w : W) : Prop := ∃ j, j < i ∧ w ∈ (blk C j).leaves
theorem has_leaf {p C i f w} (hV : Valid p C) (hm : Mined C i f) (hw : f.anc.has w) : Leaf C i w := by
  obtain ⟨l, hl, e⟩ := hV.anc i f hm
  rw [e] at hw; obtain ⟨j, hj, h⟩ := anc_leaf hw; exact ⟨j, by omega, h⟩
theorem in_leaf {p C i f w} (hV : Valid p C) (hm : Mined C i f) (hw : w ∈ f.b.ins) : Leaf C i w :=
  has_leaf hV hm (hV.inp i f hm w hw)
/-- a leaf that is a commitment is an output, a fee note or a mint -/
theorem leaf_made {C j k psi v} (hw : CM k psi v ∈ (blk C j).leaves) :
    (∃ f, Mined C j f ∧ ((∃ a g bl, (a, Act.out k g bl v) ∈ f.b.acts ∧ psi = pad g bl) ∨
      (psi = f.b.D ∧ CM k psi v = f.b.feeCm f.fee))) ∨ ∃ d, psi = h 15 [d] := by
  rcases List.mem_append.1 hw with h1 | h1
  · obtain ⟨f, hf, h2⟩ := List.mem_flatMap.1 h1
    refine .inl ⟨f, hf, ?_⟩
    rcases List.mem_append.1 h2 with h3 | h3
    · simp only [Form.pairs, List.map_map, List.mem_map] at h3
      obtain ⟨⟨a, x⟩, hx, e⟩ := h3
      cases x with
      | spend x => simp [Act.pair, Note.nf, CM] at e
      | out k' g bl v' =>
        simp [Act.pair, CM] at e; obtain ⟨rfl, rfl, rfl⟩ := e
        exact .inl ⟨a, g, bl, hx, rfl⟩
    · simp at h3; refine .inr ⟨?_, h3⟩; simp [Bun.feeCm, CM] at h3; exact h3.2.1
  · obtain ⟨m, _, e⟩ := List.mem_map.1 h1
    simp [CM] at e; exact .inr ⟨_, e.2.1.symm⟩
/-- same descriptors (memo, ids may differ) -/
def Twin (b b' : Bun) : Prop := b.pre = b'.pre ∧ b.D = b'.D
theorem Twin.acts {b b'} (t : Twin b b') : b.acts = b'.acts := by
  simp [Bun.acts, Bun.grps, t.1, (BD_inj t.2).1]
theorem Twin.ins {b b'} (t : Twin b b') : b.ins = b'.ins := by simp [Bun.ins, t.acts]
/-- the fee note of a built plan is a leaf only if a pressed twin is mined there, at that fee -/
theorem fee_leaf {y Pr C j r φ} (hA : Auth P y Pr C) (hw : (build P y r).feeCm φ ∈ (blk C j).leaves) :
    ∃ f r', Mined C j f ∧ Pr r' ∧ f.b = build P y r' ∧ Twin (build P y r) f.b ∧
      f.b.feeCm f.fee = (build P y r).feeCm φ := by
  rcases leaf_made hw with ⟨f, hf, ⟨a, g, bl, _, e⟩ | ⟨e, e'⟩⟩ | ⟨d, e⟩
  · simp [Bun.D, Grp.D, pad] at e
  · have h1 := BD_inj e
    obtain ⟨r', hp, hb⟩ := pressed P hA hf (g := f.b.last) (by simp [Bun.grps]) (by rw [← h1.1]; rfl)
    refine ⟨f, r', hf, hp, hb, ⟨?_, e⟩, e'.symm⟩
    have := h1.2.1; rw [hb] at this ⊢
    apply Dpre_inj
    simp only [build, kk, feeNote, h_inj, List.cons.injEq, L_inj, W.c.injEq] at this
    exact this.2.1.2.2.2.1.2
  · simp [Bun.D, Grp.D] at e
/-- a mined bundle with a plan's D has its input ids -/
theorem twin_ids {y Pr C j f r} (hA : Auth P y Pr C) (hm : Mined C j f) (e : (build P y r).D = f.b.D) :
    f.b.ids = r.ids := by
  have h1 := BD_inj e
  obtain ⟨r', _, hb⟩ := pressed P hA hm (g := f.b.last) (by simp [Bun.grps]) (by rw [← h1.1]; rfl)
  have := h1.2.1; rw [hb] at this ⊢
  simp only [build, kk, feeNote, h_inj, List.cons.injEq, L_inj, W.c.injEq] at this
  exact this.2.1.2.2.2.1.1.1.symm
/-- built twins have the same payee entries and (by [m = 0] in rcm) the same openings -/
theorem twin_pay {y r r' f s i m g bl v txt} (hb : Form.b f = build P y r') (t : Twin (build P y r) f.b)
    (ha : RA.pay s i m g bl v txt ∈ r.acts) :
    Fits P y s i m f g bl v txt ∧ (m = 0 → Opens P y s i f) := by
  have hn : (y.avk, (RA.pay s i m g bl v txt).act P y) ∈ (build P y r').acts := by
    rw [← hb, ← t.acts, build_acts]; exact List.mem_map.2 ⟨_, ha, rfl⟩
  rw [build_acts] at hn
  obtain ⟨a, ha', e⟩ := List.mem_map.1 hn
  cases a with
  | spend => simp [RA.act] at e
  | own => simp [RA.act, kk, ownNote, rcmO, chan, mkK, Keys.chg] at e
  | pay s' i' m' g' bl' v' txt' =>
    have e0 := e
    simp only [RA.act, kk, rcmO, Prod.mk.injEq, Act.out.injEq, h_inj, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := chan_inj P e.2.1.2.1.2.1
    obtain ⟨_, ⟨_, ⟨_, _, _, en, _, ez, ⟨_, rfl, _⟩, _⟩, _⟩, rfl, rfl, rfl⟩ := e
    have hf := pay_fits P hb ha'
    constructor
    · unfold Fits at hf ⊢
      rw [← (Prod.mk.inj e0).2]; simpa only [RA.ent, en] using hf
    · rintro rfl
      cases m' with
      | zero => exact pay_opens P hb ha'
      | succ => simp [bit] at ez
theorem act_ent {y D w} {a a' : RA} (e : a.act P y = a'.act P y) (t : (a.ent P y D w).tag = (a'.ent P y D w).tag) :
    a.ent P y D w = a'.ent P y D w ∧ a.opn P y D = a'.opn P y D := by
  cases a with
  | spend => cases a' <;> simp [RA.act] at e; simp [RA.ent, ent] at t; simp [RA.ent, RA.opn, t]
  | own =>
    cases a' <;> simp [RA.act, kk, ownNote, rcmO, chan, mkK, Keys.chg] at e
    simp [RA.ent, RA.opn, e]
  | pay s i m =>
    cases a' with
    | spend => simp [RA.act] at e
    | own => simp [RA.act, kk, ownNote, rcmO, chan, mkK, Keys.chg] at e
    | pay s' i' m' =>
      simp only [RA.act, kk, rcmO, Act.out.injEq, h_inj, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := chan_inj P e.1.2.1.2.1
      obtain ⟨⟨_, ⟨_, _, _, en, _, ez, ⟨_, rfl, _⟩, _⟩, _⟩, rfl, rfl, rfl⟩ := e
      refine ⟨by simp only [RA.ent, en], ?_⟩
      cases m <;> cases m' <;> simp [bit] at ez <;> rfl
theorem acts_ent {y D w} : ∀ {l l' : List RA}, l.map (RA.act P y) = l'.map (RA.act P y) →
    (l.map (RA.ent P y D w)).map (·.tag) = (l'.map (RA.ent P y D w)).map (·.tag) →
    l.map (RA.ent P y D w) = l'.map (RA.ent P y D w) ∧ l.filterMap (RA.opn P y D) = l'.filterMap (RA.opn P y D)
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e
  | a :: l, b :: l', e, t => by
    simp only [List.map_cons, List.cons.injEq] at e t
    have h1 := act_ent P e.1 t.1; have h2 := acts_ent e.2 t.2
    simp only [List.map_cons, List.filterMap_cons, h1.1, h1.2, h2.1, h2.2, and_self]
/-- whole form: two requests with one D build one bundle, memo and input ids included; any coins -/
theorem build_eq {y r r'} (e : (build P y r).D = (build P y r').D) : build P y r = build P y r' := by
  have h1 := BD_inj e
  have hk := h1.2.1
  simp only [build, kk, feeNote, h_inj, List.cons.injEq, L_inj, W.c.injEq] at hk
  obtain ⟨ht, ⟨⟨hi, _⟩, hp⟩, _⟩ := hk.2.1.2.2
  have hw : r.w = r'.w := h1.2.2.1
  have tw : Twin (build P y r) (build P y r') := ⟨Dpre_inj hp, e⟩
  have ha : r.acts.map (RA.act P y) = r'.acts.map (RA.act P y) := by
    have := congrArg (List.map Prod.snd) tw.acts
    simpa only [build_acts, List.map_map, Function.comp_def] using this
  rw [tags_D P y r _ (build P y r').D, tags_D P y r' _ (build P y r').D] at ht
  simp only [Req.ents, List.map_append, hw, hi] at ht
  obtain ⟨t1, t2⟩ := List.append_inj ht (by simpa using congrArg List.length ha)
  obtain ⟨a1, a2⟩ := acts_ent P ha t1
  apply tx_inj
  simp only [Bun.tx, Prod.mk.injEq]
  refine ⟨hp, e, hi, ?_, by rw [build_ops, build_ops, e, a2]⟩
  rw [build_ents, build_ents, e]; simp only [Req.ents, hw, hi, a1]
  split
  · rfl
  · rename_i c; simp [c, ent] at t2; rw [t2]
/-- Lemma 9.1 across accounts: D fixes the keys -/
theorem build_keys {y y' r r'} (e : (build P y r).D = (build P y' r').D) : y = y' := by
  have h1 := (BD_inj e).2.1
  simp only [build, kk, pk, feeNote, Keys.sec, h_inj, List.cons.injEq] at h1
  cases y; cases y'; simp only [Keys.mk.injEq]; exact ⟨h1.2.2.1.2.1, h1.2.2.1.2.2.1.2.1⟩
end LightWalletModel
