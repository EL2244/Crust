import LightWallet.Build
namespace LightWalletModel
variable (P : Prim)
/-- one test, at a proof or a loan: the view read (ANY list of blocks: the tip may lie), the anchor's height in it,
    lent = this test is a loan, bel = the host believes depth here: a fin-deep row that honest code may not have
    built (hostile holder of vr), or a final row taken in place of descent at a loan. Depth is a premise only where bel = true. -/
structure Test where (V : Chain) (l : Nat) (lent bel : Bool)
def Test.anc (p : Par) (t : Test) := ancAt p t.V t.l
/-- depth premise: blocks fin deep in the tested view are C's and lie below the block i that mines the form -/
def Depth (p : Par) (t : Test) (C : Chain) (i : Nat) : Prop :=
  ∀ j, j + p.fin < t.V.length → j < i ∧ blk C j = blk t.V j
/-- link premise: the tested anchor lies on C at or below the mining block i; a borrower is free -/
def Link (p : Par) (t : Test) (C : Chain) (i : Nat) : Prop :=
  t.lent = false → ∃ l, l ≤ i ∧ t.anc p = ancAt p C l
/-- evidence of an own bundle: any filed request (any file, clone, age) at a fee, or a tied row -/
inductive Ev | filed (r : Req) (φ : Nat) | row (j : Nat) (f : Form)
def Ev.b (y : Keys) : Ev → Bun | .filed r _ => build P y r | .row _ f => f.b
def Ev.cm (y : Keys) : Ev → W | .filed r φ => (build P y r).feeCm φ | .row _ f => f.b.feeCm f.fee
/-- a row is final (needs Depth), or shows an own nf in a view that satisfies Auth -/
def Ev.ok (y : Keys) (p : Par) (t : Test) : Ev → Prop
  | .filed _ _ => True
  | .row j f => t.bel = true ∧ Mined t.V j f ∧ j + p.fin < t.V.length ∨
      Auth P y (fun _ => True) t.V ∧ Mined t.V j f ∧ ∃ (x : Note) (e : Nat) (w : W), (x.nf y.avk e, w) ∈ f.row.pairs
def Ev.num (y : Keys) (s : Str) (i m : Nat) : Ev → Prop
  | .filed r _ => ∃ g bl v txt, RA.pay s i m g bl v txt ∈ r.acts
  | .row _ f => (∃ g bl v txt, Fits P y s i m f g bl v txt) ∧ (m = 0 → Opens P y s i f)
/-- a tied row of a valid view that shows an own nullifier is a pressed build, so it counts as 'filed' -/
theorem word_built {y Pr C j f e} {x : Note} {w} (hA : Auth P y Pr C) (hm : Mined C j f)
    (hw : (x.nf y.avk e, w) ∈ f.row.pairs) : ∃ r, Pr r ∧ f.b = build P y r := by
  obtain ⟨⟨a, z⟩, hz, e⟩ := List.mem_map.1 hw
  obtain ⟨g, hg, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨_, _, hz⟩ := List.mem_map.1 hz
  cases hz
  cases z <;> simp [Act.pair, Note.nf, CM] at e
  exact pressed P hA hm hg e.1.1
theorem fits_b {y s i m g bl v txt} {f f' : Form} (e : f'.b = f.b) (hf : Fits P y s i m f g bl v txt) :
    Fits P y s i m f' g bl v txt := by
  simp only [Fits, Form.row, Form.pairs, e, List.zip_map_left, List.mem_map] at hf ⊢
  obtain ⟨⟨⟨a, z⟩, en⟩, h1, h2⟩ := hf
  refine ⟨_, h1, ?_⟩
  cases z with
  | spend => simp [Act.pair, RA.act, Note.nf, CM] at h2
  | out => exact h2
def Real (y : Keys) (Pr : Req → Prop) (ev : Ev) (f : Form) : Prop :=
  Twin (ev.b P y) f.b ∧ f.b.feeCm f.fee = ev.cm P y ∧
  (∀ s i m, ev.num P y s i m → (Ev.row 0 f).num P y s i m) ∧
  (f.b = ev.b P y ∨ ∃ r φ r', ev = .filed r φ ∧ Pr r' ∧ f.b = build P y r')
theorem own_leaf {p y Pr C i i' t ev} (hA : Auth P y Pr C) (hD : t.bel = true → Depth p t C i)
    (ok : Ev.ok P y p t ev) (hl : Leaf C i' (ev.cm P y)) (hi : i' ≤ i) :
    ∃ j f, j < i ∧ Mined C j f ∧ Real P y Pr ev f := by
  cases ev with
  | filed r φ =>
    obtain ⟨j, hj, hl⟩ := hl
    obtain ⟨f, r', hm, hp, hb, ht, hc⟩ := fee_leaf P hA hl
    refine ⟨j, f, by omega, hm, ht, hc, ?_, .inr ⟨r, φ, r', rfl, hp, hb⟩⟩
    rintro s i m ⟨g, bl, v, txt, ha⟩
    have := twin_pay P hb ht ha
    exact ⟨⟨_, _, _, _, this.1⟩, this.2⟩
  | row j f =>
    rcases ok with ⟨h1, h2, h3⟩ | ⟨h1, h2, x, e, w, h3⟩
    rotate_left
    · obtain ⟨r, _, hr⟩ := word_built P h1 h2 h3
      obtain ⟨j, hj, hl⟩ := hl
      obtain ⟨f', r', hm, _, hb, ht, hc⟩ := fee_leaf P (r := r) (φ := f.fee) hA (by rw [← hr]; exact hl)
      have e : f'.b = f.b := by rw [hr, hb]; exact (build_eq P (hb ▸ ht.2)).symm
      refine ⟨j, f', by omega, hm, by rw [e]; exact ⟨rfl, rfl⟩, by rw [hc, ← hr]; rfl, ?_, .inl e⟩
      rintro s i m ⟨⟨_, _, _, _, a⟩, b⟩
      exact ⟨⟨_, _, _, _, fits_b P e a⟩, fun h => let ⟨c, _, _, _, _, d⟩ := b h; ⟨e ▸ c, _, _, _, _, fits_b P e d⟩⟩
    obtain ⟨h4, h5⟩ := hD h1 j h3
    exact ⟨j, f, h4, by unfold Mined at *; rwa [h5], ⟨rfl, rfl⟩, rfl, fun _ _ _ h => h, .inl rfl⟩
/-- w is an input of q or of an own bundle (in O) from which q descends by fee notes -/
inductive Desc (y : Keys) (O : Ev → Prop) (q : Bun) : W → Prop
  | base {w} : w ∈ q.ins → Desc y O q w
  | step {w ev} : O ev → Desc y O q (ev.cm P y) → w ∈ (ev.b P y).ins → Desc y O q w
theorem desc_spent {p y Pr C i t f O w} (hV : Valid p C) (hA : Auth P y Pr C) (hm : Mined C i f)
    (hD : t.bel = true → Depth p t C i) (hO : ∀ ev, O ev → Ev.ok P y p t ev) (hd : Desc P y O f.b w) :
    ∃ j f', j ≤ i ∧ Mined C j f' ∧ w ∈ f'.b.ins ∧ (f' = f ∨ ∃ ev, O ev ∧ Real P y Pr ev f') := by
  induction hd with
  | base h => exact ⟨i, f, Nat.le_refl _, hm, h, .inl rfl⟩
  | step ho _ hw ih =>
    obtain ⟨j, f', hj, hm', hi, _⟩ := ih
    obtain ⟨j2, f2, h2, hm2, hr⟩ := own_leaf P hA hD (hO _ ho) (in_leaf hV hm' hi) hj
    exact ⟨j2, f2, by omega, hm2, hr.1.ins ▸ hw, .inr ⟨_, ho, hr⟩⟩
/-- safe; the middle clause (a final row in place of descent) is allowed iff bOK and bel -/
def Safe (p : Par) (y : Keys) (t : Test) (q : Bun) (bOK : Bool) (ev : Ev) : Prop :=
  ev.ok P y p t ∧ (t.anc p).has (ev.cm P y) ∧
  (Desc P y (Ev.ok P y p t) q (ev.cm P y) ∨
   (bOK = true ∧ t.bel = true ∧ ∃ j, j + p.fin < t.V.length ∧ ev.cm P y ∈ (blk t.V j).leaves) ∨ t.lent = false)
/-- Depth is used only if bel. -/
theorem safe_mined {p y Pr C i t f bOK ev} (hV : Valid p C) (hA : Auth P y Pr C) (hm : Mined C i f)
    (hL : Link p t C i) (hD : t.bel = true → Depth p t C i)
    (hs : Safe P p y t f.b bOK ev) : ∃ j f', j < i ∧ Mined C j f' ∧ Real P y Pr ev f' := by
  have hD' := hD
  obtain ⟨ok, ha, hc⟩ := hs
  cases hl : t.lent with
  | false => obtain ⟨l, h1, e⟩ := hL hl; exact own_leaf P hA hD' ok (anc_leaf (e ▸ ha)) h1
  | true =>
    rcases hc with hc | ⟨_, hb, j, hj, hc⟩ | hc
    · obtain ⟨j, f', hj, hm', hw, _⟩ := desc_spent P hV hA hm hD' (fun _ h => h) hc
      exact own_leaf P hA hD' ok (in_leaf hV hm' hw) hj
    · obtain ⟨h1, h2⟩ := hD hb j hj
      exact own_leaf P hA hD' ok ⟨j, h1, by rwa [h2]⟩ (Nat.le_refl _)
    · simp [hl] at hc
/-- number m on (s, i) is in this bundle or in a safe own bundle -/
def Have (p : Par) (y : Keys) (t : Test) (r : Req) (bOK : Bool) (s : Str) (i m : Nat) : Prop :=
  (Ev.filed r 0).num P y s i m ∨ ∃ ev, Safe P p y t (build P y r) bOK ev ∧ ev.num P y s i m
theorem have_mined {p y Pr C j t f r bOK s i m} (hV : Valid p C) (hA : Auth P y Pr C) (hm : Mined C j f)
    (hb : f.b = build P y r) (hL : Link p t C j)
    (hD : t.bel = true → Depth p t C j) (hh : Have P p y t r bOK s i m) :
    ∃ j' f', j' ≤ j ∧ Mined C j' f' ∧ (Ev.row 0 f').num P y s i m := by
  rcases hh with ⟨g, bl, v, txt, ha⟩ | ⟨ev, hs, hn⟩
  · exact ⟨j, f, Nat.le_refl _, hm, ⟨_, _, _, _, pay_fits P hb ha⟩, by rintro rfl; exact pay_opens P hb ha⟩
  · obtain ⟨j', f', h1, h2, h3⟩ := safe_mined P hV hA hm hL hD (hb ▸ hs)
    exact ⟨j', f', by omega, h2, h3.2.2.1 _ _ _ hn⟩
/-- Finding, payee side, any m: the first clause of RuleP at the test that this form comes from.
    No depth premise unless bel (a final row beside a hostile holder of vr). -/
theorem find_pay {p y q Pr C j t f r a s i m g bl v txt b} (hV : Valid p C) (hA : Auth P y Pr C) (hm : Mined C j f)
    (hb : f.b.tx = (build P y r).tx) (ha : RA.pay s i m g bl v txt ∈ r.acts) (hs : s.fp = (addr P q a).fp)
    (hM : m < P.M) (hv : 0 < v)
    (hL : Link p t C j) (hD : t.bel = true → Depth p t C j) (hP : Have P p y t r b s i 0) :
    Rec P q C j (payNote P y q a i m (pad g bl) v txt) := by
  cases fp_inj hs
  obtain ⟨j', f', _, h2, h3⟩ := have_mined P hV hA hm (tx_inj hb) hL hD hP
  exact find_open P hm hb ha hM hv h2 (h3.2 rfl)
/-! What Rec credits -/
theorem fitO_some {q k s pr en z x} (e : fitO P q k s pr en z = some x) : x.s = s ∧ pr = (x.cm q.avk, x.psi) := by
  simp only [fitO] at e; split at e
  · rename_i hc; cases e; exact ⟨rfl, Prod.ext hc.2 rfl⟩
  · cases e
theorem pair_made {f : Form} {k psi v w} (hp : (CM k psi v, w) ∈ f.pairs) : (psi, CM k psi v) ∈ f.made := by
  obtain ⟨⟨a, z⟩, hz, e⟩ := List.mem_map.1 hp
  cases z with
  | spend => simp [Act.pair, Note.nf, CM] at e
  | out k' g bl v' =>
    simp [Act.pair, CM] at e; obtain ⟨⟨rfl, rfl, rfl⟩, _⟩ := e
    exact List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hz, rfl⟩)
theorem creds_true {q Ks f x} (hx : x ∈ creds P q Ks (Form.row f)) :
    0 < x.v ∧ (∃ idx, x.s = q.sec idx) ∧ x.cm q.avk ∈ f.leaves ∧ (x.psi, x.cm q.avk) ∈ f.made := by
  obtain ⟨hx, hv⟩ := List.mem_filter.1 hx
  refine ⟨of_decide_eq_true hv, ?_⟩
  rcases List.mem_append.1 hx with h1 | h1
  · obtain ⟨⟨pr, en⟩, hz, h2⟩ := List.mem_flatMap.1 h1
    have hp : pr ∈ f.pairs := (List.of_mem_zip hz).1
    have : ∃ k idx z, fitO P q k (q.sec idx) pr en z = some x := by
      rcases List.mem_append.1 h2 with h3 | h3
      · exact ⟨_, _, _, by simpa using (List.mem_filter.1 h3).1⟩
      · obtain ⟨K, _, h4⟩ := List.mem_flatMap.1 h3
        obtain ⟨m, _, h5⟩ := List.mem_filterMap.1 h4
        simp only [fitK] at h5; split at h5
        · exact ⟨_, _, _, h5⟩
        · cases h5
    obtain ⟨k, idx, z, e⟩ := this
    obtain ⟨e1, rfl⟩ := fitO_some P e
    exact ⟨⟨idx, e1⟩, List.mem_append_left _ (List.mem_map.2 ⟨_, hp, rfl⟩), pair_made hp⟩
  · obtain ⟨en, _, e⟩ := List.mem_filterMap.1 h1
    simp only [tryF] at e; split at e
    · rename_i hc; cases e
      refine ⟨⟨_, rfl⟩, ?_, ?_⟩
      · rw [← hc.2]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · rw [← hc.2]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · cases e
/-- a credit is a leaf of its block, opened by the seed's keys, of positive value; any chain, any payer -/
theorem rec_leaf {q C i x} (hr : Rec P q C i x) :
    0 < x.v ∧ (∃ idx, x.s = q.sec idx) ∧ x.cm q.avk ∈ (blk C i).leaves := by
  obtain ⟨f, hm, hx⟩ := hr
  have := creds_true P hx
  exact ⟨this.1, this.2.1, List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hm, this.2.2.1⟩)⟩
/-- no twins, one value, one owner: credits with one psi are one credit -/
theorem rec_twin {p q q' C i j x x'} (hV : Valid p C) (h1 : Rec P q C i x) (h2 : Rec P q' C j x')
    (e : x.psi = x'.psi) : i = j ∧ x = x' ∧ q = q' := by
  obtain ⟨f, hm, hx⟩ := h1; obtain ⟨f', hm', hx'⟩ := h2
  have a := creds_true P hx; have b := creds_true P hx'
  obtain ⟨h1, _, h3⟩ := hV.psi i f j f' hm hm' _ a.2.2.2 _ b.2.2.2 e
  obtain ⟨h4, rfl⟩ := cm_inj (Prod.mk.inj h3).2
  obtain ⟨_, ⟨_, ea⟩, _⟩ := a; obtain ⟨_, ⟨_, eb⟩, _⟩ := b
  rw [ea] at eb; simp [Keys.sec] at eb
  cases q; cases q'; simp_all
theorem ins_mem {b : Bun} {w} : w ∈ b.ins ↔ ∃ a x, (a, Act.spend x) ∈ b.acts ∧ w = x.cm a := by
  simp only [Bun.ins, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, z⟩, hz, e⟩; cases z <;> simp at e; exact ⟨a, _, hz, e.symm⟩
  · rintro ⟨a, x, hz, rfl⟩; exact ⟨_, hz, rfl⟩
theorem made_psi {f : Form} {psi w d} (hm : (psi, w) ∈ f.made) : psi ≠ h 15 d := by
  rcases List.mem_append.1 hm with h1 | h1
  · obtain ⟨⟨a, z⟩, _, e⟩ := List.mem_filterMap.1 h1
    cases z <;> simp at e; rw [← e.1]; simp [pad]
  · simp at h1; rw [h1.1]; simp [Bun.D, Grp.D]
/-- 'spent' is exact: a mined row shows the credit's pair iff that form spends the credit (any signer) -/
theorem spent_iff {p q C i j x f} (hV : Valid p C) (hr : Rec P q C i x) (hm : Mined C j f) :
    (x.nf q.avk f.row.e, x.nf q.avk (f.row.e+1)) ∈ f.row.pairs ↔ x.cm q.avk ∈ f.b.ins := by
  constructor
  · intro hp
    obtain ⟨⟨a, z⟩, hz, e⟩ := List.mem_map.1 hp
    cases z with
    | out => simp [Act.pair, Note.nf, CM] at e
    | spend x' =>
      have hin := ins_mem.2 ⟨a, x', hz, rfl⟩
      simp [Act.pair, Note.nf] at e
      obtain ⟨f0, hm0, hx⟩ := hr
      have h0 := (creds_true P hx).2.2.2
      obtain ⟨j1, _, hl⟩ := in_leaf hV hm hin
      have : ∃ f1, Mined C j1 f1 ∧ (x'.psi, x'.cm a) ∈ f1.made := by
        rcases leaf_made hl with ⟨f1, h1, ⟨a1, g, bl, h2, e2⟩ | ⟨e2, e3⟩⟩ | ⟨d, e2⟩
        · exact ⟨f1, h1, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, h2, by simp [Note.cm, e2]⟩)⟩
        · exact ⟨f1, h1, List.mem_append_right _ (List.mem_singleton.2 (Prod.ext e2 e3))⟩
        · exact absurd (e.2.2.2.1.symm.trans e2) (made_psi h0)
      obtain ⟨f1, h1, h2⟩ := this
      have := (hV.psi _ _ _ _ h1 hm0 _ h2 _ h0 e.2.2.2.1).2.2
      rwa [(Prod.mk.inj this).2] at hin
  · intro hi
    obtain ⟨a, x', hz, e⟩ := ins_mem.1 hi
    obtain ⟨rfl, rfl⟩ := cm_inj e
    exact List.mem_map.2 ⟨_, hz, rfl⟩
/-- whatever TIED rows R a reader holds (any server, post, file), its credits are in Rec -/
theorem sync_sub {q C i f x} {R : List Row} (hR : ∀ r ∈ R, r ∈ rows C) (hm : Mined C i f)
    (hx : x ∈ creds P q (opened P q R) f.row) : Rec P q C i x := by
  refine ⟨f, hm, ?_⟩
  have hK : ∀ K ∈ opened P q R, K ∈ opened P q (rows C) := fun K hK => by
    obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 hK; exact List.mem_flatMap.2 ⟨r, hR r h1, h2⟩
  simp only [creds, fits, List.mem_filter, List.mem_append, List.mem_flatMap] at hx ⊢
  obtain ⟨⟨pr, h1, h2 | ⟨K, h2, h3⟩⟩ | h1, hv⟩ := hx
  · exact ⟨.inl ⟨pr, h1, .inl h2⟩, hv⟩
  · exact ⟨.inl ⟨pr, h1, .inr ⟨K, hK K h2, h3⟩⟩, hv⟩
  · exact ⟨.inr h1, hv⟩
/-! Scan: picks rows from clear (u, t), tags, chk and lo(D) alone -/
def labOK (q : Keys) (o : Opn) : Bool :=
  let j := val (P.unmask (h 107 [q.ik, o.u]) o.t); o.u = labU P q (j/4) (j%4)
def scanK (q : Keys) (C : Chain) := opened P q ((rows C).filter fun r =>
  r.ops.any (labOK P q) || r.ents.any fun en => en.chk = P.cut (h 112 [q.chg, P.cut r.D, en.tag]))
def pick (q : Keys) (Ks : List (W × Nat)) (loD : W) (en : Ent) : Prop :=
  en.chk = P.cut (h 112 [q.chg, loD, en.tag]) ∨ ∃ K ∈ Ks, ∃ m ∈ List.range P.M, en.tag = name P K.1 m
instance : Decidable (pick P q Ks d en) := by unfold pick; infer_instance
def Scan (q : Keys) (C : Chain) (i : Nat) (x : Note) : Prop :=
  ∃ f, Mined C i f ∧ (∃ en ∈ f.row.ents, pick P q (scanK P q C) (P.cut f.row.D) en) ∧ x ∈ creds P q (scanK P q C) f.row
theorem tryF_chk {q r en} (e : (tryF P q r en).isSome) : en.chk = chk P q.chg r.D en.tag := by
  simp only [tryF] at e; split at e
  · rename_i c; exact c.1
  · cases e
/-- Scan = Rec on every chain, whoever wrote the memos -/
theorem scan_eq_rec {q C i x} : Scan P q C i x ↔ Rec P q C i x := by
  constructor
  · rintro ⟨f, hm, _, hx⟩; exact sync_sub P (fun r h => (List.mem_filter.1 h).1) hm hx
  · rintro ⟨f, hm, hx⟩
    have hK : ∀ K ∈ opened P q (rows C), K ∈ scanK P q C := fun K hK => by
      obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 hK
      refine List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨h1, Bool.or_eq_true_iff.2 ?_⟩, h2⟩
      rcases List.mem_append.1 h2 with h2 | h2
      rotate_left
      · obtain ⟨en, a, b⟩ := List.any_eq_true.1 (List.mem_filter.1 h2).2
        exact .inr (List.any_eq_true.2 ⟨en, a, decide_eq_true (tryF_chk P b)⟩)
      obtain ⟨o, h3, h4⟩ := List.mem_filterMap.1 (List.mem_filter.1 h2).1
      refine .inl (List.any_eq_true.2 ⟨o, h3, ?_⟩)
      simp only [opens] at h4; split at h4
      · rename_i c; exact decide_eq_true c.1
      · cases h4
    refine ⟨f, hm, ?_⟩
    simp only [creds, fits, List.mem_filter, List.mem_append, List.mem_flatMap] at hx ⊢
    obtain ⟨⟨pr, h1, h2 | ⟨K, h2, h3⟩⟩ | h1, hv⟩ := hx
    · obtain ⟨en, a, b⟩ := List.any_eq_true.1 h2.2
      exact ⟨⟨en, a, .inl (tryF_chk P b)⟩, .inl ⟨pr, h1, .inl h2⟩, hv⟩
    · obtain ⟨m, a, b⟩ := List.mem_filterMap.1 h3
      refine ⟨⟨pr.2, (List.of_mem_zip (a := pr.1) (b := pr.2) h1).2, .inr ⟨K, hK K h2, m, a, ?_⟩⟩,
        .inl ⟨pr, h1, .inr ⟨K, hK K h2, h3⟩⟩, hv⟩
      simp only [fitK] at b; split at b
      · assumption
      · cases b
    · obtain ⟨en, a, b⟩ := List.mem_filterMap.1 h1
      exact ⟨⟨en, a, .inl (tryF_chk P (by rw [b]; rfl))⟩, .inr h1, hv⟩
end LightWalletModel
