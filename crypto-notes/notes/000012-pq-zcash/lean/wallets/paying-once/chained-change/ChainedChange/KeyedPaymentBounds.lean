import ChainedChange.KeyedLeafLiveness
/-! Payment bounds for keyed lines, from the user's duty; every mined bundle of the line is met. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List Fam
theorem sum_le {α} {f : α → Nat} {n} (l : List α) (h : ∀ A m B, l.reverse = A ++ m :: B → f m ≠ 0 → (A.map f).sum + f m ≤ n) : (l.map f).sum ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    by_cases z : f a = 0
    · simpa [z] using ih fun A m B e => h A m (B ++ [a]) (by simp [e])
    · have := h l.reverse a [] (by simp) z; simp only [map_reverse, sum_reverse, map_cons, sum_cons] at this ⊢; omega
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {ι cf} {R : Kr W} {od : Bool} {au : W} {k0 : W → W} {cl : It W → Bool} {x : W}
variable (R cl x) in
/-- the class is at home on x: its lines are on x, or the press shows all its items on x (a look, or the bit all) -/
def Home (y : Kx W) : Prop := ((∀ u ∈ y.lines, cl u = true → R.kx u = x) ∧ y.ext.countP cl = 0) ∨ ∃ m ∈ y.ms, R.kx m.1.2 = x ∧ (m.2.2.look || m.2.2.all) = true
theorem KRun.home {p : Kp W} (r : KRun o ι cf R od D au k0 p) (h : Home R cl x p.2) :
    (p.2.lines ++ p.2.ext).countP cl ≤ ((p.2.ms.filter (R.kx ·.1.2 == x)).map (·.items.countP cl)).sum := by
  have kx : ∀ m ∈ p.2.ms, R.kx m.2.1.2 = R.kx m.1.2 := fun m h => (r.kl.mo m h).2.1
  rcases h with ⟨h, e⟩ | ⟨m, mm, e, a⟩
  · rw [countP_append, e]; unfold Kx.lines at *; generalize p.2.ms = l at *
    induction l with
    | nil => simp
    | cons m l ih =>
      have ih := ih (fun n h => kx n (.tail _ h)) fun u mu => h u ((((sublist_cons_self m l).filter _).map _).subset mu)
      have k := kx m (.head _); have h := h m.2.1.2
      simp only [filter_cons, Mo.items] at h ih ⊢; clear kx
      cases hl : m.2.2.look <;> by_cases hx : R.kx m.1.2 = x <;> simp only [hl, hx, k, beq_iff_eq, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true,
        map_cons, sum_cons, countP_cons, mem_cons, true_or, forall_const, imp_false] at h ih ⊢ <;> (try simp only [h, Bool.false_eq_true, ite_false]) <;> omega
  · have nd : p.2.lines.Nodup := ((Nodup.of_map R.kx (by rw [map_map]; exact (map_congr_left kx : p.2.ms.map (fun m : Mo W => R.kx m.2.1.2) = _) ▸ r.kl.nd.2.2)).sublist (filter_sublist.map _) :)
    have ad := all_eq_true.1 r.ok (183, p.2.ms.all fun m => m.2.2.add == if m.2.2.look || m.2.2.all then p.2.lines.filter (· != m.2.1.2) ++ p.2.ext else []) (by simp only [krule, mem_cons, true_or, or_true])
    have ad := beq_iff_eq.1 (all_eq_true.1 ad m mm); rw [ite_eq_left a] at ad
    have : p.2.lines ++ p.2.ext <+~ m.items := by
      rw [Mo.items, ad, ← cons_append]; exact (subperm_of_subset nd fun u mu => by simp only [mem_cons, mem_filter, bne_iff_ne]; grind).append (.refl _)
    obtain ⟨s, t, f⟩ := append_of_mem (mem_filter.2 ⟨mm, beq_iff_eq.2 e⟩ : m ∈ p.2.ms.filter (R.kx ·.1.2 == x))
    have := this.countP_le cl; rw [f]; simp only [map_append, map_cons, sum_append, sum_cons]; omega
/-- in strict mode every class is at home on 0 -/
theorem KRun.strict {p : Kp W} (r : KRun o ι cf R od D au k0 p) (h : R.strict = true) : Home R cl (zero o) p.2 :=
  let ⟨m, a, b, e⟩ := r.kl.ext.2 h; .inr ⟨m, a, e, by simp [b]⟩
/-- the fee note of a press is on an own index that is no head index -/
theorem LRun.fee {vr cj} {p : Kp W} (h : LRun o P D ι cf R au vr k0 cj p) {n} (e : p.1.chg o P = some n) : ∃ j, cj j = false ∧ n.pk = (pakV o au vr j).pk o P := by
  obtain ⟨js, a, _⟩ := h
  simp only [pass, klive, all_cons, all_nil, e, Option.all_some, Bool.false_or, Bool.and_true, Bool.and_eq_true, any_eq_true, beq_iff_eq, Bool.not_eq_true'] at a
  exact a.2.2.2.2.2.2.1.imp fun _ => And.right
variable {Hs : Hist} {F : Fam o P Hs} {Sg lv vs} {Z : List (WB W)} {M onl} {L : List (Kp W)} {ps : WB W → Kp W}
variable (c : Cx o P D) (H : F.Ok Sg D lv vs Z M) (G : KLog o ι cf R od P D Sg au k0 onl L)
include c H G
/-- cl: any class of items, n its debts. Duty: a page on x that adds items of the class is pressed only if they and those shown
    are at most n. Cover: its window ends at the origin, or at an item older than the class, or the number rose under r0 times since
    the class first came. Then the mined bundles hold at most n lines and payouts of the class. -/
theorem Fam.Ok.payX (ch : ∀ z ∈ Z.filter (·.ln au onl), KOn o P L (ps z) z) (one : OneX o P L x Z) {n} (home : ∀ p ∈ L, Home R cl x p.2)
    (duty : ∀ p ∈ L, ∀ m ∈ p.2.ms, R.kx m.1.2 = x → m.items.countP cl ≠ 0 → m.2.2.past.countP cl + m.items.countP cl ≤ n)
    (cover : ∀ A m B, (Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x) = A ++ m :: B → (Mo.items m).countP cl ≠ 0 → m.2.2.base = zero o ∨
      (∃ w ∈ m.2.2.past, ∀ y, cl y = true → R.dt w < R.dt y) ∨ ∀ a ∈ A, (Mo.items a).countP cl ≠ 0 → R.nm m.1.2 < R.nm a.2.1.2 + R.r0) :
    ((Z.filter (·.ln au onl)).flatMap fun z => (ps z).2.lines ++ (ps z).2.ext).countP cl ≤ n := by
  have a : (((Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x)).map (fun m => (Mo.items m).countP cl)).sum ≤ n := by
    rw [← sum_reverse, ← map_reverse]
    refine sum_le _ fun A m B e z => ?_
    rw [reverse_reverse] at e
    have mm : m ∈ (Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x) := e ▸ mem_append_right _ (.head _)
    obtain ⟨y, my, h⟩ := mem_flatMap.1 mm; obtain ⟨h, hx⟩ := mem_filter.1 h
    have d := duty _ (ch y my).1 m h (beq_iff_eq.1 hx) z
    obtain ⟨u, s, v⟩ := H.shownX c G ch one e
    have q : (A.map fun m => (Mo.items m).countP cl).sum = (A.reverse.flatMap Mo.items).countP cl := by rw [countP_flatMap, map_reverse, sum_reverse]; rfl
    suffices (A.reverse.flatMap Mo.items).countP cl ≤ m.2.2.past.countP cl by omega
    rcases cover A m B e z with b | ⟨w, mw, g⟩ | g
    · exact ((prefix_append ..).trans (v b)).sublist.countP_le
    · rcases prefix_or_prefix_of_prefix u (prefix_append _ _) with ⟨t, f⟩ | f; swap; exact f.sublist.countP_le
      rw [← f] at s ⊢; rw [countP_append, countP_eq_zero.2 fun y (mt : y ∈ t) cy => ?_]; exact Nat.le_refl _
      have := (pairwise_append.1 (pairwise_append.1 s).1).2.2 w mw y mt; have := g y cy; omega
    · have f : ∀ l : List (Mo W), (∀ a ∈ l, a.items.countP cl = 0) → (l.reverse.flatMap Mo.items).countP cl = 0 := fun l h =>
        countP_eq_zero.2 fun y my => let ⟨a, ma, k⟩ := mem_flatMap.1 my; countP_eq_zero.1 (h a (mem_reverse.1 ma)) y k
      cases j : A.find? (·.items.countP cl != 0) with
      | none => rw [f A (by simpa only [find?_eq_none, bne_iff_ne, ne_eq, Decidable.not_not] using j)]; exact Nat.zero_le _
      | some a =>
        obtain ⟨j', A, B', rfl, k⟩ := find?_eq_some_iff_append.1 j
        rw [reverse_append, flatMap_append, countP_append, f A (by simpa only [Bool.not_eq_true', bne_eq_false_iff_eq] using k)]
        exact (H.onceW c G ch one e (.inl (g a (by simp) (bne_iff_ne.1 j')))).sublist.countP_le
  refine Nat.le_trans ?_ a
  generalize Z.filter (·.ln au onl) = Y at ch
  induction Y with
  | nil => exact Nat.zero_le _
  | cons y Y ih =>
    have k := ch y (.head _)
    rw [flatMap_cons, flatMap_cons, countP_append, map_append, sum_append]
    exact Nat.add_le_add ((G.run _ k.1).1.home (home _ k.1)) (ih fun z m => ch z (.tail _ m))
/-- The outputs of the mined bundles are those pressed, and each is void with v = 0, on an own change address or has its line: a class co
    of outputs to others, pressed beside lines of cl, counts no more than the lines (payX bounds them). -/
theorem Fam.Ok.payN (ch : ∀ z ∈ Z.filter (·.ln au onl), KOn o P L (ps z) z) {vr cj} (lv : ∀ p ∈ L, LRun o P D ι cf R au vr k0 cj p) {co : Note W → Bool}
    (fit : ∀ p ∈ L, ∀ u ∈ (p.2.paid o p.1).zip p.2.lines, co u.1 = true → cl u.2 = true) (oth : ∀ n, co n = true → (n.pk ≠ zero o ∨ n.v ≠ 0) ∧ ∀ j, cj j = true → n.pk ≠ (pakV o au vr j).pk o P) :
    (∀ z ∈ Z.filter (·.ln au onl), ((ps z).1.acts false).map (svn o) = (F.mv z).outs) ∧ ((Z.filter (·.ln au onl)).flatMap fun z => (ps z).1.acts false).countP co ≤
      ((Z.filter (·.ln au onl)).flatMap fun z => (ps z).2.lines ++ (ps z).2.ext).countP cl := by
  refine ⟨fun z m => have r := (G.run _ (ch z m).1).1; (r.run.sees (cx c _) (H.body z (mem_filter.1 m).1).1 r.kl.whole (ch z m).2).2.1, ?_⟩
  have zp : ∀ (a : List (Note W)) (b : List (It W)), a.length = b.length → (∀ y ∈ a.zip b, co y.1 = true → cl y.2 = true) → a.countP co ≤ b.countP cl := fun a b l h => by
    have := countP_mono_left (l := a.zip b) (p := co ∘ Prod.fst) (q := cl ∘ Prod.snd) h
    rwa [← countP_map, ← countP_map, map_fst_zip (Nat.le_of_eq l), map_snd_zip (Nat.le_of_eq l.symm)] at this
  generalize Z.filter (·.ln au onl) = Y at ch
  induction Y with
  | nil => exact Nat.zero_le _
  | cons y Y ih =>
    have k := (ch y (.head _)).1; have pd := (G.run _ k).1.kl.paid
    obtain ⟨js, a, _⟩ := lv _ k
    simp only [pass, klive, all_cons, Bool.false_or, Bool.and_eq_true, beq_iff_eq, all_eq_true, any_eq_true] at a
    have := zp _ _ pd.1 (fit _ k); have := ih fun z m => ch z (.tail _ m)
    have : ((ps y).1.acts false).countP co ≤ ((ps y).2.paid o (ps y).1).countP co := by
      rw [Kx.paid, countP_filter]
      refine countP_mono_left fun n mn h => ?_
      simp only [h, Bool.true_and, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', any_eq_false, beq_iff_eq]
      have nc : ∀ g ∈ (ps y).2.chgs, ¬ g.n = n := fun g mg e => let ⟨_, j, _, u, v⟩ := a.2.1 g mg; (oth n h).2 j u (e ▸ v)
      refine ⟨nc, (oth n h).1.elim id fun v z => ?_⟩
      have := a.2.2.2.2.2.2.2.1 n mn; simp only [z, v, Bool.or_eq_true, any_eq_true, beq_iff_eq, bne_self_eq_false, Bool.false_eq_true, or_false] at this
      exact let ⟨g, mg, e⟩ := this; nc g mg e
    simp only [flatMap_cons, countP_append]; omega
omit c H in
/-- the premise fit of payN follows from checks 171, 181 and 213, if a line that describes an output of the class co and carries the date of its press is of the class cl -/
theorem KLog.fit {co : Note W → Bool} (law : ∀ p ∈ L, ∀ n ∈ p.1.acts false, ∀ y, R.fit n y = true → R.isL y = true → R.dt y = p.2.date → co n = true → cl y = true) :
    ∀ p ∈ L, ∀ u ∈ (p.2.paid o p.1).zip p.2.lines, co u.1 = true → cl u.2 = true := fun p m u mu h => by
  obtain ⟨v, mv, e⟩ := mem_map.1 (of_mem_zip mu).2; obtain ⟨mv, lk⟩ := mem_filter.1 mv
  have a := all_eq_true.1 (G.run p m).1.ok (213, p.2.ms.all fun m => R.isL m.2.1.2 == !m.2.2.look) (by simp only [krule, mem_cons, true_or, or_true])
  have b := all_eq_true.1 (G.run p m).1.ok (181, p.2.ms.all fun m => R.dt m.1.2 ≤ p.2.date && m.items.all (R.dt · == p.2.date)) (by simp only [krule, mem_cons, true_or, or_true])
  exact law p m _ (mem_filter.1 (of_mem_zip mu).1).1 _ ((G.run p m).1.kl.paid.2 u mu) (e ▸ (beq_iff_eq.1 (all_eq_true.1 a v mv)).trans lk)
    (e ▸ beq_iff_eq.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 (all_eq_true.1 b v mv)).2 _ (.head _))) h
/-- payX, payN and fit together: the mined bundles of the line hold at most n outputs of the class co -/
theorem Fam.Ok.pay (ch : ∀ z ∈ Z.filter (·.ln au onl), KOn o P L (ps z) z) (one : OneX o P L x Z) {n vr cj} (lv : ∀ p ∈ L, LRun o P D ι cf R au vr k0 cj p) (home : ∀ p ∈ L, Home R cl x p.2)
    (duty : ∀ p ∈ L, ∀ m ∈ p.2.ms, R.kx m.1.2 = x → m.items.countP cl ≠ 0 → m.2.2.past.countP cl + m.items.countP cl ≤ n)
    (cover : ∀ A m B, (Z.filter (·.ln au onl)).flatMap ((ks R D F ps).mx x) = A ++ m :: B → (Mo.items m).countP cl ≠ 0 → m.2.2.base = zero o ∨
      (∃ w ∈ m.2.2.past, ∀ y, cl y = true → R.dt w < R.dt y) ∨ ∀ a ∈ A, (Mo.items a).countP cl ≠ 0 → R.nm m.1.2 < R.nm a.2.1.2 + R.r0) {co : Note W → Bool}
    (law : ∀ p ∈ L, ∀ n ∈ p.1.acts false, ∀ y, R.fit n y = true → R.isL y = true → R.dt y = p.2.date → co n = true → cl y = true)
    (oth : ∀ n, co n = true → (n.pk ≠ zero o ∨ n.v ≠ 0) ∧ ∀ j, cj j = true → n.pk ≠ (pakV o au vr j).pk o P) :
    (∀ z ∈ Z.filter (·.ln au onl), ((ps z).1.acts false).map (svn o) = (F.mv z).outs) ∧ ((Z.filter (·.ln au onl)).flatMap fun z => (ps z).1.acts false).countP co ≤ n :=
  have g := H.payN c G ch lv (G.fit law) oth; ⟨g.1, Nat.le_trans g.2 (H.payX c G ch one home duty cover)⟩
omit c H G in
variable (F R k0 L au onl Z) in
/-- met: files the root key, or spends a change that every press of a bundle met names -/
inductive Found : WB W → Prop
  | root {z} : k0 R.root ∈ F.dks z → Found z
  | step {y z} : Found y → y ∈ Z.filter (·.ln au onl) → (∀ p, KOn o P L p y → ∃ g ∈ p.2.chgs, g.n ∈ (F.mv z).ins) → Found z
/-- From the log premise (KLog), the family premise (Fam.Ok) and i: every mined bundle of the line is met -/
theorem Fam.Ok.reachX (i : ∀ t, IsD ι (F.N t)) (t : Nat) : ∀ z ∈ Z.filter (·.ln au onl), z.t = t → Found R au k0 F Z onl L z := by
  induction t using Nat.strongRecOn with | _ t ih =>
  rintro z m rfl
  exact (H.findX c G i m).elim .root fun ⟨y, my, lt, g⟩ => .step (ih _ lt y my rfl) my g
omit c H G in
/-- payX on bytes (bytesQuad gives WitClean), for windows that end at the origin or below the class's date. Y: the mined bodies with the txid of a logged press, in chain order; ps: any choice of such a press. -/
theorem payBytes {net chid pk Kp' a ι} {P : Par} {v : Nat → DummyByteSlot.Dial ι} (k : DummyByteSlot.DialOk P v) {Sg ch D D2 cf R au vr cj k0 onl} {L : List (Kp W4)}
    (w : WitClean (DummyByteSlot.famQ net chid pk Kp' a k) Sg ch D D2) (G : KLog (opsQuadK net chid pk Kp') ι cf R true P D Sg au k0 onl L) {x n} {cl : It W4 → Bool} {co : Note W4 → Bool}
    (B : ∀ p ∈ L, ∀ p' ∈ L, ∀ b b', (x, b) ∈ p.2.orgs → (x, b') ∈ p'.2.orgs → b = b') {ps : Body W4 → Kp W4} :
    let o := opsQuadK net chid pk Kp'; let Y := (bodies (ch.map (·.1))).filter fun b => L.any (·.1.hd.m o P == b.m o P)
    (∀ b ∈ Y, ps b ∈ L ∧ (ps b).1.hd.m o P = b.m o P) → (∀ p ∈ L, LRun o P D ι cf R au vr k0 cj p ∧ Home R cl x p.2 ∧ ∀ m ∈ p.2.ms, R.kx m.1.2 = x → m.items.countP cl ≠ 0 →
      m.2.2.past.countP cl + m.items.countP cl ≤ n ∧ (m.2.2.base = zero o ∨ ∃ u ∈ m.2.2.past, ∀ y, cl y = true → R.dt u < R.dt y)) →
    (∀ p ∈ L, ∀ u ∈ (p.2.paid o p.1).zip p.2.lines, co u.1 = true → cl u.2 = true) → (∀ n, co n = true → (n.pk ≠ zero o ∨ n.v ≠ 0) ∧ ∀ j, cj j = true → n.pk ≠ (pakV o au vr j).pk o P) →
    (Y.flatMap fun b => (ps b).1.acts false).countP co ≤ n ∧ (Y.flatMap fun b => (ps b).2.lines ++ (ps b).2.ext).countP cl ≤ n := by
  intro o Y h u fit oth
  obtain ⟨F, Z, lv, vs, M, _, c, i, e, H, _⟩ := DummyByteSlot.witBytes k w
  have f : Y = (Z.filter (·.ln au onl)).map (·.b) := by
    simp only [Y, ← e, filter_map]; congr 1
    exact filter_congr fun z m => Bool.eq_iff_iff.2 (by rw [(H.khas c G m).1]; simp only [Function.comp, any_eq_true, beq_iff_eq]; rfl)
  have cq : ∀ z ∈ Z.filter (·.ln au onl), KOn o P L (ps z.b) z := fun z m => h _ (f ▸ mem_map_of_mem m)
  have g := H.payX c G cq (H.oneX c i (fun p m => (G.run p m).1) B) (fun p m => (u p m).2.1) (fun p m y a b d => ((u p m).2.2 y a b d).1) fun A m B e z => by
    obtain ⟨y, my, t⟩ := mem_flatMap.1 (e ▸ mem_append_right _ (.head _) : m ∈ _); obtain ⟨t, hx⟩ := mem_filter.1 t
    exact ((u _ (cq y my).1).2.2 m t (beq_iff_eq.1 hx) z).2.imp_right .inl
  rw [f, flatMap_map, flatMap_map]
  exact ⟨Nat.le_trans (H.payN c G cq (fun p m => (u p m).1) fit oth).2 g, g⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.payBytes
#print axioms LedgerRules.Safe.Fam.Ok.payX
#print axioms LedgerRules.Safe.Fam.Ok.payN
#print axioms LedgerRules.Safe.Fam.Ok.pay
#print axioms LedgerRules.Safe.Fam.Ok.reachX
#print axioms LedgerRules.Safe.LRun.fee
