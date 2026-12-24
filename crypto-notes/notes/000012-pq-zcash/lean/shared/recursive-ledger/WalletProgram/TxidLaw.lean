import WalletProgram.HeldSentThin
import WalletProgram.PlanFileLaws
/-! LawC.txid on linkK. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
def LawTx {N : HushGames.Net} {E : ConsentProgram.Env} (L : ConsentProgram.Link N E) (S : ConsentProgram.Read (N := N) (E := E)) (U : Univ L.prog) : Prop :=
  ∀ {g k c p}, U.host g k → U.ch c → ConsentProgram.Born S g k c → U.plan k p → (∃ g' c', U.ch c' ∧ ∀ i ∈ E.ins p, ∃ z ∈ ConsentProgram.chOf L S g' c', ∃ n ∈ E.scan k z.2, E.nid n = i) →
    let K := ∃ y ∈ ConsentProgram.keptOf L S g k c, E.txid p ∈ E.txids y.2; (K → L.up (E.txid p) ∈ mined c) ∧ (L.up (E.txid p) ∈ mined (c.take (c.length - g.born)) → K)
variable {cf : Conf} {X : Xt} {st : Bool} {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp)
include t t'
theorem txid_gives : OnceLinks.Gives (fun _ Y => .join [heldC cf X st F sp Y, planC cf X st F sp Y]) fun _ => LawTx (linkK cf X st) (readK cf X st) :=
  ⟨fun _ Y => .join (by simp [heldC_wf t, planC_wf t']), fun G ms a _ s gd g k c p h u B pl ⟨g', c', u', fr⟩ => by
  have i := of_in G ms; have s1 := s.of_join (.head _); have s2 := s.of_join (.tail _ (.head _)); obtain _ | ⟨b0, c⟩ := c; · cases st <;> exact ⟨nofun, by simp [mined]⟩
  have H := has (g := g) t i s1 gd h u; have K := clean t' s2 gd; have fm := firm t' i s2 gd pl; simp only [kept_iff t gd.ncL H]
  have sb {xs B x} (m : x ∈ (thin cf k xs B).txs.map (·.1)) : x ∈ txids B ∧ x ∈ txids (if st then thin cf k xs B else B) :=
    have : x ∈ txids B := mem_append_left B.own ((filter_sublist.map _).subset m); ⟨this, by cases st; exact this; exact mem_append_left _ m⟩
  refine ⟨fun ⟨_, ⟨b, r, sf, e⟩, m⟩ => ?_, fun m => ?_⟩
  · have T0 := ((kept_true t' i s2 gd (e := g) (k := k) u).1 _ (ch_eq _ ▸ mem_chG.2 ⟨b, r, sf, rfl⟩)).1; have T := T0.1 (Pl.txid cf p); subst e; cases st; exact T m
    refine (mem_append.1 m).elim (T <| sb · |>.1) fun m => ?_; obtain ⟨y, v, e⟩ := mem_map.1 m; obtain ⟨v, w⟩ := mem_filter.1 v
    exact T (e ▸ T0.2 y v (bne_iff_ne.1 (Bool.and_eq_true_iff.1 w).1))
  obtain ⟨b, v, m1⟩ := mem_flatMap.1 m; obtain ⟨w1, w2, e0⟩ := append_of_mem v; have sf := take_append_drop ((b0 :: c).length - g.born) (b0 :: c); have ln := congrArg length e0
  rw [e0, append_assoc, cons_append] at sf; have lo := congrArg length sf; generalize w2 ++ _ = r at sf lo; replace sf : b :: r <:+ b0 :: c := ⟨_, sf⟩
  obtain ⟨_, _, _, _, Gr, -, d⟩ := gr t' i s2 gd (suf_ch u sf); have m2 := (has_iff (B := a.B) t' d (suf_ch u sf)).1 m1
  cases hp : Pl.plan p with
  | some y =>
    obtain ⟨z, _, _, -, z1, z2⟩ := (tip_has K Gr fm m2).1 y hp; obtain ⟨l, e, q⟩ := OnceLinks.bodies_eq t.tie d; cases (cons.inj e).1
    have S := H.shp sf fun z => by have := (blank (ks := k) (b := b) z).2.2.2; simp only [length_take, length_append, length_cons] at ln lo; omega
    obtain ⟨x, x1, x2⟩ := ((H.led.blk sf).2.1 z.b).1 (q ▸ z1); have R := S.real x x1; have e : z.b.m cf.d.o cf.d.P = Pl.txid cf p := by rw [Pl.txid, hp, ← z2]
    refine ⟨_, ⟨b, r, sf, rfl⟩, ?_⟩; cases st
    · obtain ⟨w, w1, w2, -⟩ := (S.txs _ _).2 ⟨x, x1, R.2.2.resolve_right fun n => (by rw [n.1] at x2; cases x2), rfl, rfl⟩; exact mem_append_left _ (mem_map.2 ⟨w, w1, w2.trans ((R.1 _ x2).2.2.trans e)⟩)
    · obtain ⟨w, w1, w2⟩ := mem_map.1 ((S.bd _).2 ⟨x, x1, .inl x2⟩); obtain ⟨_, _, -, -, -, _, _, _, _, _, _, _, bd⟩ := pl; have o := (build_firm (cf := cf.for _ _) bd).2.2; rw [hp, Option.all_some, z2] at o
      exact mem_append_right _ (mem_map.2 ⟨w, mem_filter.2 ⟨w1, by rw [w2, Bool.and_eq_true, bne_iff_ne]; exact ⟨(R.1 _ x2).1, o⟩⟩, w2 ▸ e⟩)
  | none =>
    obtain ⟨x, x1, x2⟩ := fm.free hp; obtain ⟨j, x2⟩ := exists_mem_of_ne_nil _ x2; obtain ⟨_, _, _, _, Gr, -⟩ := gr t' i s2 gd u
    obtain ⟨z, z1, z2, z3⟩ := (in_chain K Gr (by obtain ⟨w, e⟩ := sf; obtain ⟨_, q⟩ := gOf_app (cf := cf) (X := X) (c := b :: r) w; rw [← e, q]; exact mem_append_right _ mem_cons_self) fm m2).2 x x1
    obtain ⟨e, e1, e2, e3⟩ := H.led.sec z (by rw [(gOf_eq _).2.2] at z1; show z ∈ flatMap _ (lblks _ X.b0.par _ _); rw [t.fit.b0]; exact z1); have ji : j ∈ e.2.2.ins := e3 ▸ (z2 ▸ x2 : j ∈ ids _); have jc := H.led.src e e1 ji
    obtain ⟨_, w, n, n1, n2⟩ := fr (.ofNat j) (mem_append_right _ (mem_flatMap.2 ⟨x, Option.mem_toList.2 x1, by obtain ⟨_, v, rfl⟩ := mem_map.1 x2; exact mem_map_of_mem v⟩))
    obtain ⟨_, _, sf', rfl⟩ := mem_chG.1 (ch_eq _ ▸ w); obtain _ | ⟨b', c'⟩ := c'; simp at sf'
    have H' := has (g := g') t i s1 gd h u'; obtain ⟨_, y, v, y1, ⟨_, -, -, v1, -⟩, v2⟩ := xs_fnd t gd.ncL H' sf' n (mem_append_right _ n1); have v1 := v1.trans n2; have y1 := mem_of_getElem? y1
    suffices ∃ v ∈ fnd (N := netW cf X) (OnceLinks.fK _ y) (evs (N := netW cf X) (b0 :: c)), v.2 = .inr j by
      obtain ⟨v, v1, v2⟩ := this; exact ⟨_, ⟨_, _, (mem_evs.1 e1).1, rfl⟩, (sb ((e2.trans z3) ▸ (hit_kept t gd.ncL H B e1 y1 v1 (v2 ▸ contains_iff_mem.2 ji)).2)).2⟩
    rcases OnceLinks.fnd_cases v2 with ⟨_, q1, _, q2, rfl⟩ | ⟨j', -, q, -, w⟩
    · obtain ⟨_, y2, rfl⟩ := mem_map.1 y1; exact ((H.led.tag _ jc).2 _ ((show Note.cm _ _ = _ from v1) ▸ (OnceLinks.raw_ok t.lane.num.2 H'.led (H'.kc _ y2) q1 (OnceLinks.nt_raw q2)).2.2.1)).elim
    obtain rfl : j = j' := by rw [← (H.led.tag _ jc).1, ← v1, q, (H'.led.tag _ (OnceLinks.coin_in w)).1]
    obtain ⟨f, f1, m, f2, f3, rfl⟩ := w
    obtain ⟨_, _, _, a1, a2, a3⟩ := H'.led.fil f f1 m f2
    obtain ⟨f', w1, w2⟩ := mem_flatMap.1 jc; obtain ⟨m', w2, w3⟩ := OnceLinks.c0_mem w2; obtain ⟨_, _, _, b1, b2, b3⟩ := H.led.fil f' w1 m' w2
    have := Lane.id_binds K.lk.nc a2 b2 a1 (w3 ▸ b1); rw [a3, b3] at this
    exact ⟨_, mem_fnd.2 ⟨f', w1, mem_append_right _ (mem_map_of_mem (mem_filter.2 ⟨w2, Option.some.inj this ▸ f3⟩))⟩, congrArg _ w3⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.txid_gives
