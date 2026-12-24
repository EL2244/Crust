import PrunedLedger.TokenJoinedGame
import PrunedLedger.TokenForgeryJoin
import PrunedLedger.LinkedDerivedAccounts
namespace PrunedLedger.M.ForgeryGame
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {G : Tokens} {Q : Kem} {dc U n : Nat} {X Y : Type} [DecidableEq X]
  [DecidableEq Y] {enc : X ⊕ Y → List Nat} {un : Y → Option (Nat × X × Nat)} {sd : Fin U → Fin n}
structure IW (T H S G) (enc : X ⊕ Y → List Nat) (un : Y → Option (Nat × X × Nat)) (sd : Fin U → Fin n) (s : St U X Y)
    (u : List (Fin U × X × Op)) (e : List (Fin U × X × List Nat)) (g : List (Fin U × Y)) : Prop where
  e1 : e = s.used.map fun v => (v.1, v.2, pubs H S G enc sd v.1 v.2)
  e2 : ∀ v ∈ s.used, (v.1, v.2, .pub) ∈ u
  u : ∀ v ∈ u, v.2.2 = .pub ∨ (∃ b, v.2.2 = .strip b ∧ (v.1, v.2.1, b) ∈ s.cut) ∨
    ∃ r ∈ s.log, (r.Signs H ∧ r.R.m = 0) ∧ v.2.2 = LinkedTokens.op T H r.toRq ∧ r.R.key = ((real H enc (sd v.1)).key v.2.1).pair H S
  g : ∀ v ∈ g, un v.2 = none ∨ ∃ c ∈ s.cards, c.a = v.1 ∧ c.mac = v.2
  l : ∀ r ∈ s.log, r.a ∉ s.cor → ∃ c ∈ s.cards, c.a = r.a ∧ c.mac = r.mac
theorem IW.use {s u e g} (i : IW T H S G enc un sd s u e g) (a x) : IW T H S G enc un sd { s with used := (a, x) :: s.used }
    ((a, x, .pub) :: u) ((a, x, pubs H S G enc sd a x) :: e) g :=
  ⟨congrArg _ i.e1, List.forall_mem_cons.2 ⟨.head _, fun v m => .tail _ (i.e2 v m)⟩, List.forall_mem_cons.2 ⟨.inl rfl, i.u⟩, i.g, i.l⟩
theorem IW.aux {s u e g} (i : IW T H S G enc un sd s u e g) (a) {y} (q : un y = none) : IW T H S G enc un sd s u e ((a, y) :: g) :=
  ⟨i.e1, i.e2, i.u, List.forall_mem_cons.2 ⟨.inl q, i.g⟩, i.l⟩
theorem rawW (B : AdvW U X Y) : ∀ s u e g, IW T H S G enc un sd s u e g →
    ¬ (playW T H S G Q enc un sd B s).1.Sound T H S G dc enc sd (playW T H S G Q enc un sd B s).2.1 →
    forges H S G enc sd (B.raw T H S G Q dc enc un u e s.cor) u g s.cor := by
  induction B with
  | out d o f =>
    intro s u e g i w
    simp only [AdvW.raw]; split
    · rename_i p b η m t q
      have a := List.find?_some q
      have := (List.pair_mem_product.1 (List.mem_of_find?_eq_some q)).1
      rw [i.e1] at this; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 this
      have a := of_decide_eq_true a
      exact decide_eq_true ⟨a.1, i.e2 v hv, a.2.1, a.2.2.1, by cases b <;> exact a.2.2.2⟩
    rename_i q
    refine absurd ⟨i.l, fun C t mt A z mz _ nl => ?_⟩ w
    simp only [playW] at C mt nl ⊢
    obtain ⟨n1, n2⟩ := not_or.1 nl
    obtain ⟨v, hv, k⟩ := List.mem_map.1 (not_not.1 n1)
    rw [List.mem_filter, decide_eq_true_eq] at hv
    have key : ∀ b η m τ, (b, η, m, τ) ∈ cands T H dc d → b = decide ((T.row t.h).file = .Eo) →
        vf H S G b (if b then z.tk else z.vk) η m τ → ∃ r ∈ s.log, (r.Signs H ∧ r.R.m = 0) ∧ r.R.key = (z.vk, z.tk) ∧ m ∈ (LinkedTokens.op T H r.toRq).log b := by
      intro b η m τ c hb vr
      by_contra no
      refine List.find?_eq_none.1 q (_, b, η, m, τ) (List.pair_mem_product.2 ⟨i.e1 ▸ List.mem_map_of_mem hv.1, c⟩)
        (decide_eq_true ⟨hv.2, fun x => ?_, fun y x e1 e2 l => ?_, ?_⟩)
      · rcases i.u _ x with x | ⟨b', x, x'⟩ | ⟨r, -, -, x, -⟩ <;> cases x
        refine n2 ?_
        split <;> exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨x', by simp [*]⟩, k⟩
      · rcases i.u _ x with x | ⟨b', x, -⟩ | ⟨r, a, c, x, x'⟩ <;> rw [x] at l
        exacts [(nomatch l), (nomatch l), no ⟨r, a, c, by rw [x', e1, e2]; exact k, l⟩]
      · obtain ⟨k1, k2⟩ := Prod.mk.inj k
        rw [← k1, ← k2] at vr; cases b <;> exact vr
    have mr : ∀ r ∈ s.log, r.Signs H → r.R ∈ s.runs H := fun r a b =>
      List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true b⟩)
    split <;> rename_i fe
    · intro w cc k mk x mx vr
      obtain ⟨r, a, b, c, l⟩ := key true z.η _ x (List.mem_flatMap.2 ⟨t, mt, List.mem_flatMap.2 ⟨z, mz,
        List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mk, List.mem_map.2
          ⟨x, mx, rfl⟩⟩)⟩⟩) (by simp [fe]) vr
      refine ⟨_, mr r a b.1, congrArg Prod.snd c, ?_⟩
      by_cases o : (T.rowOf r.R.eff).file = .Eo <;> simp [LinkedTokens.op, Op.log, eo, o] at l
      rw [b.2, l]
    · intro w mw vr
      obtain ⟨r, a, b, c, l⟩ := key false 0 _ z.sig (List.mem_flatMap.2 ⟨t, mt, List.mem_flatMap.2 ⟨z, mz,
        List.mem_append_left _ (List.mem_map.2 ⟨_, mw, rfl⟩)⟩⟩) (by simp [fe]) vr
      refine ⟨_, mr r a b.1, congrArg Prod.fst c, ?_⟩
      by_cases o : (T.rowOf r.R.eff).file = .Eo <;> simp [LinkedTokens.op, Op.log, eo, o] at l
      simp [Press.gives, o, ← l, Call.val]
  | pub a x k ih => exact fun s u e g i => ih _ _ _ _ _ (i.use a x)
  | strip a x b k ih => exact fun s u e g i => ih _ { s with cut := (a, x, b) :: s.cut } _ _ _ ⟨i.e1, fun v m => .tail _ (i.e2 v m),
      List.forall_mem_cons.2 ⟨.inr (.inl ⟨b, rfl, .head _⟩), fun v m => (i.u v m).imp_right
        (.imp_left fun ⟨b, p, q⟩ => ⟨b, p, .tail _ q⟩)⟩, i.g, i.l⟩
  | part a y k ih =>
    intro s u e g i w
    by_cases q : un y = none <;> simp only [playW, AdvW.raw, q, if_true, if_false] at w ⊢
    exacts [ih _ _ _ _ _ (i.aux a q) w, ih _ _ _ _ _ i w]
  | corrupt a k ih =>
    exact fun s u e g i => ih _ { s with cor := a :: s.cor } _ _ _
      ⟨i.e1, i.e2, i.u, i.g, fun r m c => i.l r m fun q => c (.tail _ q)⟩
  | enrol c k ih =>
    intro s u e g i w
    have j := i.use c.a c.x
    simp only [playW, AdvW.raw, forges] at w ⊢
    split at w <;> rename_i q
    · rw [if_pos q.1, forges, if_pos (by exact q.2)]
      have j := j.aux c.a q.1
      exact ih _ { s with used := (c.a, c.x) :: s.used, cards := c :: s.cards } _ _ _ ⟨j.e1, j.e2, j.u, List.forall_mem_cons.2 ⟨.inr ⟨c, .head _, rfl, rfl⟩, fun v m =>
        (j.g v m).imp_right fun ⟨c, a, b⟩ => ⟨c, .tail _ a, b⟩⟩, fun r m n => let ⟨c, a, b⟩ := j.l r m n; ⟨c, .tail _ a, b⟩⟩ w
    · split <;> rename_i p
      · rw [forges, if_neg (by exact fun x => q ⟨p, x⟩)]; exact (ih _ _ _ _ _ (j.aux c.a p) w :)
      · exact (ih _ _ _ _ _ j w :)
  | press r k ih =>
    intro s u e g i w
    have j := i.use r.a r.x
    simp only [playW, AdvW.raw, forges, Bool.or_eq_true, decide_eq_true_eq] at w ⊢
    refine or_iff_not_imp_left.2 fun no => ?_
    split at w <;> rename_i q
    swap; · rw [if_neg (by exact q)]; exact (ih _ _ _ _ _ j w :)
    rw [if_pos (by exact q)]
    have j' : IW T H S G enc un sd { s with used := (r.a, r.x) :: s.used, log := r :: s.log } _ _ _ := ⟨j.e1, j.e2,
      fun v m => (j.u v m).imp_right (.imp_right fun ⟨r, a, b⟩ => ⟨r, .tail _ a, b⟩), j.g, List.forall_mem_cons.2
        ⟨fun n => (j.g _ (not_not.1 fun x => no ⟨n, x, q.1⟩)).resolve_left (by simp [q.2.1]), j.l⟩⟩
    by_cases p : r.Signs H
    · rw [if_pos p] at w ⊢
      exact ih _ { s with used := (r.a, r.x) :: s.used, log := r :: s.log } _ _ _ ⟨j'.e1, fun v m => .tail _ (j'.e2 v m),
        List.forall_mem_cons.2 ⟨.inr (.inr ⟨r, .head _, ⟨p, q.2.2.2.1.2⟩, rfl, q.2.2.2.2⟩), j'.u⟩, j'.g, j'.l⟩ w
    · rw [if_neg p] at w ⊢; exact (ih _ _ _ _ _ j' w :)
variable (T H S G Q enc un sd) in
def St.Ok (s : St U X Y) : Prop :=
  (∀ c ∈ s.cards, c.Ok T H enc un (pubs H S G enc sd c.a c.x) ((real H enc (sd c.a)).aux c.part)) ∧
  ∀ r ∈ s.log, r.Ok T H Q un (pubs H S G enc sd r.a r.x)
theorem play_ok (B : AdvW U X Y) : ∀ s, s.Ok T H S G Q enc un sd → (playW T H S G Q enc un sd B s).1.Ok T H S G Q enc un sd := by
  induction B with
  | out => exact fun _ => id
  | pub _ _ _ ih | strip _ _ _ _ ih | part _ _ _ ih | corrupt _ _ ih => exact fun s i => ih _ _ i
  | enrol c k ih =>
    intro s i; simp only [playW]; split
    exacts [ih _ _ ⟨List.forall_mem_cons.2 ⟨And.right ‹_›, i.1⟩, i.2⟩, ih _ _ i]
  | press c k ih =>
    intro s i; simp only [playW]; split
    exacts [ih _ _ ⟨i.1, List.forall_mem_cons.2 ⟨And.right ‹_›, i.2⟩⟩, ih _ _ i]
theorem Card.Ok.enrols {c : Card U X Y} (k : c.Ok T H enc un (pubs H S G enc sd c.a c.x) ((real H enc (sd c.a)).aux c.part)) :
    c.A.thr = 1 ∧ c.π = 0 ∨ Enrols T H S (sd c.a) c.A c.π := k.2.imp (fun a => ⟨a.2.2.1, a.2.2.2.2.2⟩) fun ⟨a, b, d⟩ => by
  simp only [pubs, real, kids, dev, under, a, b] at d; exact d
theorem theft (hT : T.Ok) (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) {s : St U X Y} (k : s.Ok T H S G Q enc un sd) {d o f}
    (w : s.Theft T H S G dc enc sd d o f) : ¬ s.Sound T H S G dc enc sd d := by
  rintro ⟨s1, s2⟩
  obtain ⟨C, ⟨a, b, x, m, c, sf, no⟩ | ⟨r, m, n, w⟩⟩ := w
  · refine no (upTo_iff.1 (LedgerResults.owners_derived_chain hT H S G dc hl d _ (fun r => (s.world H S enc sd).Lost r.file) o f)
      (C.mono ?_) ⟨a, fun R q => ?_, List.forall_mem_singleton.2 b⟩ x m c ⟨sf, fun t q e => e ▸ s2 (C.mono ?_) t q _⟩)
    · intro y; simp only [St.runs, St.calls, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_singleton, List.mem_cons]
      rintro ((q | ⟨_, ⟨r, q, rfl⟩, p⟩) | ⟨_, q, p⟩)
      exacts [.inl (.inl q), .inl (.inr (.inl ⟨r, q.1, .inr p⟩)), .inr (by simp at q; exact q ▸ p)]
    · obtain ⟨r, p, rfl⟩ := List.mem_map.1 q
      rw [List.mem_filter, decide_eq_true_eq] at p
      exact ⟨(k.2 r p.1).2.1.1, p.2, (k.2 r p.1).2.1.2.2⟩
    · intro; simp [DChain.all]; tauto
  have C : Clean H (s.calls T H) := C.mono (by intro; simp; tauto)
  have cc : ∀ c ∈ s.cards, c.A.calls H ⊆ s.calls T H := fun c q _ p => List.mem_append_right _ (List.mem_flatMap.2 ⟨c, q, p⟩)
  have card : ∀ r ∈ s.log, r.a ∉ s.cor → ∃ c ∈ s.cards, c.a = r.a ∧ c.A.avk H = (r.R.pol H).avk H ∧ c.x = r.x ∧ c.π = r.π :=
    fun r m n => let ⟨c, a, b, e⟩ := s1 r m n
      ⟨c, a, b, (Prod.mk.inj (Option.some.inj ((k.1 c a).1.symm.trans (e ▸ (k.2 r m).1)))).imp_right Prod.mk.inj⟩
  obtain ⟨c, q, e1, e2, e3, e4⟩ := card r m n
  rcases w with ⟨r', m', a, b, ne⟩ | no
  · obtain ⟨c', q', f1, f2, -, f4⟩ := card r' m' (a ▸ n)
    have v := f2.trans (b.trans e2.symm)
    have t : c'.A.thr = c.A.thr := congrArg Pol.thr (Pol.eq C (fun _ p => cc c' q' (.tail _ (List.mem_append_left _
      (List.mem_append_left _ p)))) (fun _ p => cc c q (.tail _ (List.mem_append_left _ (List.mem_append_left _ p)))) v)
    rcases (k.1 c q).enrols with g | g <;> rcases (k.1 c' q').enrols with g' | g'
    · omega
    · have := g'.2.1; omega
    · have := g.2.1; omega
    · rw [f1, a, ← e1] at g'
      exact ne (f4 ▸ e4 ▸ owners_enrol_eq (C.mono (List.append_subset.2 ⟨cc c' q', cc c q⟩)) g' g v)
  · have rc : r.R.calls T H ⊆ s.calls T H := fun _ p => List.mem_append_left _ (List.mem_flatMap.2 ⟨r, m, .tail _ p⟩)
    have t := Pol.eq C (fun _ p => cc c q (.tail _ (List.mem_append_left _ (List.mem_append_left _ p))))
      (fun _ p => rc (List.mem_append_left _ (.tail _ (.tail _ p)))) e2
    refine no ⟨c, q, e1, ?_, t, ?_⟩
    · rw [(k.2 r m).2.2.2, ← e1, ← e3, ← e4]
      rcases (k.1 c q).2 with g | g
      · rw [g.2.2.2.1, g.2.2.2.2.2]; rfl
      · exact g.2.2.2.2.2.2.2.2.2.1
    · simpa using C.1 (.hv, [c.A.vr]) (cc c q (.tail _ (.tail _ (.head _)))) (.hv, [r.R.vr]) (rc (.head _)) (congrArg Pol.hv t)
end PrunedLedger.M.ForgeryGame
