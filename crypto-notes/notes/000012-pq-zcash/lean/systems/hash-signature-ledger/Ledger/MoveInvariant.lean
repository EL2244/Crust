import Ledger.HonestRunInvariant
import Ledger.HidingInvariant
/-! The invariant holds between moves, off Bad. -/
namespace PrunedLedger
open Hide
variable {P : Params} {U : Nat} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat}
  {tr : Tape U} {h : Hon U T} {B : Box} {σ σ' : Sg} {log : List (Ev U)} {Δ : List T}
local notation "E" => envT (U := U) S rs
theorem NoteOk.mono {ps ps' N} (s : ps ⊆ ps') (o : NoteOk P E ps N) : NoteOk P E ps' N :=
  ⟨o.1, o.2.imp_right fun ⟨e, m, g⟩ => ⟨e, s m, g⟩⟩
theorem Ev.Ok.mono {ps ps'} {ev : Ev U} (s : ps ⊆ ps') (o : ev.Ok P E ps) : ev.Ok P E ps' := by
  cases ev <;> first | exact o | exact NoteOk.mono s o | exact s o | exact ⟨s o.1, o.2⟩
theorem pre_get {α} {a b : List α} {p : Nat} {e} (s : a <+: b) (q : a[p]? = some e) : b[p]? = some e := by
  obtain ⟨c, rfl⟩ := s; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1, q]
theorem Ev.Of.mono {ps ps' tr'} {ev : Ev U} (s : ps <+: ps') (t : tr ⊆ tr') (o : ev.Of P E ps tr) : ev.Of P E ps' tr' := by
  cases ev
  case init | plan => trivial
  case address | corrupt => exact o.imp fun _ m => t m
  case opn | list => obtain ⟨x, r, g, m, a, b⟩ := o; exact ⟨x, r, g, t m, a.trans s, b⟩
  case release => obtain ⟨p, c, l, r, m, a, b⟩ := o; exact ⟨p, c, l, r, t m, pre_get s a, b⟩
  case job | jobS => obtain ⟨p, r, m, a⟩ := o; exact ⟨p, r, t m, pre_get s a⟩
theorem Rec.mono {fs fs' e Y} (s : fs ⊆ fs') (r : Rec P E fs e Y) : Rec P E fs' e Y :=
  ⟨r.eff, r.A.imp fun _ _ m => s m, r.pairs.imp fun _ _ m => ⟨s m.1, s m.2⟩, s r.cms⟩
theorem Fits.mono {R R' : T → Nat → Prop} (i : ∀ x v, R x v → R' x v) : ∀ {tr : Tape U} {ps}, Fits P E R tr ps → Fits P E R' tr ps
  | [], _, f => f
  | _ :: _, _, ⟨ps, f, a, b⟩ => ⟨ps, Fits.mono i f, a, fun l ts eo c e => have ⟨l', c, d⟩ := b l ts eo c e; ⟨l', c, d.imp i⟩⟩
theorem Inv.grow (I : Inv P E ω tr h B σ log) (x : σ.Ext ω Δ σ') {tr'} {h' : Hon U T} {B'} (evs : List (Ev U))
    (hΔ : ∀ y ∈ Δ, (∃ ev ∈ evs, y ∈ ev.terms P E) ∨ Stolen P E h'.plans tr' y) (t : tr ⊆ tr') (s : h.plans <+: h'.plans)
    (hev : ∀ ev ∈ evs, ev.Ok P E h'.plans ∧ ev.Of P E h'.plans tr' ∧ ∀ x ∈ ev.terms P E, ∃ v, (x, .w v) ∈ σ'.fs)
    (cor : ∀ a, .corrupt a ∈ evs ∨ a ∈ h.corrupt → a ∈ h'.corrupt) (cho : h.chosen ⊆ h'.chosen)
    (dis : ∀ a ∈ h'.chosen, a ∉ h'.corrupt) (nd : ∀ e ∈ h'.plans, e ∈ h.plans ∨ Dec E σ'.fs e)
    (new : ∀ e ∈ h'.plans, e ∈ h.plans ∨
      (∃ q z r, ((.plan e.a q z, r) ∈ tr' ∧ e.q.nums = q.nums) ∧ e.z = z.get E ∧ ∀ v, z = .chosen v → e.a ∈ h'.chosen) ∧
      (1 ≤ e.q.n ∧ e.q.n ≤ P.nmax ∧ e.q.vb.natAbs ≤ P.M) ∧ (PkOk E e.q.pks ∧ ∀ x ∈ e.q.outs, PkOk E x.1) ∧
      ∀ x ∈ e.q.ins, NoteOk P E h'.plans x.2 ∧ (x.2.pk, pkOf E e.a x.1) ∈ σ'.fs)
    (bs : B.s ⊆ B'.s) (rel : ∀ p Y an, Released tr' p Y an → Released tr p Y an ∨
      ∃ e, h'.plans[p]? = some e ∧ Rec P E σ'.fs e Y ∧ ∃ t, (Y.eff.a 0, 0, t) ∈ B'.s)
    (bv : ∀ x ∈ B'.v, x ∈ B.v ∨ (∃ p Y an, Released tr' p Y an ∧ ∃ j < Y.eff.c, x = Y.inst P an j) ∨
      ∀ w ∈ x.outs, w ∈ σ'.ans)
    (bs' : ∀ x ∈ B'.s, x ∈ B.s ∨ (∃ e ∈ h'.plans, ∃ j, ((e.op P E j).desc .h, .w x.1) ∈ σ'.fs ∧
      ((e.eff P E).tx .h, .w x.2.2) ∈ σ'.fs) ∨ x.1 ∈ σ'.ans)
    (sd : Fits P E (fun x v => (x, .w v) ∈ σ'.fs) tr h.plans → Fits P E (fun x v => (x, .w v) ∈ σ'.fs) tr' h'.plans) : Inv P E ω tr' h' B' σ' (evs ++ log) where
  good := x.1
  drawn y hy := (x.2.2.2 y hy).elim (fun m => (I.drawn y m).imp (fun ⟨ev, a, b⟩ => ⟨ev, List.mem_append_right _ a, b⟩)
      fun ⟨e, p, r, a, b, c⟩ => ⟨e, p, r, t a, pre_get s b, c⟩)
    fun m => (hΔ _ m).imp_left fun ⟨ev, a, b⟩ => ⟨ev, List.mem_append_left _ a, b⟩
  shown ev m := (List.mem_append.1 m).elim (hev ev) fun m => have ⟨a, b, c⟩ := I.shown ev m
    ⟨a.mono s.subset, b.mono s t, fun y hy => (c y hy).imp fun _ m => x.2.2.1 m⟩
  cor a m := cor a ((List.mem_append.1 m).imp_right (I.cor a))
  dis := dis
  z e m := (new e m).elim (fun m => have ⟨q, z, r, a, b, c⟩ := I.z e m; ⟨q, z, r, ⟨t a.1, a.2⟩, b, fun v g => cho (c v g)⟩) (·.1)
  nd e m := (nd e m).elim (fun m => have ⟨a, b, c, d, f⟩ := I.nd e m
    ⟨a, b, c, x.2.2.1 d, f.imp fun _ _ m => x.2.2.1 m⟩) id
  ins e m := (new e m).elim (fun m => have ⟨a, b, c⟩ := I.ins e m
    ⟨a, b, fun y hy => ⟨(c y hy).1.mono s.subset, x.2.2.1 (c y hy).2⟩⟩) (·.2)
  rel p Y an r := (rel p Y an r).elim (fun r => have ⟨e, a, b, u, c⟩ := I.rel p Y an r
    ⟨e, pre_get s a, b.mono x.2.2.1, u, bs c⟩) id
  bv y m := (bv y m).elim (fun m => (I.bv y m).imp (fun ⟨p, Y, an, ⟨a, b, c, r⟩, g⟩ => ⟨p, Y, an, ⟨a, b, c, t r⟩, g⟩)
    fun g w hw => x.2.1 (g w hw)) id
  bs y m := (bs' y m).elim (fun m => (I.bs y m).imp (fun ⟨e, a, j, b, c⟩ => ⟨e, s.subset a, j, x.2.2.1 b, x.2.2.1 c⟩)
    fun g => x.2.1 g) id
  said := sd (Fits.mono (tr := tr) (ps := h.plans) (fun _ _ m => x.2.2.1 m) I.said)
theorem rel_cons {m r p Y an} (nf : ∀ Y an, r ≠ .form Y an) (g : Released ((m, r) :: tr) p Y an) : Released tr p Y an := by
  obtain ⟨a, b, c, g⟩ := g
  rcases List.mem_cons.1 g with g | g
  · cases g; exact (nf _ _ rfl).elim
  · exact ⟨a, b, c, g⟩
theorem Inv.idle (I : Inv P E ω tr h B σ log) (x : σ.Ext ω [] σ') (m) {r} (nf : ∀ Y an, r ≠ .form Y an)
    (sd : ∀ l, r = .words l → ∃ a k N ch, m = .credit a k N ch) :
    Inv P E ω ((m, r) :: tr) h B σ' log :=
  I.grow x [] nofun (fun _ => .tail _) (List.prefix_refl _) nofun (fun _ g => g.resolve_left nofun) (fun _ g => g) I.dis (fun _ => .inl)
    (fun _ => .inl) (fun _ g => g) (fun _ _ _ g => .inl (rel_cons nf g)) (fun _ => .inl) (fun _ => .inl)
    fun f => ⟨_, f, by
      cases r with
      | words l => obtain ⟨_, _, _, _, rfl⟩ := sd l rfl; rfl
      | _ => cases m <;> rfl,
      fun l _ _ c e => by obtain ⟨_, _, _, _, rfl⟩ := sd l c; cases e⟩
theorem Sg.Ext.rfl (g : σ.Good ω) : σ.Ext ω Δ σ := ⟨g, fun _ h => h, fun _ h => h, fun _ => .inl⟩
theorem Sg.Ext.nil {a b c : Sg} (h : a.Ext ω [] b) (g : b.Ext ω Δ c) : a.Ext ω Δ c :=
  Sg.Ext.trans ⟨h.1, h.2.1, h.2.2.1, fun x m => (h.2.2.2 x m).imp_right nofun⟩ g
theorem payee_ok (x : Payee U) : PkOk E (x.get E) := by cases x; exacts [.inr ⟨_, _, rfl⟩, .inl trivial]
theorem Inv.name (hP : P.Ok) (I : Inv P E ω tr h B σ log) (x : NoteName) : NoteOk P E h.plans (x.get P E h) := by
  have z : NoteOk P E h.plans .zero := ⟨.inl trivial, .inl ⟨trivial, trivial⟩⟩
  cases x with
  | plain N => exact ⟨.inl trivial, .inl ⟨trivial, trivial⟩⟩
  | change p fee =>
    simp only [NoteName.get]
    cases q : h.plans[p]? with
    | none => exact z
    | some e =>
      have m := List.mem_of_getElem? q
      exact ⟨(I.ins e m).2.1.1, .inr ⟨e, m, .inr ⟨fee, change_eq hP (I.ins e m).1.1 fee⟩⟩⟩
  | out p i =>
    simp only [NoteName.get]
    cases q : h.plans[p]? with
    | none => exact z
    | some e =>
      have m := List.mem_of_getElem? q
      simp only [Option.bind_some, Entry.out]
      cases o : e.q.outs[i]? with
      | none => exact z
      | some y => exact ⟨(I.ins e m).2.1.2 y (List.mem_of_getElem? o), .inr ⟨e, m, .inl ⟨e.q.ins.length + i, y,
          by simp [List.getElem?_append_right, o], rfl⟩⟩⟩
abbrev Next (P : Params) (E' : Env U T) (ω : K Tag Nat → Nat) (tr : Tape U) (m : Move U) (k : Reply × Hon U T × Box → Play Tag) : Prop :=
  ∀ r σ' log', Inv P E' ω ((m, r.1) :: tr) r.2.1 r.2.2 σ' log' → σ'.safe ω (k r)
theorem shows_inv (I : Inv P E ω tr h B σ log) {m : Move U} {k} (nx : Next P E ω tr m k) (ev : Ev U) (l) (eo : Option (Entry U T)) (sh : m.shows P E ⟨h.plans, [], []⟩ = some (l, eo))
    (ht : ev.terms P E = l ++ eo.toList.map fun e => (e.plan P E).run.msg .h) (ok : ev.Ok P E h.plans)
    (of : ∀ r, ev.Of P E h.plans ((m, r) :: tr)) {h' : Hon U T} (e1 : h'.plans = h.plans) (e2 : h'.chosen = h.chosen)
    (cor : ∀ a, .corrupt a ∈ [ev] ∨ a ∈ h.corrupt → a ∈ h'.corrupt) (dis : ∀ a ∈ h'.chosen, a ∉ h'.corrupt) :
    σ.safe ω ((do
      let l ← each shw l
      let sg ← each (fun e : Entry U T => do return S.sign (rs.getD e.a 0) (← shw ((e.plan P E).run.msg .h))) eo.toList
      return (.words (l ++ sg), h', B) : M (Reply × Hon U T × Box)) k) := by
  refine Rn.bind (Δ := ev.terms P E) (R := fun r fs _ => (∃ l' sg, r = (.words (l' ++ sg), h', B) ∧ List.Forall₂ (fun x v => (x, .w v) ∈ fs) l l') ∧
       ∀ x ∈ ev.terms P E, ∃ v, (x, .w v) ∈ fs)
    (Rn.each l fun x m => .shw (by simp [ht, m])) (fun _ => Rn.bind (Rn.each
      (Q := fun e _ fs _ => ∃ v, ((e.plan P E).run.msg .h, .w v) ∈ fs) _ fun e m =>
        (Rn.shw (ht ▸ List.mem_append_right _ (List.mem_map_of_mem m))).bind fun v => .pure fun _ _ g => ⟨v, g⟩)
      fun _ => .pure fun _ _ a b => ⟨⟨_, _, rfl, b⟩, fun x m => ?_⟩) σ I.good k fun r σ' x q => ?_
  · rcases List.mem_append.1 (ht ▸ m) with m | m
    · obtain ⟨v, _, g⟩ := f2_left b m; exact ⟨v, g⟩
    · obtain ⟨e, m', rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, g⟩ := f2_left a m'; exact g
  · obtain ⟨⟨l', sg, rfl, q0⟩, q'⟩ := q _ _ (fun _ h => h) (fun _ h => h)
    exact nx _ σ' _ (I.grow x [ev] (fun y m => .inl ⟨ev, .head _, m⟩) (fun _ => .tail _) (e1 ▸ List.prefix_refl _)
      (List.forall_mem_singleton.2 ⟨e1 ▸ ok, e1 ▸ of _, q'⟩) cor (e2 ▸ fun _ g => g) dis (fun _ g => .inl (e1 ▸ g))
      (fun _ g => .inl (e1 ▸ g)) (fun _ g => g) (fun _ _ _ g => .inl (rel_cons (fun _ _ e => Reply.noConfusion e) g)) (fun _ => .inl) (fun _ => .inl)
      fun f => ⟨_, f, (by cases m <;> first | exact e1 | cases sh),
        fun _ _ _ c e => by cases c; cases sh.symm.trans e; exact ⟨l', List.prefix_append _ _, q0⟩⟩)
theorem move_inv (hP : P.Ok) (I : Inv P E ω tr h B σ log) {m : Move U} {k} (nx : Next P E ω tr m k) :
    σ.safe ω (moveT P S rs h B m k) := by
  have no : ∀ {σ'}, σ.Ext ω [] σ' → σ'.safe ω (k (.refuse, h, B)) := fun x => nx _ _ _ (I.idle x m nofun nofun)
  have c0 : ∀ {ev : Ev U}, (∀ a, ev ≠ .corrupt a) → ∀ a, .corrupt a ∈ [ev] ∨ a ∈ h.corrupt → a ∈ h.corrupt :=
    fun n a g => g.resolve_left fun g => n a (List.mem_singleton.1 g).symm
  cases m with
  | steal p =>
    simp only [moveT, Move.shows]
    cases q : h.plans[p]? with
    | none => exact no (.rfl I.good)
    | some e =>
      by_cases c : e.a ∈ h.corrupt <;> simp only [Option.bind_some, c, if_true, if_false]
      · refine Rn.each (Δ := e.steal P E ++ [(e.plan P E).run.msg .h]) _ (fun x m => .shw (List.mem_append_left _ m))
          σ I.good _ fun l σ1 x1 _ => Rn.shw (Δ := e.steal P E ++ [(e.plan P E).run.msg .h])
            (List.mem_append_right _ (.head _)) σ1 x1.1 _ fun v σ2 x2 _ => ?_
        exact nx _ σ2 _ (I.grow (x1.trans x2) [] (fun y m => .inr ⟨e, p, _, .head _, q, m⟩) (fun _ => .tail _)
          (List.prefix_refl _) nofun (fun _ g => g.resolve_left nofun) (fun _ g => g) I.dis (fun _ => .inl) (fun _ => .inl)
          (fun _ g => g) (fun _ _ _ g => .inl (rel_cons (fun _ _ e => Reply.noConfusion e) g)) (fun _ => .inl)
          (fun _ => .inl) fun f => ⟨_, f, rfl, fun _ _ _ _ e => by simp [Move.shows] at e⟩)
      · exact no (.rfl I.good)
  | address a j => exact shows_inv I nx (.address a j) _ none rfl rfl trivial (fun r => ⟨r, .head _⟩) rfl rfl (c0 nofun) I.dis
  | opn x => exact shows_inv I nx (.opn (x.get P E h)) _ none (by cases x <;> rfl) rfl (I.name hP x) (fun r => ⟨x, r, h, .head _, List.prefix_refl _, rfl⟩) rfl rfl (c0 nofun) I.dis
  | list a j x f =>
    exact shows_inv I nx (.list a j (x.get P E h) f) _ none (by cases x <;> rfl) rfl trivial (fun r => ⟨x, r, h, .head _, List.prefix_refl _, rfl⟩) rfl rfl (c0 nofun) I.dis
  | corrupt a =>
    simp only [moveT, Move.shows]
    by_cases c : a ∈ h.chosen
    · rw [if_pos c]; exact no (.rfl I.good)
    · rw [if_neg c]
      refine shows_inv I nx (.corrupt a) _ none rfl rfl trivial (fun r => ⟨r, .head _⟩) rfl rfl (fun b g => ?_) fun b m g => ?_
      · simpa [Move.after] using g
      · rcases List.mem_cons.1 g with rfl | g; exacts [c m, I.dis b m g]
  | job p j =>
    simp only [moveT, Move.shows]
    cases q : h.plans[p]? with
    | none => exact no (.rfl I.good)
    | some e =>
      by_cases c : j < e.q.c P <;> simp only [Option.bind_some, c, if_true, if_false]
      · exact shows_inv I nx (.job e j) (e.job P E j) none (by simp [Move.shows, q, c]) (List.append_nil _).symm ⟨List.mem_of_getElem? q, c⟩
          (fun r => ⟨p, r, .head _, q⟩) rfl rfl (c0 nofun) I.dis
      · exact no (.rfl I.good)
  | jobS p j =>
    simp only [moveT, Move.shows]
    cases q : h.plans[p]? with
    | none => exact no (.rfl I.good)
    | some e =>
      by_cases c : j < e.q.c P <;> simp only [Option.bind_some, c, if_true, if_false]
      · exact shows_inv I nx (.jobS e j) _ (some e) (by simp [Move.shows, q, c]) rfl ⟨List.mem_of_getElem? q, c⟩
          (fun r => ⟨p, r, .head _, q⟩) rfl rfl (c0 nofun) I.dis
      · exact no (.rfl I.good)
  | credit a j x ch => exact Rn.acceptT (Δ := []) _ _ _ _ σ I.good _ fun b σ' x _ => nx _ _ _ (I.idle x _ nofun fun _ _ => ⟨_, _, _, _, rfl⟩)
  | plan a q z =>
    refine Rn.okT (Δ := []) _ _ σ I.good _ fun b σ1 x1 q1 => ?_
    dsimp only
    split
    case isFalse => exact no x1
    rename_i c
    let e0 : Entry U T := ⟨a, q.get P E h, z.get E, fun _ => 0⟩
    refine Rn.dec (Δ := (Ev.plan e0).terms P E) (.head _) σ1 x1.1 _ fun mask σ2 x2 q2 => ?_
    refine Rn.each (Δ := (Ev.plan e0).terms P E) _ (fun i m => .dec (.tail _ (List.mem_map_of_mem m))) σ2 x2.1 _
      fun ord σ3 x3 q3 => ?_
    obtain ⟨n, pk⟩ := q1 _ _ (x2.trans x3).2.2.1 (x2.trans x3).2.1 c.2
    let e : Entry U T := ⟨a, q.get P E h, z.get E, decT mask ord⟩
    have nu : e.q.nums = q.nums := by simp [e, Req.nums, Ask.nums, Ask.get, Function.comp_def]
    have cho : h.chosen ⊆ (h.add E a (q.get P E h) z (decT mask ord)).chosen := by
      cases z; exacts [fun _ g => g, fun _ => .tail _]
    refine nx _ σ3 _ (I.grow (x1.nil (x2.trans x3)) [.plan e] (fun y m => .inl ⟨_, .head _, m⟩) (fun _ => .tail _)
      (List.prefix_append _ _) (List.forall_mem_singleton.2 ⟨List.mem_append_right _ (.head _), trivial, fun y m => ?_⟩)
      (c0 nofun) cho (fun b m g => ?_) ?_ (fun e' m => (List.mem_append.1 m).imp_right fun m => ?_)
      (fun _ g => g) (fun _ _ _ g => .inl (rel_cons (fun _ _ e => Reply.noConfusion e) g)) (fun _ => .inl) (fun _ => .inl)
      fun f => ⟨_, f, ⟨decT mask ord, by
        rw [Ask.get, Ask.get, show NoteName.get P E ⟨h.plans, [], []⟩ = NoteName.get P E h by funext x; cases x <;> rfl]; rfl⟩, nofun⟩)
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨_, q2 _ _ x3.2.2.1 x3.2.1⟩
      · obtain ⟨i, m', rfl⟩ := List.mem_map.1 m
        obtain ⟨v, _, g⟩ := f2_left (q3 _ _ (fun _ h => h) (fun _ h => h)) m'; exact ⟨v, g⟩
    · cases z with
      | fresh => exact I.dis b m g
      | chosen => rcases List.mem_cons.1 m with rfl | m; exacts [c.1 g, I.dis b m g]
    · refine fun e' m => (List.mem_append.1 m).imp_right fun m => ?_
      cases List.mem_singleton.1 m
      exact ⟨mask, ord, rfl, q2 _ _ x3.2.2.1 x3.2.1, q3 _ _ (fun _ h => h) (fun _ h => h)⟩
    · cases List.mem_singleton.1 m
      refine ⟨⟨q, z, _, ⟨.head _, nu⟩, rfl, by rintro v rfl; exact .head _⟩, n, ⟨payee_ok _, fun y hy => ?_⟩, fun y hy => ⟨?_, pk y hy⟩⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact payee_ok _
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact (I.name hP _).mono (List.subset_append_left _ _)
  | release p ch ℓ fee =>
    simp only [moveT]
    cases q : h.plans[p]? with
    | none => exact no (.rfl I.good)
    | some e =>
      have he := List.mem_of_getElem? q
      refine Rn.proveT (Δ := []) _ _ _ _ _ σ I.good _ fun b σ1 x1 _ => ?_
      dsimp only
      split
      case isFalse => exact no x1
      let ev := Ev.release e (ch.take ℓ) (ep P ℓ) fee
      refine Rn.bind (Δ := ev.terms P E) (R := fun r fs _ => ∃ Y an t, r = (.form Y an, h,
          ⟨(List.range Y.eff.c).map (Y.inst P an) ++ B.v, (List.range Y.eff.c).map (fun j => (Y.eff.a j, j, t)) ++ B.s⟩) ∧
          Y.e = ep P ℓ ∧ Y.fee = fee ∧ Rec P E fs e Y ∧ (anchorT P (ch.take ℓ), .w an) ∈ fs ∧ ((e.eff P E).tx .h, .w t) ∈ fs)
        (Rn.each _ fun x m => .shw (by simp [ev, Ev.terms, m])) (fun A => Rn.bind (Rn.each
          (Q := fun x (v : Nat × Nat) fs _ => (x.1, .w v.1) ∈ fs ∧ (x.2, .w v.2) ∈ fs) _ fun x m =>
            (Rn.shw (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, by simp⟩)))).bind fun _ =>
            (Rn.shw (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, by simp⟩)))).bind fun _ =>
            .pure fun _ _ a b => ⟨b, a⟩) fun ps =>
          (Rn.shw (by simp [ev, Ev.terms])).bind fun _ => (Rn.shw (by simp [ev, Ev.terms])).bind fun _ =>
          (Rn.shw (by simp [ev, Ev.terms])).bind fun _ => .pure fun _ _ a b c d f =>
            ⟨_, _, _, rfl, rfl, rfl, ⟨rfl, f, d, c⟩, b, a⟩) σ1 x1.1 k fun r σ2 x2 g => ?_
      obtain ⟨Y, an, t, rfl, e1, e2, rc, fa, ft⟩ := g _ _ (fun _ h => h) (fun _ h => h)
      have rl : Released ((Move.release p ch ℓ fee, Reply.form Y an) :: tr) p Y an := ⟨_, _, _, .head _⟩
      refine nx _ σ2 _ (I.grow (x1.nil x2) [ev] (fun y m => .inl ⟨_, .head _, m⟩) (fun _ => .tail _) (List.prefix_refl _)
        (List.forall_mem_singleton.2 ⟨he, ⟨p, ch, ℓ, _, .head _, q, rfl, rfl⟩, fun y m => ?_⟩) (c0 nofun) (fun _ g => g)
        I.dis (fun _ => .inl) (fun _ => .inl) (List.subset_append_right _ _) (fun p' Y' an' ⟨a, b, c, g⟩ => ?_)
        (fun y m => (List.mem_append.1 m).symm.imp_right fun m => ?_) (fun y m => (List.mem_append.1 m).symm.imp_right fun m => ?_)
        fun f => ⟨_, f, rfl, nofun⟩)
      · simp only [ev, Ev.terms, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with (m | ⟨x, m, g⟩) | rfl | rfl | rfl
        · obtain ⟨v, _, g⟩ := f2_left rc.A m; exact ⟨v, g⟩
        · obtain ⟨v, _, u⟩ := f2_left rc.pairs (e1 ▸ m); rcases g with rfl | rfl; exacts [⟨_, u.1⟩, ⟨_, u.2⟩]
        exacts [⟨_, e2 ▸ rc.cms⟩, ⟨_, fa⟩, ⟨_, ft⟩]
      · rcases List.mem_cons.1 g with g | g
        · cases g
          exact .inr ⟨e, q, rc, t, List.mem_append_left _ (List.mem_map.2
            ⟨0, List.mem_range.2 (rc.c ▸ c_pos hP (I.ins e he).1.1), rfl⟩)⟩
        · exact .inl ⟨a, b, c, g⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m; exact .inl ⟨p, Y, an, rl, j, List.mem_range.1 hj, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m; exact .inl ⟨e, he, j, rc.a (List.mem_range.1 hj), ft⟩
theorem game_safe (hP : P.Ok) {ev : Tape U → Box → Prop}
    (hev : ∀ tr h B σ log, Inv P E ω tr h B σ log → ¬ ev tr B) (A : Adv U) :
    ∀ tr h B σ log, Inv P E ω tr h B σ log → A.Only ev tr → σ.safe ω (gameT P S rs A h B) := by
  have box : ∀ {tr h B B' σ σ' log}, Inv P E ω tr h B σ log → σ.Ext ω [] σ' → B.s ⊆ B'.s →
      (∀ x ∈ B'.v, x ∈ B.v ∨ ∀ w ∈ x.outs, w ∈ σ'.ans) → (∀ x ∈ B'.s, x ∈ B.s ∨ x.1 ∈ σ'.ans) →
      Inv P E ω tr h B' σ' log := fun I x a b c =>
    I.grow x [] nofun (fun _ g => g) (List.prefix_refl _) nofun (fun _ g => g.resolve_left nofun) (fun _ g => g) I.dis (fun _ => .inl)
      (fun _ => .inl) a (fun _ _ _ => .inl) (fun y m => (b y m).imp_right .inr) (fun y m => (c y m).imp_right .inr) id
  induction A with
  | out b => exact fun _ _ _ _ _ _ o => o
  | ask c k ih =>
    exact fun tr h B σ log I o => Rn.ask (Δ := []) c σ I.good _ fun v σ' x _ =>
      ih v _ _ _ _ _ (box I x (fun _ g => g) (fun _ => .inl) fun _ => .inl) (o v)
  | boxV y w D k ih =>
    refine fun tr h B σ log I o => Rn.askAll (Δ := []) D σ I.good _ fun H σ' x q => ih _ _ _ _ log ?_ o
    unfold Box.addV; split
    · rename_i c
      refine box I x (fun _ g => g) (fun z m => (List.mem_cons.1 m).symm.imp_right ?_) fun _ => .inl
      rintro rfl u hu; obtain ⟨d, m, rfl⟩ := outs_calls c.2 hu
      exact q _ _ (fun _ h => h) (fun _ h => h) d (c.1 (.tail _ m))
    · exact box I x (fun _ g => g) (fun _ => .inl) fun _ => .inl
  | boxS y w D k ih =>
    refine fun tr h B σ log I o => Rn.askAll (Δ := []) D σ I.good _ fun H σ' x q => ih _ _ _ _ log ?_ o
    unfold Box.addS; split
    · rename_i c
      refine box I x (fun _ => .tail _) (fun _ => .inl) fun z m => (List.mem_cons.1 m).symm.imp_right ?_
      rintro rfl; rw [c.2.1.2]
      exact q _ _ (fun _ h => h) (fun _ h => h) (.cell, _) (c.1 (by simp [SWit.calls]))
    · exact box I x (fun _ g => g) (fun _ => .inl) fun _ => .inl
  | look k ih => exact fun tr h B σ log I o => ih B _ _ _ _ _ I ((o B).resolve_right (hev _ _ _ _ _ I))
  | move m k ih => exact fun tr h B σ log I o => move_inv hP I fun r σ' log' I' => ih _ _ _ _ _ _ I' (o _)
theorem play_safe (hP : P.Ok) {ev : Tape U → Box → Prop}
    (hev : ∀ rs tr h B σ log, Inv P (envT S rs) ω tr h B σ log → ¬ ev tr B) {A : Adv U} (o : A.Only ev []) {n}
    (F : Fix ω [] [] n) : Safe ω (play P S A) [] [] n [] := by
  refine Rn.each (Δ := (Ev.init (U := U)).terms P (envT S [])) (List.range U) (fun a m => .dec
    (List.mem_map.2 ⟨⟨a, List.mem_range.1 m⟩, List.mem_finRange _, rfl⟩)) ⟨[], [], n, []⟩ ⟨F, nofun⟩ _ fun rs σ x q =>
    game_safe hP (hev rs) A [] _ _ σ [.init] ⟨x.1, fun y m => .inl ⟨_, .head _, (x.2.2.2 y m).resolve_left nofun⟩,
      List.forall_mem_singleton.2 ⟨trivial, trivial, fun y m => ?_⟩, by simp, nofun, nofun, nofun, nofun,
      nofun, nofun, nofun, rfl⟩ o
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 m
  obtain ⟨v, _, g⟩ := f2_left (q _ _ (fun _ h => h) (fun _ h => h)) (List.mem_range.2 a.2); exact ⟨v, g⟩
end PrunedLedger
