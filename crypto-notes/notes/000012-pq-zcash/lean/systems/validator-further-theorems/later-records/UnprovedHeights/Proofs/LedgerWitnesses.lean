import UnprovedHeights.OtherStatement
import Authority.AuthorityProofs.LeafRelation
import Authority.AuthorityProofs.PlanSeats
import Validator.ValidatorProofs.Led
/-! The ledger theorems, with named witnesses at heights A. -/
set_option linter.deprecated false
namespace ByteValidator
variable {c : Cfg} {ch : Chain} {ys : List Mined}
theorem Valid.nodup (ok : c.Ok) (v : Valid c ch ys) : ch.forms.Nodup := (List.pairwise_flatMap.1 v.names).2.imp_of_mem fun {f _} m _ h e => by
  subst e
  have o := (v.each f m).1
  have s := List.mem_map_of_mem (f := fun i => Slot.mk f.t (c.ix f.l) f.nf[i]? f.nf[f.n + i]?) (List.mem_range.2 (show 0 < f.n by have := o.nums; omega))
  obtain e | ⟨-, e⟩ := ExecLedger.era_window ok o.time.1 o.time.2.1
  exacts [(h _ s _ s).1 ⟨e, if_pos e⟩, (h _ s _ s).2 ⟨e, if_neg (by dsimp only; omega)⟩]
theorem RelSeat.link {S L L' x q pc pc' w s} (m) (r : RelSeat c S L x q pc w s) (h : L s.k s.Y pc → L' s.k s.Y pc') : RelSeat c S L' {x with m := m} q pc' w s :=
  ⟨⟨r.1.1, r.1.2, r.1.3, r.1.4, r.1.5, r.1.6, r.1.7, r.1.8⟩, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10,
    fun t => let ⟨a, b, d, f, g, l, m, n⟩ := r.on t; ⟨a, b, d, f, g, l, m, h n⟩⟩
theorem mixed {N : Claims} {Kn K1 : Str → Prop} {App C : Str → Str → Prop} {A : ℕ → Bool} {lk : Str → Str → Str} (ok : c.Ok) (v : Valid c ch ys) (p : N.Fits)
    (r : ∀ y ∈ ys.filter (!A ·.f.t), ∀ x ∈ y.st, ∃ q pc w s, Tie K1 x q ∧ RelSeat c Kn (fun k Y pc => pc = lk k Y) x q pc w s ∧ (x.g < x.R → App x.m pc))
    (pb : ∀ s, N.Pub c ch s → Kn s ∧ K1 s) (n1 : ¬ Pair (·.take 62) Kn) (n2 : ¬ Pair nmf K1) (h : N.Held c ch A C) :
    ¬ (ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch) ∧ (N.Thf c ch C → ∃ m k Y, C Y m ∧ k.length = 32 ∧ App m (lk k Y)) := by
  let L := fun k Y pc => pc = 0 :: lk k Y ∨ ∃ m, pc = 1 :: m ∧ ¬ C Y m
  let B := fun m (_ : ℕ) pc => (∃ u, pc = 0 :: u ∧ App m u) ∨ pc = 1 :: m
  have : ∀ y ∈ ys, ∃ st : List Stmt, (∀ g < (y.f.n + 1) / 2, ∃ x, st[g]? = some x ∧ Derived c x ch y g) ∧ ∀ x ∈ st, (∃ x' ∈ y.st, x.m = x'.m ∧ x.id = x'.id ∧ x.l = x'.l) ∧
      ∃ q pc w s, Tie K1 x q ∧ RelSeat c Kn L x q pc w s ∧ (x.g < x.R → B x.m x.g pc) := fun y m => by
    cases a : A y.f.t
    · refine ⟨y.st, v.st y m, fun x u => ⟨⟨x, u, rfl, rfl, rfl⟩, ?_⟩⟩
      obtain ⟨q, pc, w, s, t, r, b⟩ := r y (List.mem_filter.2 ⟨m, by rw [a]; rfl⟩) x u
      exact ⟨q, 0 :: pc, w, s, t, r.link x.m fun e => .inl (congrArg _ e), fun l => .inl ⟨_, rfl, b l⟩⟩
    obtain ⟨z, u, e⟩ := List.mem_map.1 (v.signs.1 ▸ List.mem_map_of_mem m : y.f ∈ ch.txs.map (·.1))
    obtain ⟨-, y', m', e', k⟩ := v.signs.2 z u
    cases List.inj_on_of_nodup_map (v.forms ▸ v.nodup ok) m' m (e'.trans e)
    have h := h z u (e ▸ a)
    rw [e] at h k
    choose! X h using h
    refine ⟨(List.range ((y.f.n + 1) / 2)).map fun g => {X g with m := z.2.m}, fun g l => ⟨_, by rw [List.getElem?_map, List.getElem?_range l]; rfl, ?_⟩,
      List.forall_mem_map.2 fun g l => ?_⟩ <;> [skip; replace l := List.mem_range.1 l] <;> obtain ⟨_, q, w, s, d, i, t, r⟩ := h g l <;> obtain ⟨x, x1, x2⟩ := v.st y m g l <;>
      have k := k x (List.mem_of_getElem? x1)
    · exact ⟨d.1, i.1.trans (k.2.1.symm.trans x2.id), d.3, d.4, d.5, d.6, d.7, d.8⟩
    have o := fun s (e : s ∈ N.strs) => pb s (.chain (.inr e))
    exact ⟨⟨x, List.mem_of_getElem? x1, k.1.symm, i.1.trans k.2.1.symm, i.2.trans k.2.2.symm⟩, q, 1 :: z.2.m, w, s,
      ⟨fun j w => (t.1 j w).imp_left (o _ · |>.2), fun a j w => (t.2 a j w).imp_left (o _ · |>.2), t.3.imp_left (o _ · |>.2), t.4.imp_left (o _ · |>.2)⟩,
      (r.imp (o · · |>.1) (r.1.imp (o · · |>.1) (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)).link _ fun e => .inr ⟨_, rfl, e⟩, fun _ => .inr rfl⟩
  choose! φ a b using this
  have v' : Valid c ch (ys.map fun y => {y with st := φ y}) := ⟨by rw [List.map_map]; exact v.forms, v.sorted, v.each, v.names, v.mints, v.places,
    by rw [List.flatMap_map]; exact v.once, List.forall_mem_map.2 v.ids, List.forall_mem_map.2 fun y m g l => (a y m g l).imp fun _ => .imp_right fun d =>
      ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩, by rw [List.map_map]; exact v.signs.1, fun z u => (v.signs.2 z u).imp_right fun ⟨y, m, e, k⟩ =>
      ⟨_, List.mem_map_of_mem m, e, fun x w => let ⟨⟨x', w', i⟩, _⟩ := b y m x w; ⟨i.1.trans (k x' w').1, i.2.1.trans (k x' w').2.1, i.2.2.trans (k x' w').2.2⟩⟩⟩
  obtain ⟨l1, l2⟩ := ledger c ch _ N.notes Kn K1 ok v' p.1 (List.forall_mem_map.2 fun y m x w => let ⟨_, _, _, _, _, t, r, _⟩ := b y m x w; ⟨_, _, t, r.1⟩)
    (fun s x => pb s (.chain (.inl x))) n1 n2
  obtain ⟨l3, l4⟩ := ledgerSeat c ch _ N Kn K1 L B ok v' p (List.forall_mem_map.2 fun y m x w => (b y m x w).2) pb n1 n2
  refine ⟨fun x => x.elim l1 (·.elim l2 l3), fun x => ?_⟩
  obtain ⟨m, _, k, Y, _, a, ⟨_, rfl, b⟩ | rfl, d, -, ⟨⟨⟩⟩ | ⟨_, ⟨⟩, e⟩⟩ := l4 C x
  exacts [⟨m, k, Y, a, d, b⟩, absurd a e]
end ByteValidator
#print axioms ByteValidator.mixed
