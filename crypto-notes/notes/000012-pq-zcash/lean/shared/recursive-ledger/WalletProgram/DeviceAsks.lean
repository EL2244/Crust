import LedgerRules.SingleDevice
/-! SingleDevice.device, ask by ask: the row, the screen, the answer. -/
namespace LedgerRules.ChainCircuits.SingleDevice
open TransparentLane
variable {net : Prim} {o : Ops W4} {T : Table W4} {KL c occ} {sn : Nat} {br : U} {y : Screen × Ans}
abbrev see (o : Ops W4) (d : Nat) (sd : W4) (n : Nat) (k : Card W4) (t : List Nat) : Screen := ⟨n, [k.avk o d sd], [banner o d sd k], none, t, .z⟩
def card1 (o : Ops W4) (KL : W4 → W4 × W4) (d : Nat) (sd lb lz : W4) : Card W4 := let s := sub o sd 0 [lb]; ⟨true, lb, 1, 1, 0, root o LedgerRules.ChainCircuits.DomainTagNumber.kn d [o.H LedgerRules.ChainCircuits.DomainTagNumber.kl [(KL s).1, (KL s).2]], zero o, (KL s).1, lz⟩
def Inv (net : Prim) (o : Ops W4) (T : Table W4) (KL : W4 → W4 × W4) (c : Cf W4 Bytes) (sn : Nat) (b : Branch W4) (y : Screen × Ans) : Ask → Prop := let sd := acctSeed net sn; fun
  | .one i => i < T.cap ∧ i < 256 ∧ let k := card1 o KL b.d sd (o.num i) (.ofNat b.alg); y = ({ see o b.d sd 8 k [] with head := [o.num i] }, .card (k, k.tag o b.d sd))
  | .join R z => let k := R.card o KL b.d sd; (R.lz = zero o ∨ ∃ x ∈ z, lzRead net o c sn KL x sd R = true) ∧ (∃ r, (R.cks o KL r b.d sd).all (·.2)) ∧
      y = ({ see o b.d sd 9 k [] with head := k.avk o b.d sd :: (val o).n R.t :: o.num k.n :: if R.lz = zero o then [] else z.toList.flatMap fun z => (z.less ++ z.keys).map .ofNat }, .card (k, k.tag o b.d sd))
  | .shw k en j => en = k.tag o b.d sd ∧ ∃ V ∈ DefaultFormat.ver b.par T.tab j, ∃ a, a = (match V.1 with | .inl X => X.adr o b.par (k.avk o b.d sd) (k.view o sd) j | .inr X => X.adr o b.par (k.avk o b.d sd) (k.view o sd) j) ∧
      y = ({ see o b.d sd 2 k [] with pages := [banner o b.d sd k, .inf .addr (V.1.s.fp o a) []] }, .adr a)
  | .shwM k en j => en = k.tag o b.d sd ∧ j / 2 ^ 96 = 1 ∧ let n := (T.m.mint o b.par (k.avk o b.d sd) (k.view o sd) (j, 0, .z, 0)).nt; let w := kOf (val o) n.rcm n.pk
      y = (see o b.d sd 3 k [j / 2 ^ 96, j % 2 ^ 96, w.toNat], .words [w])
  | .shwL k en z j => en = k.tag o b.d sd ∧ j < 2 ^ 96 ∧ ∃ t ∈ text net o b.par b.d sn k en z, ∃ w, w = ((view net o t (k.view o sd)).addr net j 1).w ∧ y = (see o b.d sd 4 k [t.th', t.abs, j, w], .words [.ofNat w])
  | .leaf l _ => y.1.kind = 6 ∧ y.1.head.head? = some l | .share R => y.1.kind = 7 ∧ y.1.head.head? = some R.label | .view k en => en = k.tag o b.d sd ∧ y.1.kind = 5 ∧ y.1.pages.head? = some (banner o b.d sd k)
  | .press k en .. => en = k.tag o b.d sd ∧ y.1.kind = 0 ∧ y.1.pages.head? = some (banner o b.d sd k) | .lane k en _ => en = k.tag o b.d sd ∧ y.1.kind = 1 ∧ y.1.pages.head? = some (banner o b.d sd k)
theorem inv {a} (h : device net o T (fun _ => KL) c occ sn br a = some y) : ∃ b ∈ T.at? br, Inv net o T KL c sn b y a := by
  obtain ⟨b, m, h⟩ := Option.bind_eq_some_iff.1 h; replace m := (Option.filter_eq_some_iff.1 m).1; refine ⟨b, m, ?_⟩; have on := b.on
  cases a <;> simp only [Inv, Table.shw, Table.shwM, Table.enrol, m, showK, DefaultFormat.shw, DefaultFormat.shwM, PS.shwM, showL, enrolK, DefaultFormat.enrol, enrol1, enrolN, enrol, Card.ok, on, Option.bind_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.pure_def, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.false_eq_true, false_or] at h ⊢
  · obtain ⟨_, e, r, p, _, -, rfl⟩ := h; obtain ⟨_, m', p⟩ := Option.bind_eq_some_iff.1 p; simp [guard] at e
    cases m.symm.trans (e ▸ m'); obtain ⟨B, u, p⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 p).1; have on := Table.dev_on B (List.mem_of_find?_eq_some u)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at p; obtain ⟨-, -, _, f, _, -, rfl⟩ := p
    obtain ⟨_, f, -⟩ := Option.bind_eq_some_iff.1 f; exact ⟨by simp [guard, Card.ok, on] at f; exact f.1, rfl, rfl⟩
  · obtain ⟨_, ⟨-, e, -⟩, rfl⟩ := h; exact ⟨e, rfl, rfl⟩
  · obtain ⟨_, ⟨_, ⟨-, -, ⟨V, f⟩, v, e⟩, rfl⟩, rfl⟩ := h
    cases V <;> obtain ⟨g, j⟩ := Option.ite_none_right_eq_some.1 e <;> cases j <;> exact ⟨by simp [Card.ok, on] at g; exact g.1, _, v, _, rfl, rfl⟩
  · obtain ⟨_, ⟨_, ⟨⟨e, rfl⟩, -⟩, rfl⟩, rfl⟩ := h; exact ⟨e.1, e.2, rfl⟩
  · obtain ⟨_, ⟨⟨t, e, rfl⟩, g, -⟩, rfl⟩ := h; exact ⟨g, e.2, t, e.1, _, rfl, rfl⟩
  · obtain ⟨e, rfl⟩ := h; exact ⟨e.1, rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨_, ⟨e, g, rfl⟩, rfl⟩ := h; exact ⟨e, g, rfl⟩
  · obtain ⟨_, ⟨-, e, g, rfl⟩, rfl⟩ := h; exact ⟨e.imp_right fun e => let ⟨x, u, v⟩ := (Option.any_eq_true _ _).1 e; ⟨x, u, (Bool.and_eq_true_iff.1 v).2⟩, ⟨_, g⟩, rfl⟩
theorem card_small {a k} (h : device net o T (fun _ => KL) c occ sn br a = some y) (e : a.card = some k) : k.1.n < 256 ∧ k.1.place < 256 ∧ k.1.key = (KL (k.1.seed o (acctSeed net sn))).1 := by
  obtain ⟨b, m, -⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨m, u⟩ := Option.filter_eq_some_iff.1 m; obtain ⟨m, v⟩ := Option.filter_eq_some_iff.1 m; have m := List.mem_of_find?_eq_some m
  simp only [Table.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at v; have v := (v.2.1.1.1.1 b m b m).1.1.2
  have w : a.alg = some (algOf k.1) := by cases a <;> cases e <;> rfl
  simp only [e, w, Option.all_some, Bool.and_eq_true, beq_iff_eq, algOf] at u; refine and_assoc.1 ⟨Decidable.byContradiction fun n => ?_, u.2.2.1⟩; have := u.1; rw [ite_eq_right n] at this; omega
theorem card_inv {a g r} (h : device net o T (fun _ => KL) c occ sn br a = some (g, r)) (e : g.kind = 9 ∨ ∃ k, r = .card k) : (∃ i, a = .one i) ∨ ∃ R z, a = .join R z := by
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases a <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩ | skip
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    first | obtain ⟨-, rfl, rfl⟩ := h | obtain ⟨_, -, rfl, rfl⟩ := h | obtain ⟨_, -, _, -, _, -, rfl, rfl⟩ := h
    simp at e
theorem tag_inv {a k} (h : device net o T (fun _ => KL) c occ sn br a = some y) (e : a.card = some k) : ∃ b ∈ T.at? br, k.2 = k.1.tag o b.d (acctSeed net sn) ∧ y.1.pages.head? = some (banner o b.d (acctSeed net sn) k.1) := by
  obtain ⟨b, m, v⟩ := inv h; refine ⟨b, m, ?_⟩; cases a <;> cases e <;> refine ⟨v.1, ?_⟩
  exact v.2.2; exact v.2.2; obtain ⟨-, _, -, _, -, rfl⟩ := v; rfl; obtain ⟨-, -, rfl⟩ := v; rfl; obtain ⟨-, -, _, -, _, -, rfl⟩ := v; rfl; exact v.2.2
theorem kind_card {a g r} (h : device net o T (fun _ => KL) c occ sn br a = some (g, r)) (e : g.kind < 5) : ∃ k, a.card = some k := by
  obtain ⟨b, -, v⟩ := inv h; cases a <;> first | exact ⟨_, rfl⟩ | (have := v.1; dsimp only at this; omega) | (obtain ⟨-, -, v⟩ := v; cases v; simp at e)
def Ask.rnd (r : Bytes) : Ask → Ask | .press k e ys q l => .press k e ys q (l.map ({ · with rnd := r })) | .lane k e l => .lane k e { l with rnd := r } | a => a
/-- the screen reads no coin -/
theorem dev_rnd {a g ps ls r K} (n : r.length = 16) (h : device net o T K c occ sn br a = some (g, .sigs ps ls)) : ∃ ls, device net o T K c occ sn br (a.rnd r) = some (g, .sigs ps ls) := by
  have f {b k e v m u s} {l : Lq} (h : l.run net o T c sn b k e v m u = some s) : ∃ t, Lq.run net o T c sn b k e v m u { l with rnd := r } = some (s.1, t) := by
    simp only [Lq.run, devLane, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨z, a, ⟨_, b, _, c, _, d, rfl⟩, e⟩ := h; exact ⟨_, z, a, ⟨_, b, _, c, _, d, rfl⟩, e⟩
  obtain ⟨b, m, v⟩ := Option.bind_eq_some_iff.1 h; cases a <;> try exact ⟨_, h⟩
  all_goals simp only [device, Ask.rnd, Ask.alg, Ask.lq, Ask.card, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Ans.sigs.injEq] at m v ⊢
  · rename_i l; obtain ⟨_, e, y, p, s, d, rfl, rfl, rfl⟩ := v; cases l; exact ⟨_, b, m, _, e, y, p, s, d, rfl, rfl, rfl⟩
    simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at d; obtain ⟨_, ⟨_, d', rfl⟩, rfl⟩ := d; obtain ⟨t, d⟩ := f d'
    exact ⟨_, b, ⟨m.1, by simp_all⟩, _, e, y, p, some ((_, t), _), by rw [Option.map_some, Option.mapM_some, d]; rfl, rfl, rfl, rfl⟩
  · obtain ⟨s, ⟨d, e⟩, rfl, rfl, rfl⟩ := v; obtain ⟨t, d⟩ := f d; exact ⟨_, b, ⟨m.1, by simp_all⟩, _, ⟨d, e⟩, rfl, rfl, rfl⟩
theorem dev_occ {a K} (h : device net o T K c occ sn br a = some y) : device net o T K c (fun _ _ _ => true) sn br a = some y := by
  cases a <;> try exact h
  simp only [device, pool, Table.press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true] at h ⊢
  obtain ⟨b, m, u, e, r, ⟨d, p, q, s⟩, t⟩ := h; exact ⟨b, m, u, e, r, ⟨d, p, q, ⟨s.1.1, Bool.or_true _⟩, s.2⟩, t⟩
end LedgerRules.ChainCircuits.SingleDevice
#print axioms LedgerRules.ChainCircuits.SingleDevice.inv
