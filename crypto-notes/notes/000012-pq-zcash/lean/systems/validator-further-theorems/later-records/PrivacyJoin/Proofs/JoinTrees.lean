import PrivacyJoin.Proofs.PastState
import Hiding.Proofs.LoadTest
/-! The first and third parts of the join; trees. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ColumnReadings
open ExecLedger LedgerBytes LaxLedger
attribute [local irreducible] H hc name fmd ByteValidator.dig zid tn lk stream cat climb Files.testHonest Nets.ok LS.step Raws.of
variable {c : Cfg} {g : Log} {Φ : Pt → Ans} {r : Coin} {fl : theN.Files} {bs : List Str} {ch : Chain} {v : VS}
theorem run_at (e : theN.run c fl r g bs ≠ none) : ∃ D v, (Raws.of fl).check c g = some D ∧ ByteValidator.after theM c (Raws.of fl).load g r bs = some v := by
  obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨D, _, a, b, -⟩ := run_in e
  obtain ⟨v, b, -⟩ := Option.map_eq_some_iff.1 b
  exact ⟨D, v, a, b⟩
theorem steps_ok {f : Raws} {D} (h : f.check c g = some D) (b) : ∀ z ∈ f.load.net.steps.getD b [], z.1 < 1023 ∧ z.2.length = 32 := by
  rw [Raws.load, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases e : (f.b0 :: f.bs)[b]? with _ | x
  · nofun
  obtain ⟨⟨⟨-, a, -⟩, l, -⟩, n, -⟩ := (check_ok h e).1
  have s := (roomy_ok h).1.2
  simp only [Raws.sane, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.map, List.cons.injEq] at s l
  exact List.forall_mem_map.2 fun z m => ⟨(s.2 x (List.mem_of_getElem? e)).1.1.2 _ (List.fst_mem_of_mem_zipIdx m), by have := List.snd_lt_of_mem_zipIdx m; simp [sl]; omega⟩
variable (ro : Roomy c (Raws.of fl).load) (av : ByteValidator.after theM c (Raws.of fl).load g r bs = some v)
include ro av
theorem then' {l} (b : l ≤ bs.length) : ∃ v0 c0 ys, (stateOf c (Raws.of fl).load.net g (bs.take l) = v0.s ∧ parse c (bs.take l) = some c0 ∧ c0.len = l) ∧
    Inv c g v0.s c0 ys ∧ J c v0 c0 ∧ (c.ix l < 1023 → v0.s.files[c.ix l]? = some v0.s.files[c.ix l]!) ∧
    (∀ a, v.s.anc[bs.length - l]? = some a → v0.s.anc[0]? = some a) ∧ ∀ (e : ℕ) F, v0.s.files[e]? = some F → v.s.files[e]? = some F := by
  obtain ⟨v0, x, y⟩ := past bs av l (by omega)
  obtain ⟨-, c0, _, ys, p, n, s, I, j, -⟩ := j_all ro _ x
  rw [List.length_take_of_le (by omega)] at n
  refine ⟨v0, c0, ys, ⟨by rw [stateOf, s]; rfl, p, n⟩, I, j, fun u => ?_, y⟩
  have : c.ix l < v0.s.files.size := by have := ix_le (c := c) (le_refl l); rw [I.files.1, n]; omega
  rw [getElem!_pos v0.s.files _ this, Array.getElem?_eq_getElem this]
theorem l3 (p : parse c bs = some ch) : L3 theB c fl r g bs ch := fun b z o e => by
  have B := @Option.bind_eq_some_iff.{0, 0}
  obtain ⟨-, -, ⟨-, -, -, ty, -⟩, -⟩ := owe_ok _ _ _ _ _ _ o.1 o.2 e
  obtain ⟨_, _, -, x, e⟩ := owe_in e
  cases av.symm.trans x
  obtain ⟨k, hk, e⟩ := B.1 e
  iterate 5 obtain ⟨_, -, e⟩ := B.1 e
  obtain ⟨_, -, ⟨⟩⟩ := B.1 e
  obtain ⟨ok, _, _, _, q, n, -, I, -⟩ := j_all ro _ av
  cases p.symm.trans q
  obtain ⟨x, a, tx, t, f, s⟩ := lax_st (bs := bs) ok.pid hk ch I.len.symm
  refine ⟨_, (lax_facts hk).1.1, x, a, ?_⟩
  rw [ty, t, List.drop_left, (lax_facts hk).1.2.1, I.len, s fun l u i a F y z => ?_, List.getElem!_eq_getElem?_getD, at', List.getD_eq_getElem?_getD]
  · exact ⟨f, rfl, rfl⟩
  obtain ⟨v0, _, _, ⟨e, -⟩, -, j, b1, b2, b3⟩ := then' ro av (n ▸ I.len ▸ u)
  rw [e]
  exact ⟨Option.some.inj (j.hd.symm.trans (List.head?_eq_getElem?.trans (b2 a (n ▸ I.len ▸ y)))), Option.some.inj ((b3 _ _ (b1 i)).symm.trans z)⟩
omit av in
theorem l1 {D} (ck : (Raws.of fl).check c (some ∘ Φ) = some D) (av : ByteValidator.after theM c (Raws.of fl).load (some ∘ Φ) r bs = some v) (p : parse c bs = some ch) : L1 theB c fl (some ∘ Φ) bs ch := fun κ h => by
  obtain ⟨ok, _, _, _, q, n, -, I1, j1, -⟩ := j_all ro _ av
  cases p.symm.trans q
  have w := (fmt_in h).1; have N := h.2
  rw [stm]
  generalize coreOf c _ = k at w N ⊢
  refine List.forall_mem_map.2 fun i m (b : k.l ≤ _) (z : ∃ z ∈ (Raws.of fl).load.net.steps.getD (c.no k.bd) [], c.ix k.l ≤ z.1) => ?_
  obtain ⟨v0, c0, _, ⟨e, p0, n0⟩, I, j, f, -⟩ := then' ro av (n ▸ b)
  have so := steps_ok ck (c.no k.bd)
  replace f := f (let ⟨_, m, u⟩ := z; u.trans_lt (so _ m).1)
  have sl := List.findIdx_lt_length_of_exists (p := fun z : ℕ × Str => c.ix k.l ≤ z.1) (z.imp fun _ => .imp_right decide_eq_true)
  have lt : (bs.drop k.l).foldlM (Chain.add c) c0 = some ch := by rw [← List.take_append_drop k.l bs, parse, List.foldlM_append, ← parse, p0] at p; exact p
  replace lt := later lt
  have V := I1.valid; have := ro.1; have ie := ix_le (c := c) (le_refl k.l)
  have S : Fit c ch := ⟨j1.born, j1.len, fun f => (j1.file.1 f).trans (by omega)⟩
  have rt := I.anc 0 _ (List.head?_eq_getElem?.symm.trans j.hd) (by omega)
  have F1 := I.files.2 _ _ f; have F2 := j.files _ _ f
  simp only [e, n0, Nat.sub_zero] at rt lt ⊢
  rw [← leaf_congr lt.1] at rt
  generalize v0.s.files[c.ix k.l]! = F, v0.s.anc.head! = an at *
  obtain ⟨zd, z1, z2⟩ := zid_tot (Φ := Φ) k.l an.2 F.fw
  obtain ⟨d, d1⟩ := dig_tot (Φ := Φ) 1 rNx (Core.enc {k with rt := an.1, zid := zd}) 32
  simp only [z1, d1, Option.get!_some]
  have up : ∀ t < k.l, ∀ i, ∀ y ∈ (ch.born c t)[i]?, climb 23 (ch.path c k.l (t * 2 ^ 15 + i)) (wd y (c.era t)) 40 = an.1 := fun t u i y m => by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 m
    have := S.born t (by omega)
    rw [rt, path_eq S, ← show ch.leaf c k.l (t * 2 ^ 15 + i) = wd (ch.born c t)[i] (c.era t) by rw [leaf_at _ _ (by omega), if_pos u]; simp [l], climb_side, show (t * 2 ^ 15 + i) / 2 ^ 40 = 0 by omega]
  have gp := fun f (u : f < c.ix k.l) y (m : name y ∉ ch.file c f) => gap_ok S m ⟨(F1.tops f u).congr (lt.2 f (by omega)), by rw [lt.2 f (by omega)]; exact F2.2.2.2 f u⟩
  refine ⟨(nx_tot _).trans (congrArg (some ·.get!.1) d1), fun J e u => ?_, up, gp, fun h po w s z ρ e α t y R u => ?_⟩
  · have m : i < (k.n + 1) / 2 := List.mem_range.1 m
    have l := congrArg List.length e
    have t := fun j (l : j < J.length) => (List.getElem?_eq_getElem (by simpa using l)).symm.trans (congrArg (·[j]?) e)
    simp only [List.length_map, List.length_take, List.length_drop, List.length_range, List.getElem_map, List.getElem?_take, List.getElem?_drop, List.getElem?_map,
      show ∀ k : Core, (k.st c (Raws.of fl).load.net F d i).g = i from fun _ => rfl] at l t
    replace t : ∀ j (l : j < J.length), J[j].x = {Core.st c _ {k with rt := an.1, zid := zd} F d (i / 8 * 8 + j) with stub := zero 420, as := J[j].x.as} := fun j u => by
      have := t j u
      rw [if_pos (by omega), List.getElem?_range (by omega)] at this
      exact congrArg ({· with as := J[j].x.as}) (Option.some.inj this)
    have n : 0 < J.length := by omega
    refine ⟨J[0], List.head?_eq_getElem?.trans (List.getElem?_eq_getElem n), by rw [t]; exact l, fun ⟨y, j⟩ m => ?_⟩
    obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 m)
    have u := u _ (List.getElem_mem a)
    obtain ⟨⟨⟨a1, -, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩, b, -⟩, e⟩ := grp_fit (net := (Raws.of fl).load.net) (k := {k with rt := an.1, zid := zd}) (m := k.m c) (A := k.A) (pre := []) (recs := []) (nx := d.1) (nr := F.nr.1)
      (i := i / 8 * 8 + j) (st := zero 420) (as := []) (dp := []) ⟨w.1, w.2, w.3⟩ N (by simp [ok.pid, m_len, dig_len d1, nr_len F1.nr, z2, rt, tn_len (leaf_len S _)]) (by dsimp only; omega) (by
        simp only [Core.grp, List.getD_eq_getElem _ _ sl]; exact ⟨of_decide_eq_true (List.findIdx_getElem (w := sl)), so _ (List.getElem_mem _)⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, u.1, ?_, u.2.2⟩ <;> dsimp only <;> rw [t j]
    exacts [by rw [t 0]; rfl, by rw [t 0]; show i / 8 * 8 + j = (i / 8 * 8 + 0) / 8 * 8 + j; omega, ⟨⟨a1, e, a3, a4, a5, a6, a7, a8, a9, a10, a11, F1.len⟩, b, F1.whole⟩, rfl,
      ok_at ck (after_lax av).1 ((List.getElem?_eq_getElem sl).trans (congrArg some (List.getD_eq_getElem _ _ sl).symm)), u.2.1]
  have hP : ∀ j < 2, let p := ch.path c k.l (t j * 2 ^ 15 + y j); (∀ i < 40, (p i).2.length = 64) ∧ ((w.ins j).real → climb 23 p (wd ((w.ins j).o.cm c) (w.ins j).b) 40 = an.1) := fun j l =>
    ⟨fun _ _ => by rw [path_eq S]; exact tn_len (leaf_len S _) _ _, fun x => let ⟨a, e, b⟩ := (u j l x).1; e ▸ up _ a _ _ b⟩
  have G := fun j l x f (a : (w.ins j).b ≤ f) b => gp f b _ ((u j l x).2 f b a)
  have A := R.rel; have C := A.rel
  exact ⟨⟨⟨fun j l x => ⟨(C.real j l x).1, fun _ _ => trivial, (C.real j l x).2.2.1, (congrArg _ ((hP j l).2 x)).mp (LedgerBytes.climbs (by simp) _ (hP j l).1).2,
    fun f a b => have q := G j l x f a b; ⟨_, q.1, ⟨_, q.2.1, q.2.2.2.1⟩, trivial, _, .inl ⟨_, q.2.2.1.2, q.2.2.2.2.2⟩, (LedgerBytes.climbs (H_len _) _ q.2.2.2.2.1).2⟩⟩, C.2, C.3, C.4, C.5, C.6, C.7, C.8⟩,
    A.2, A.3, A.4, A.5, A.6, A.7, A.8, A.9, A.10, A.11⟩, fun j l => have i := R.ins j l; ⟨i.1, i.2.1, i.2.2.1, i.2.2.2.1, hP j l⟩,
    fun j l x f a b => have q := G j l x f a b; ⟨q.1, q.2.1, q.2.2.1.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.trans (if_pos q.2.2.1.2).symm⟩, R.4, R.5, R.6, R.7, R.8, R.9⟩
omit ro av
theorem fmt_all (bs : List Str) : ∀ {v ch}, ByteValidator.after theM c (Raws.of fl).load g r bs = some v → parse c bs = some ch → (∀ z ∈ ch.txs, Fmt c (z.1.core z.2)) ∧
    ∀ b k, v.s.lax c (Raws.of fl).load.net g b = some k → ∀ x ∈ parse c (bs ++ [b]), ∀ z ∈ x.txs, Fmt c (z.1.core z.2) := by
  have s : ∀ {bs v ch}, ByteValidator.after theM c (Raws.of fl).load g r bs = some v → parse c bs = some ch → (∀ z ∈ ch.txs, Fmt c (z.1.core z.2)) →
      ∀ b k, v.s.lax c (Raws.of fl).load.net g b = some k → ∀ x ∈ parse c (bs ++ [b]), ∀ z ∈ x.txs, Fmt c (z.1.core z.2) := fun a p f b k h x e => by
    obtain ⟨-, ok, -, _, _, q, I, -⟩ := after_lax a
    cases p.symm.trans q
    obtain ⟨_, u, _, t, w, -⟩ := lax_st (bs := []) ok.pid h _ I.len.symm
    cases (LedgerBytes.parse_snoc p u).symm.trans e
    exact t ▸ List.forall_mem_append.2 ⟨f, List.forall_mem_map.1 w⟩
  induction bs using List.reverseRecOn with
  | nil => intro _ _ a p; exact ⟨by cases p; nofun, s a p (by cases p; nofun)⟩
  | append_singleton bs b ih =>
    intro _ _ a p
    obtain ⟨_, _, x, y, -⟩ := snoc a
    obtain ⟨-, -, -, _, _, q, -⟩ := after_lax x
    exact ⟨(ih x q).2 _ _ (step_lax y) _ p, s a p ((ih x q).2 _ _ (step_lax y) _ p)⟩
theorem lax_fmt (e : laxU c (.of fl) r g bs ≠ none) : ∀ ch ∈ parse c bs, ∀ z ∈ ch.txs, Fmt c (z.1.core z.2) := by
  rcases bs.eq_nil_or_concat' with rfl | ⟨bs, b, rfl⟩
  · rintro _ ⟨⟩; nofun
  simp only [Option.ne_none_iff_exists', laxU, Option.map_eq_some_iff, laxN, List.dropLast_concat, List.getLast?_concat, Option.elim, Option.bind_eq_some_iff, to_ok, VS.lax, bind_ok, orE_ok] at e
  obtain ⟨_, _, -, _, ⟨v, a, k, h, -⟩, -⟩ := e
  obtain ⟨-, -, -, _, _, q, -⟩ := after_lax a
  exact (fmt_all _ a q).2 _ _ h
/-! Trees on total logs -/
variable {α β : Type}
def Tt (f : Log → α) : Prop := ∃ t : Q α, ∀ Φ, t.run (some ∘ Φ) = some (f (some ∘ Φ))
theorem run_tot : ∀ t : Q α, ∃ a, t.run (some ∘ Φ) = some a
  | .done _ => ⟨_, rfl⟩
  | .ask _ _ k => run_tot (k _)
theorem Tt.bind {f : Log → Option α} {k : Option α → Log → β} (h : Sq.Tr f) (u : ∀ a, Tt (k a)) : Tt fun g => k (f g) g := by
  choose e u using u
  obtain ⟨t, h⟩ := h.1
  exact ⟨t.bind e, fun Φ => by obtain ⟨a, x⟩ := run_tot (Φ := Φ) t; simp only [Q.run_bind, h, x]; exact u a Φ⟩
theorem led' (net bs) : Sq.Tr (ledgerV c net · bs) := Sq.bind (Sq.init' ..) (by
  induction bs with
  | nil => exact fun _ => Sq.const _
  | cons _ _ ih => exact fun _ => Sq.bind (Sq.step' ..) fun _ => Sq.map _ (ih _))
theorem Tt.three {γ δ : Type} {f : Log → Option α} {f' : Option α → Log → Option β} {f'' : Option α → Option β → Log → Option γ} {k : _ → _ → _ → Log → δ} (a : Sq.Tr f) (b : ∀ x, Sq.Tr (f' x))
    (d : ∀ x y, Sq.Tr (f'' x y)) (u : ∀ x y z, Tt (k x y z)) : Tt fun g => k (f g) (f' (f g) g) (f'' (f g) (f' (f g) g) g) g :=
  .bind (k := fun x g => k x (f' x g) (f'' x (f' x g) g) g) a fun x => .bind (k := fun y g => k x y (f'' x y g) g) (b x) fun y => .bind (d x y) (u x y)
attribute [local irreducible] ledgerV coreOf Core.st SealLevels.fit tipOf body Core.enc zf le in
theorem trees (κ u) : Tt fun g => (stm c fl g bs κ, redo c fl g bs u) := by
  let S : Option (LS × List Blk) → LS := (·.elim ⟨0, [], ∅, [], [], [], #[], (∅, 0), 0⟩ (·.1)); let o := coreOf c (κ ++ zero 96); let n := (Raws.of fl).load.net
  let U := fun x (y : Option (LS × Blk)) => y.elim (S x) (·.1); let C := fun a (b : Option Str) => {o with rt := (S a).anc.head!.1, zid := b.get!}
  have := Tt.three (k := fun a b d g => ((List.range ((o.n + 1) / 2)).map fun i => {(C a b).st c n (S a).files[c.ix o.l]! d.get! i with stub := zero 420}, redo c fl g bs u)) (led' (c := c) n (bs.take o.l))
    (fun a => Sq.zid' o.l (S a).anc.head!.2 (S a).files[c.ix o.l]!.fw) (fun a b => Sq.dig' 1 rNx (C a b).enc 32) fun _ _ _ => ?_
  · simpa only [stm, stateOf] using this
  generalize List.map _ _ = L
  unfold redo stateOf
  exact Tt.three (k := fun x y z _ => (L, SealLevels.fit 164 (le 4 ((S x).len + 1) ++ tipOf c bs ++ (U x y).anc.head!.1 ++ (U x y).files[min (c.ix (U x y).len) 1023]!.nr.1 ++
      if (U x y).len = c.stop then zero 32 else z.get!) ++
      (hc 12 (u.zipIdx.flatMap fun z => hc z.2 z.1) ++ body u))) (led' (c := c) n bs) (fun x => Sq.step' c n (S x) (zf 196 (le 4 ((S x).len + 1)) ++ body u))
    (fun x y => Sq.zid' (U x y).len (U x y).anc.head!.2 (U x y).files[min (c.ix (U x y).len) 1023]!.fw) fun _ _ _ => ⟨.done _, fun _ => rfl⟩
end ByteValidator.ColumnReadings
