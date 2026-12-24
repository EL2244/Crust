import WalletProgram.NetMessages
/-! Cards that devices issue, on a clean list: one key an avk, one owner a key, one card a tag. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
variable (S : Setup)
structure Ac where (s : W4) (c : Card W4) (ks : List (W4 × W4)) (cs : List W4) (zk : List Nat)
namespace Ac
variable (x : Ac)
abbrev vr := x.c.view S.o (sd S x.s)
abbrev seed := x.c.seed S.o (sd S x.s)
abbrev tx : Text := ⟨1, x.c.t.toNat, 0, 0, x.zk⟩
abbrev lb := lab S.net x.c.label [1, x.c.t.toNat, 0, 0, x.c.n]
abbrev lk := TransparentLane.pkOf S.net x.s.toNat (x.lb S)
def key : Key := ⟨x.c.avk S.o S.b0.d (sd S x.s), x.vr S, x.c.t.toNat, if x.zk = [] then none else x.tx⟩
def quo : Quo W4 := ⟨x.c.t, x.ks, S.o.H DomainTagNumber.hv [x.vr S]⟩
abbrev sh := sd S x.s :: S.o.num (2 : Nat) :: x.c.label :: x.c.lz :: (val S.o).n x.c.t :: (x.quo S).lv S.o
abbrev lam := hN S.net 2 [x.c.t.toNat, troot S.net 5 7 (view S.net S.o x.tx (x.vr S)).ws, 0]
structure Ok : Prop where
  (root : x.c.root = root S.o DomainTagNumber.kn S.b0.d ((x.quo S).lv S.o)) (n : x.ks.length = x.c.n) (le : x.c.t.toNat ≤ x.c.n ∧ x.c.n ≤ 2 ^ S.b0.d)
  (own : x.ks[x.c.place]? = some (KL S (x.seed S))) (key : x.c.key = (KL S (x.seed S)).1)
  z : x.zk ≠ [] → x.zk.length = x.c.n ∧ x.zk.Nodup ∧ (∀ u ∈ x.zk, u < 2 ^ 256) ∧ x.zk[x.c.place]? = some (x.lk S)
  one : x.c.single = true → x.c.t = 1 ∧ x.c.n = 1 ∧ x.zk ≠ [] ∧ ∃ i < S.T.cap, x.c.label = S.o.num i
  many : x.c.single = false → 2 ≤ x.c.n ∧ x.c.vr = S.o.H DomainTagNumber.vr (x.c.label :: x.c.lz :: x.cs) ∧ x.cs[x.c.place]? = some (S.o.H DomainTagNumber.acc (x.sh S)) ∧ if x.zk = [] then x.c.lz = .z else x.c.lz = x.tx.lz S.net ∧ x.c.lz ≠ .z
end Ac
def ln (t : Nat) (l : List Nat) : Call := .lane (216 + t) (l.map .ofNat)
def trC (n : Prim) : Nat → List Nat → List Call
  | f + 1, l@(_ :: _ :: _) => let a := l.take ((l.length + 1) / 2); let b := l.drop ((l.length + 1) / 2); ln 5 [troot n 5 f a, troot n 5 f b] :: (trC n f a ++ trC n f b) | _, _ => []
def cardC (s : W4) (c : Card W4) : List (Safe.Call W4) := let o := S.o; let w := sd S s
  [(DomainTagNumber.acc, [ChainCircuits.sub o w 3 [], o.num (3 : Nat), o.num c.single.toNat, c.avk o S.b0.d w, c.label, o.num c.n, o.num c.place, c.key, c.lz]), (DomainTagNumber.au, [(val o).pk c.t 1 (.ofNat S.b0.d) 0, c.root, o.H DomainTagNumber.hv [c.view o w]]), (DomainTagNumber.hv, [c.view o w])]
def Ac.calls (x : Ac) : Cs := let o := S.o; let h (i : Nat) := [x.s.toNat, x.lb S, 1, i]; let v := view S.net o x.tx (x.vr S); let r := (ChainCircuits.key o (x.vr S) 7 0).toNat
  { D := [(DomainTagNumber.acc, [sd S x.s, o.num (if x.c.single then 0 else 1 : Nat), x.c.label]), (DomainTagNumber.key, [x.seed S, o.num (4 : Nat), o.num (0 : Nat)]), (DomainTagNumber.key, [x.seed S, o.num (5 : Nat), o.num S.b0.alg]),
      (DomainTagNumber.key, [x.vr S, o.num (7 : Nat), o.num (0 : Nat)]), (DomainTagNumber.vr, x.c.label :: x.c.lz :: x.cs), (DomainTagNumber.acc, x.sh S)] ++ (cardC S x.s x.c ++ (polQ o S.b0.d 1 (x.quo S) ++ (rootIn o DomainTagNumber.kn S.b0.d ((x.quo S).lv o)).map (DomainTagNumber.kn, ·)))
    X := [ln 87 [x.s.toNat], .kg (ChainCircuits.key o (x.seed S) 5 S.b0.alg), .lkg (.ofNat (hN S.net 84 (h 0))) (.ofNat (hN S.net 84 (h 2))), ln 84 (h 0), ln 84 (h 2), ln 88 [x.c.label.toNat, 1, x.c.t.toNat, 0, 0, x.c.n],
      ln 19 (x.tx.less ++ x.zk), ln 89 [r], ln 4 [255, hN S.net 89 [r]], ln 2 [x.c.t.toNat, troot S.net 5 7 v.ws, 0]] ++ trC S.net 7 v.ws }
structure Pre : Prop where (num : Safe.NumInj S.o) (d : S.b0.d ≤ 6) (pk : ∀ a b, TransparentLane.pkOf S.net a b < 2 ^ 256)
variable {S} {a : Cs} (g : Good S a)
theorem root_inj {o : Ops W4} {D t} (c : NC o.H (zero o) D) : ∀ d {xs ys : List W4}, (rootIn o t d xs).map (t, ·) ⊆ D → (rootIn o t d ys).map (t, ·) ⊆ D → zero o ∉ xs → zero o ∉ ys →
    xs.length ≤ 2 ^ d → ys.length ≤ 2 ^ d → root o t d xs = root o t d ys → xs = ys
  | _, [], [], _, _, _, _, _, _, _ => rfl
  | 0, [], _ :: _, _, _, _, v, _, _, e => (v (mem_cons.2 (.inl e))).elim
  | 0, _ :: _, [], _, _, u, _, _, _, e => (u (mem_cons.2 (.inl e.symm))).elim
  | 0, [_], [_], _, _, _, _, _, _, e => congrArg ([·]) e
  | 0, _ :: _ :: _, _, _, _, _, _, l, _, _ | 0, _, _ :: _ :: _, _, _, _, _, _, l, _ => by simp at l
  | _ + 1, [], _ :: _, _, q, _, _, _, _, e => (c.ne (q (.head _)) e.symm).elim
  | _ + 1, _ :: _, [], p, _, _, _, _, _, e => (c.ne (p (.head _)) e).elim
  | d + 1, x :: xs, y :: ys, p, q, u, v, l, m, e => by
    have k := (c.args (p (.head _)) (q (.head _)) e).2; simp only [rootIn, cons_append, map_cons, map_append, cons_subset, append_subset, cons.injEq, and_true] at p q k
    rw [← take_append_drop (2 ^ d) (x :: xs), root_inj c d p.2.1 q.2.1 (mt mem_of_mem_take u) (mt mem_of_mem_take v) (length_take_le ..) (length_take_le ..) k.1,
      root_inj c d p.2.2 q.2.2 (mt mem_of_mem_drop u) (mt mem_of_mem_drop v) (by rw [length_drop]; omega) (by rw [length_drop]; omega) k.2, take_append_drop]
theorem ofNat_inj : ∀ {l r : List Nat}, (∀ u ∈ l, u < 2 ^ 256) → (∀ u ∈ r, u < 2 ^ 256) → l.map W4.ofNat = r.map W4.ofNat → l = r := fun {l r} p q e => by
  have := congrArg (map W4.toNat) e; rwa [map_map, map_map, map_congr_left (f := W4.toNat ∘ W4.ofNat) (g := id) fun u m => W4.toNat_ofNat (p u m), map_congr_left (f := W4.toNat ∘ W4.ofNat) (g := id) fun u m => W4.toNat_ofNat (q u m), map_id, map_id] at this
include g
theorem ln_inj {t u l r} (p : ln t l ∈ a.list) (q : ln u r ∈ a.list) (e : hN S.net t l = hN S.net u r) : t = u ∧ ((∀ u ∈ l, u < 2 ^ 256) → (∀ u ∈ r, u < 2 ^ 256) → l = r) :=
  let k := Call.lane.inj (g.same _ p _ q _ rfl rfl (congrArg some (W4.toNat_inj e).symm)); ⟨by omega, fun x y => ofNat_inj x y k.2⟩
omit g in
theorem troot_lt {n f l} (h : ∀ u ∈ l, u < 2 ^ 256) : troot n 5 f l < 2 ^ 256 := by
  unfold troot; split; exact W4.toNat_lt _; cases l; exact Nat.two_pow_pos _; exact h _ (.head _)
theorem troot_inj : ∀ f {l r : List Nat}, trC S.net f l ⊆ a.list → trC S.net f r ⊆ a.list → (∀ u ∈ l, u < 2 ^ 256) → (∀ u ∈ r, u < 2 ^ 256) → l.length = r.length → l.length ≤ 2 ^ f →
    troot S.net 5 f l = troot S.net 5 f r → l = r
  | _, [], [], _, _, _, _, _, _, _ => rfl
  | f, [_], [_], _, _, _, _, _, _, e => congrArg ([·]) (by cases f <;> exact e)
  | 0, _ :: _ :: _, _, _, _, _, _, _, l, _ => by simp at l
  | f + 1, i :: j :: l, i' :: j' :: r, p, q, u, v, n, m, e => by
    simp only [trC, troot, cons_subset, append_subset] at p q e; generalize i :: j :: l = l at *; generalize i' :: j' :: r = r at *
    have b {l : List Nat} (u : ∀ u ∈ l, u < 2 ^ 256) (k) : (∀ u ∈ l.take k, u < 2 ^ 256) ∧ ∀ u ∈ l.drop k, u < 2 ^ 256 := ⟨fun _ z => u _ (mem_of_mem_take z), fun _ z => u _ (mem_of_mem_drop z)⟩
    have k := (ln_inj g p.1 q.1 e).2 (lt2 (troot_lt (b u _).1) (troot_lt (b u _).2)) (lt2 (troot_lt (b v _).1) (troot_lt (b v _).2)); simp only [cons.injEq, and_true] at k
    rw [← take_append_drop ((l.length + 1) / 2) l, troot_inj f p.2.1 q.2.1 (b u _).1 (b v _).1 (by simp [n]) (by rw [length_take]; omega) k.1,
      troot_inj f p.2.2 q.2.2 (b u _).2 (b v _).2 (by simp [n]) (by rw [length_drop]; omega) k.2, take_append_drop]
variable (P : Pre S)
include P
theorem au_eq {s s' c c'} (p : cardC S s c ⊆ a.D) (q : cardC S s' c' ⊆ a.D) (e : c.avk S.o S.b0.d (sd S s) = c'.avk S.o S.b0.d (sd S s')) : c.t = c'.t ∧ c.root = c'.root ∧ c.view S.o (sd S s) = c'.view S.o (sd S s') := by
  simp only [cardC, cons_subset] at p q; have k := (g.nc.args p.2.1 q.2.1 e).2; simp only [cons.injEq, and_true] at k
  exact ⟨(P.num.pk k.1).1, k.2.1, (cons.inj (g.nc.args p.2.2.1 q.2.2.1 k.2.2).2).1⟩
theorem tag_eq {s c c'} (p : cardC S s c ⊆ a.D) (q : cardC S s c' ⊆ a.D) (b : c.n < 2 ^ 256 ∧ c.place < 2 ^ 256 ∧ c'.n < 2 ^ 256 ∧ c'.place < 2 ^ 256) (e : c.tag S.o S.b0.d (sd S s) = c'.tag S.o S.b0.d (sd S s)) :
    c = { c' with vr := c.vr } ∧ c.view S.o (sd S s) = c'.view S.o (sd S s) := by
  have k := (g.nc.args (p (.head _)) (q (.head _)) e).2; simp only [cons.injEq, true_and, and_true] at k; obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k; obtain ⟨u, v, w⟩ := au_eq g P p q k2
  have k1 := P.num _ _ (by cases c.single <;> decide) (by cases c'.single <;> decide) k1; have k4 := P.num _ _ b.1 b.2.2.1 k4; have k5 := P.num _ _ b.2.1 b.2.2.2 k5
  refine ⟨?_, w⟩; clear p q b e w k2; cases c; cases c'; simp only [Card.mk.injEq] at *; refine ⟨?_, k3, u, k4, k5, v, trivial, k6, k7⟩; exact (by decide : ∀ x y : Bool, x.toNat = y.toNat → x = y) _ _ k1
variable {x y : Ac} (p : (x.calls S).Sub a) (q : (y.calls S).Sub a)
omit g P in
theorem inX (p : (x.calls S).Sub a) : (x.calls S).X ⊆ a.list := fun _ m => mem_append_right _ (p.X m)
omit g P in
theorem inC (p : (x.calls S).Sub a) : cardC S x.s x.c ⊆ a.D := fun _ m => p.D (mem_append_right _ (mem_append_left _ m))
include p q
theorem seed_eq (e : x.seed S = y.seed S) : x.s = y.s ∧ x.c.single = y.c.single ∧ x.c.label = y.c.label := by
  have k := (g.nc.args (p.D (.head _)) (q.D (.head _)) e).2; simp only [cons.injEq, and_true] at k
  have u := (ln_inj g (inX p (.head _)) (inX q (.head _)) (congrArg W4.toNat k.1)).2 (by simp [W4.toNat_lt, -Nat.reducePow]) (by simp [W4.toNat_lt, -Nat.reducePow])
  have v := P.num _ _ (by split <;> decide) (by split <;> decide) k.2.1
  exact ⟨W4.toNat_inj (cons.inj u).1, by revert v; cases x.c.single <;> cases y.c.single <;> simp, k.2.2⟩
theorem leaf_eq (e : (KL S (x.seed S)).1 = (KL S (y.seed S)).1) : x.seed S = y.seed S :=
  (cons.inj (g.nc.args (p.D (.tail _ (.tail _ (.head _)))) (q.D (.tail _ (.tail _ (.head _)))) (Call.kg.inj (g.same _ (inX p (.tail _ (.head _))) _ (inX q (.tail _ (.head _))) _ rfl rfl (congrArg some e.symm)))).2).1
omit g P p q in
theorem lk_val : (Call.lkg (.ofNat (hN S.net 84 [x.s.toNat, x.lb S, 1, 0])) (.ofNat (hN S.net 84 [x.s.toNat, x.lb S, 1, 2]))).val S = some (.ofNat (x.lk S)) := by
  simp only [Call.val, W4.toNat_ofNat hN_lt]; rfl
omit P in
theorem leaf_ne : (KL S (x.seed S)).1 ≠ .ofNat (y.lk S) := fun e => nomatch (show Call.kg _ = Call.lkg _ _ from g.same _ (inX p (.tail _ (.head _))) _ (inX q (.tail _ (.tail _ (.head _)))) _ rfl (congrArg some e) lk_val)
variable (u : x.Ok S) (v : y.Ok S)
include u
omit g p q in
theorem small : x.c.t.toNat ≤ 64 ∧ x.c.n ≤ 64 ∧ x.c.place < x.c.n := by
  have := u.le; have := Nat.pow_le_pow_right (n := 2) (by decide) P.d; have := (List.getElem?_eq_some_iff.1 u.own).1; have := u.n; omega
include v
theorem lk_eq (e : x.lk S = y.lk S) : x.s = y.s ∧ x.c.label = y.c.label ∧ x.c.t.toNat = y.c.t.toNat ∧ x.c.n = y.c.n := by
  have k : Call.lkg _ _ = Call.lkg _ _ := g.same _ (inX p (.tail _ (.tail _ (.head _)))) _ (inX q (.tail _ (.tail _ (.head _)))) _ rfl lk_val (e ▸ lk_val)
  have k := congrArg W4.toNat (Call.lkg.inj k).1; rw [W4.toNat_ofNat hN_lt, W4.toNat_ofNat hN_lt] at k; have := small P u; have := small P v
  have b (z : Ac) : ∀ u ∈ [z.s.toNat, z.lb S, 1, 0], u < 2 ^ 256 := by simp [W4.toNat_lt, lab, hN_lt, -Nat.reducePow]
  have k := (ln_inj g (inX p (by simp [Ac.calls])) (inX q (by simp [Ac.calls])) k).2 (b x) (b y); simp only [cons.injEq] at k
  have j := (ln_inj g (inX p (by simp [Ac.calls])) (inX q (by simp [Ac.calls])) k.2.1).2 (by simp [W4.toNat_lt, -Nat.reducePow]; omega) (by simp [W4.toNat_lt, -Nat.reducePow]; omega); simp only [cons.injEq] at j
  exact ⟨W4.toNat_inj k.1, W4.toNat_inj j.1, j.2.2.1, j.2.2.2.2.2.1⟩
omit g p q v in
theorem tx_lt (n : x.zk ≠ []) : ∀ w ∈ x.tx.less ++ x.zk, w < 2 ^ 256 := by
  have := small P u; have z := u.z n; simp only [Text.less, forall_mem_append, forall_mem_cons]; exact ⟨⟨by omega, by omega, by omega, by omega, by omega, nofun⟩, z.2.2.1⟩
theorem vr_eq (e : x.vr S = y.vr S) : x.c.single = y.c.single ∧ x.c.label = y.c.label ∧ x.zk = y.zk := by
  have d (z : Ac) (p : (z.calls S).Sub a) := And.intro (p.D (.tail _ (.head _))) (p.D (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  simp only [Ac.vr, Card.view] at e; cases i : x.c.single <;> cases j : y.c.single <;> simp only [i, j, ite_true, Bool.false_eq_true, ite_false] at e
  · obtain ⟨-, a1, -, a2⟩ := u.many i; obtain ⟨-, b1, -, b2⟩ := v.many j; have k := (g.nc.args (d x p).2 (d y q).2 (a1.symm.trans (e.trans b1))).2; simp only [cons.injEq] at k
    refine ⟨rfl, k.1, ?_⟩; split at a2 <;> split at b2 <;> rename_i m n; exact m.trans n.symm; exact (b2.2 (k.2.1 ▸ a2)).elim; exact (a2.2 (k.2.1 ▸ b2)).elim
    have l := a2.1.symm.trans (k.2.1.trans b2.1); rw [Text.lz, Text.lz, ite_eq_left (all_eq_true.2 fun w z => decide_eq_true (tx_lt P u m w z)), ite_eq_left (all_eq_true.2 fun w z => decide_eq_true (tx_lt P v n w z))] at l
    have l := congrArg W4.toNat l; rw [W4.toNat_ofNat hN_lt, W4.toNat_ofNat hN_lt] at l
    exact (append_inj ((ln_inj g (inX p (by simp [Ac.calls])) (inX q (by simp [Ac.calls])) l).2 (tx_lt P u m) (tx_lt P v n)) rfl).2
  · cases (g.nc.args (d x p).2 (d y q).1 ((u.many i).2.1.symm.trans e)).1
  · cases (g.nc.args (d x p).1 (d y q).2 (e.trans (v.many j).2.1)).1
  · obtain ⟨k1, -, k2⟩ := seed_eq g P p q (cons.inj (g.nc.args (d x p).1 (d y q).1 e).2).1; obtain ⟨a1, a2, a3, -⟩ := u.one i; obtain ⟨b1, b2, b3, -⟩ := v.one j
    have f {z : Ac} (u : z.Ok S) (n : z.c.n = 1) (m : z.zk ≠ []) : z.zk = [z.lk S] := by
      obtain ⟨l, -, -, o⟩ := u.z m; obtain ⟨w, e⟩ := length_eq_one_iff.1 (l.trans n); rw [e] at o ⊢; rw [mem_singleton.1 (mem_of_getElem? o)]
    exact ⟨rfl, k2, by rw [f u a2 a3, f v b2 b3, Ac.lk, Ac.lk, Ac.lb, Ac.lb, k1, k2, a1, a2, b1, b2]⟩
/-- one key and one policy an avk -/
theorem key_eq (e : (x.key S).au = (y.key S).au) : x.key S = y.key S ∧ x.quo S = y.quo S ∧ x.c.single = y.c.single ∧ x.c.label = y.c.label ∧ x.zk = y.zk := by
  obtain ⟨t, r, w⟩ := au_eq g P (inC p) (inC q) e; obtain ⟨i, l, z⟩ := vr_eq g P p q u v w
  have d (z : Ac) (p : (z.calls S).Sub a) := append_subset.1 (append_subset.1 (append_subset.1 p.D).2).2
  have c (z : Ac) (p : (z.calls S).Sub a) k (m : k ∈ z.ks) : (DomainTagNumber.kl, [k.1, k.2]) ∈ a.D := (d z p).1 (.tail _ (mem_append_right _ (mem_map_of_mem m)))
  have nz (z : Ac) (p : (z.calls S).Sub a) : zero S.o ∉ (z.quo S).lv S.o := fun m => let ⟨k, m, e⟩ := mem_map.1 m; g.nc.ne (c z p k m) e
  have k := root_inj g.nc _ (d x p).2 (d y q).2 (nz x p) (nz y q) (by simpa [Quo.lv, Ac.quo, u.n] using u.le.2) (by simpa [Quo.lv, Ac.quo, v.n] using v.le.2) (u.root.symm.trans (r.trans v.root))
  have k : x.ks = y.ks := ext_getElem (by simpa [Quo.lv, Ac.quo] using congrArg length k) fun n h1 h2 => by
    have j := congrArg (·[n]?) k; simp only [Quo.lv, Ac.quo, getElem?_map, getElem?_eq_getElem h1, getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at j
    have := (g.nc.args (c x p _ (getElem_mem h1)) (c y q _ (getElem_mem h2)) j).2; simp only [cons.injEq, and_true] at this; exact Prod.ext this.1 this.2
  exact ⟨by simp only [Ac.key, Ac.tx, Ac.vr] at e ⊢; rw [e, w, t, z], by simp only [Ac.quo, Ac.vr]; rw [t, k, w], i, l, z⟩
omit g q v in
theorem key_ok : KeyOk S a (x.key S) (x.quo S) := ⟨(append_subset.1 (append_subset.1 (append_subset.1 p.D).2).2).1, by rw [Ac.key, Card.avk, u.root]; rfl, rfl, fun z m => by
  obtain ⟨n, e⟩ := Option.ite_none_left_eq_some.1 m; cases e; have k := u.z n; exact ⟨rfl, rfl, k.1.trans u.n.symm, n, k.2.1, tx_lt P u n⟩⟩
omit g P p q v in
theorem at_own {vk} (h : At (x.quo S) (x.key S) x.c.place vk) : vk = (KL S (x.seed S)).1 ∨ x.zk ≠ [] ∧ vk = .ofNat (x.lk S) := by
  rcases h with ⟨_, m, e⟩ | ⟨z, m, _, n, e⟩; · cases u.own.symm.trans m; exact .inl e
  obtain ⟨k, f⟩ := Option.ite_none_left_eq_some.1 m; cases f; cases (u.z k).2.2.2.symm.trans n; exact .inr ⟨k, e⟩
omit g P p q in
theorem one_au (i : x.c.n = 1) (j : y.c.n = 1) (s : x.s = y.s) (l : x.c.label = y.c.label) : (x.key S).au = (y.key S).au := by
  have f {z : Ac} (u : z.Ok S) (n : z.c.n = 1) : z.c.single = true ∧ z.ks = [KL S (z.seed S)] := by
    obtain ⟨w, e⟩ := length_eq_one_iff.1 (u.n.trans n); have o := u.own; rw [e] at o ⊢
    exact ⟨Decidable.byContradiction fun c => by have := (u.many (by simpa using c)).1; omega, by rw [mem_singleton.1 (mem_of_getElem? o)]⟩
  simp only [Ac.key, Card.avk, u.root, v.root, Ac.quo, Quo.lv, f u i, f v j, Ac.seed, Card.view, Card.seed, s, l, (u.one (f u i).1).1, (v.one (f v j).1).1, ite_true]
/-- one lane key under one leaf: one account (for a shared account the view leaf gives the view root) -/
theorem lam_au (e : x.lk S = y.lk S) (m : x.zk ≠ []) (n : y.zk ≠ []) {w} (i : w = x.lam S) (j : w = y.lam S) : (x.key S).au = (y.key S).au := by
  obtain ⟨s, l, t, c⟩ := lk_eq g P p q u v e; have zx := u.z m; have zy := v.z n; have := small P u
  by_cases o : y.c.n = 1; exact one_au u v (c.trans o) o s l
  have ns {z : Ac} (u : z.Ok S) (o : z.c.n ≠ 1) : z.c.single = false := Bool.eq_false_iff.2 fun h => o (u.one h).2.1
  have b (z : Ac) : ∀ u ∈ (view S.net S.o z.tx (z.vr S)).ws, u < 2 ^ 256 := by simp only [view, forall_mem_append, forall_mem_map]; exact ⟨fun _ _ => hN_lt, by split <;> simp [hN_lt, -Nat.reducePow]⟩
  have k := (ln_inj g (inX p (by simp [Ac.calls])) (inX q (by simp [Ac.calls])) (i.symm.trans j)).2 (by simp [troot_lt (b x), -Nat.reducePow]; omega) (by simp [troot_lt (b y), -Nat.reducePow]; omega)
  have k := troot_inj g 7 (append_subset.1 (inX p)).2 (append_subset.1 (inX q)).2 (b x) (b y) (by simp [view, zx.1, zy.1, c, o]) (by simp [view, zx.1, c, o]; omega) (cons.inj (cons.inj k).2).1
  simp only [view, zx.1, zy.1, c, o, ite_false] at k; have k := (cons.inj (append_inj' k rfl).2).1
  have k := (ln_inj g (inX p (by simp [Ac.calls])) (inX q (by simp [Ac.calls])) k).2 (lt2 (by decide) hN_lt) (lt2 (by decide) hN_lt)
  have k := (ln_inj g (inX p (by simp [Ac.calls])) (inX q (by simp [Ac.calls])) (cons.inj (cons.inj k).2).1).2 (by simp [W4.toNat_lt, -Nat.reducePow]) (by simp [W4.toNat_lt, -Nat.reducePow])
  have r := (cons.inj (g.nc.args (p.D (by simp [Ac.calls])) (q.D (by simp [Ac.calls])) (W4.toNat_inj (cons.inj k).1)).2).1
  obtain ⟨-, a1, a2, -⟩ := u.many (ns u (c ▸ o)); obtain ⟨-, b1, b2, -⟩ := v.many (ns v o); have z := (vr_eq g P p q u v r).2.2
  have r' := r; simp only [Ac.vr, Card.view, ns u (c ▸ o), ns v o, Bool.false_eq_true, ite_false] at r'
  have cs := (cons.inj (cons.inj (g.nc.args (p.D (by simp [Ac.calls])) (q.D (by simp [Ac.calls])) (a1.symm.trans (r'.trans b1))).2).2).2
  have pl : x.c.place = y.c.place := (getElem?_inj (by omega) zx.2.1).1 (by rw [zx.2.2.2, z, zy.2.2.2, e])
  have h := (g.nc.args (p.D (by simp [Ac.calls])) (q.D (by simp [Ac.calls])) (Option.some.inj (a2.symm.trans (cs ▸ pl ▸ b2)))).2; simp only [cons.injEq] at h
  simp only [Ac.key, Card.avk, u.root, v.root, h.2.2.2.2.2, UInt64.toNat_inj.1 t]; rw [show x.c.view .. = _ from r]
omit q v in
/-- the text that a device reads for a card with the fields of x -/
theorem text_tie {Q d en c zk t} (e : c = { x.c with vr := c.vr }) (l : ln 19 ([1, c.t.toNat, 0, 0, zk.length] ++ zk) ∈ a.list) (h : text S.net S.o Q d x.s.toNat c en (some ⟨1, c.t.toNat, 0, 0, zk⟩) = some t) : t = x.tx ∧ x.zk ≠ [] := by
  rw [e] at h l; unfold text at h; split at h; cases h; split at h <;> rename_i s
  · cases h; obtain ⟨a1, a2, a3, -⟩ := u.one s; obtain ⟨k, -, -, o⟩ := u.z a3; obtain ⟨w, f⟩ := length_eq_one_iff.1 (k.trans a2); rw [f] at o
    exact ⟨by rw [Ac.tx, f, ← mem_singleton.1 (mem_of_getElem? o), Ac.lk, Ac.lb, a1, a2]; rfl, a3⟩
  · obtain ⟨f, k⟩ := Option.filter_eq_some_iff.1 h; cases f; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at k; obtain ⟨-, -, -, z⟩ := u.many (by simpa using s)
    split at z; exact (k.1.2 z).elim; rename_i n; have j := k.1.1.trans z.1; have nz := k.1.1 ▸ k.1.2; rw [Text.lz] at j nz; split at nz; swap; exact (nz rfl).elim
    rename_i b; rw [ite_eq_left b, Text.lz, ite_eq_left (all_eq_true.2 fun w z => decide_eq_true (tx_lt P u n w z))] at j; have j := congrArg W4.toNat j; rw [W4.toNat_ofNat hN_lt, W4.toNat_ofNat hN_lt] at j
    exact ⟨congrArg (Text.mk _ _ _ _) (append_inj ((ln_inj g l (inX p (by simp [Ac.calls])) j).2 (fun w z => of_decide_eq_true (all_eq_true.1 b w z)) (tx_lt P u n)) rfl).2, n⟩
omit P p q u v in
/-- a lane message names its txid and leaf -/
theorem lane_msg (hh : S.c.P.h = hB S.net.H fun _ => true) (N : Lane.NoCol (S.c.lim a.B).P) (up : S.c.up = W4.toNat) {k y z m v lam w X} (h : laneMsg (S.c.lim a.B) y z m v lam = some w) (M : Msg S a k (.ofNat w) X) :
    m = X ∧ ∃ t ∈ k.z, lam ∈ (view S.net S.o t k.vr).leaves.map (lw S.net) := by
  simp only [laneMsg, Option.bind_eq_some_iff] at h; obtain ⟨-, -, cx, h1, mu, h2, h3⟩ := h
  have val {t l w} (h : (S.c.lim a.B).P.h t l = some w) : ln t l ∈ a.list ∧ w = hN S.net t l := by
    obtain ⟨m, h⟩ := Option.ite_none_right_eq_some.1 h; rw [hh] at h; exact ⟨Cs.lane (mem_map_of_mem (f := toW) m), (Option.some.inj (Option.ite_none_right_eq_some.1 h).2).symm⟩
  rcases M with ⟨⟨c, i, e⟩, -⟩ | ⟨t, i, f, mu', lam', br, e, w', j1, j2, j3, j4, j5⟩
  · exact nomatch (show Call.pool .. = Call.lane .. from g.same _ (Cs.pool (.inl i)) _ (val h3).1 _ rfl (congrArg some e) (by rw [(val h3).2]; exact congrArg some (W4.ofNat_toNat _).symm))
  · have j4 := congrArg W4.toNat j4; rw [W4.toNat_ofNat ((val h3).2 ▸ hN_lt), W4.toNat_ofNat ((val j3).2 ▸ hN_lt)] at j4; subst j4
    have k := (N.h h3 j3).2; simp only [cons.injEq] at k; obtain ⟨rfl, rfl, -⟩ := k; cases Lane.mu_inj N h2 j1
    have k := (N.h h1 (j2.trans (by simp [Sec.tx, Lane.Tx.eff, h1]))).2; simp only [cons.injEq] at k
    exact ⟨W4.toNat_inj (up ▸ k.2.2.1), t, i, j5⟩
omit P p q u v in
theorem pool_msg (hh : S.c.P.h = hB S.net.H fun _ => true) {k au q X} (r : Ran S.o S.b0.par a.D (au, q)) (t : q.tau = none) (c : ∃ y ∈ a.D, S.o.H y.1 y.2 = q.msg S.o S.b0.par) (M : Msg S a k (q.msg S.o S.b0.par) X) :
    au = k.au ∧ q.hd.m S.o S.b0.par = X := by
  rcases M with M | ⟨_, _, _, _, _, _, _, _, _, _, j, e, _⟩; exact M.2 _ _ r t rfl
  obtain ⟨m, h⟩ := Option.ite_none_right_eq_some.1 j; rw [hh] at h; cases (Option.ite_none_right_eq_some.1 h).2; obtain ⟨y, i, c⟩ := c
  exact nomatch (show Call.pool .. = Call.lane .. from g.same _ (Cs.pool (.inl i)) _ (Cs.lane (mem_map_of_mem (f := toW) m)) _ rfl (congrArg some (c.trans (e.trans (W4.ofNat_toNat _)))) rfl)
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.lam_au
#print axioms LedgerRules.HushGames.OnceLinks.text_tie
#print axioms LedgerRules.HushGames.OnceLinks.lane_msg
#print axioms LedgerRules.HushGames.OnceLinks.pool_msg
#print axioms LedgerRules.HushGames.OnceLinks.key_eq
#print axioms LedgerRules.HushGames.OnceLinks.lk_eq
#print axioms LedgerRules.HushGames.OnceLinks.tag_eq
#print axioms LedgerRules.HushGames.OnceLinks.troot_inj
