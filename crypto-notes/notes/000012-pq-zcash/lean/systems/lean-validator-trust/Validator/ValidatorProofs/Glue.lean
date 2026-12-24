import Validator.ValidatorProofs.GlueIface
import Validator.ValidatorProofs.CoinLengths
import Validator.ValidatorProofs.SidBindsList
import Validator.ValidatorProofs.Frame
import Validator.ValidatorProofs.GFmt
/-! What an accepting run gives, item by item, for any claim Q that the seals prove. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open _root_.ByteValidator.Core SealLevels
section
variable {α β : Type}
theorem orE_ok {e} {o : Option α} {a} : orE e o = .ok a ↔ o = some a := by cases o <;> simp [orE, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
theorem bind_ok {x : Except String α} {f : α → Except String β} {b} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
theorem pure_ok {a b : α} : (pure a : Except String α) = .ok b ↔ a = b := by simp [pure, Except.pure]
theorem test_ok {p : Prop} [Decidable p] {u} : test p = some u ↔ p := by simp [test]
theorem mapE {f : α → Except String β} : ∀ {l : List α} {r}, l.mapM f = .ok r → List.Forall₂ (f · = .ok ·) l r
  | [], _, h => pure_ok.1 h ▸ .nil
  | _ :: _, _, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨_, a, _, b, rfl⟩ := h
    exact .cons a (mapE b)
theorem mapO {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → List.Forall₂ (f · = some ·) l r
  | [], _, h => Option.some.inj h ▸ .nil
  | _ :: _, _, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, a, _, b, rfl⟩ := h
    exact .cons a (mapO b)
theorem f2l {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) : ∀ a ∈ l, ∃ b ∈ r, R a b := by
  induction h with
  | nil => nofun
  | cons x _ ih => exact List.forall_mem_cons.2 ⟨⟨_, .head _, x⟩, fun a m => (ih a m).imp fun _ y => ⟨.tail _ y.1, y.2⟩⟩
theorem f2r {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) : ∀ b ∈ r, ∃ a ∈ l, R a b := f2l h.flip
end
variable {g : Log}
theorem rnds_ok {hd stub no d0} (l : hd.length = 96) (ls : stub.length = 420) : ∀ n ≤ 7, ∀ {u}, rnds g hd stub no d0 n = some u → u.1.length = n ∧
    ∀ i r, u.1[i]? = some r → zbits i r.ans ∧ (r.pt.drop 64).take 60 = sl stub (60 * i) 60
  | 0, _, _, h => Option.some.inj h ▸ ⟨rfl, nofun⟩
  | n + 1, k, _, h => by
    simp only [rnds, Option.bind_eq_some_iff] at h
    obtain ⟨u, a, z, b, y, -, h⟩ := h
    split at h <;> cases h
    obtain ⟨rfl, t⟩ := rnds_ok l ls n (by omega) a
    refine ⟨by simp, fun i r e => ?_⟩
    rw [List.getElem?_append] at e
    split at e
    · exact t i r e
    obtain rfl : i = u.1.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
    cases (by simpa using e : _ = r)
    have q : (sl stub (60 * u.1.length) 60).length = 60 := sl_len (by omega)
    rw [qs, ← List.append_assoc, ← List.append_assoc] at b
    exact ⟨‹_›, (congrArg _ (CallFormat.gb_tail b CallFormat.roles.2.2.2 (by simp; omega) (by rw [qd, List.length_append]; erw [q]; simp))).trans (List.take_left' q)⟩
theorem octet_ok {st no o} (h : octet g st no = some o) : o.xs = (st.drop (8 * no)).take 8 ∧ o.ans = (List.range 7).map o.an ∧ (∀ i < 7, zbits i (o.an i)) ∧
    ∀ j < o.xs.length, o.xs[j]!.g % 8 = j ∧ ∀ i < 7, (((o.rs.map (·.pt)).getD i []).drop 64).take 60 = sl o.xs[j]!.stub (60 * i) 60 := by
  rw [octet] at h
  split at h <;> [skip; cases h]
  obtain ⟨⟨f, -⟩, k⟩ := ‹_ ∧ _›
  obtain ⟨u, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have s := f.2.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
  obtain ⟨n, t⟩ := rnds_ok (by simp only [List.length_append, s]) (by simp only [s]) 7 le_rfl e
  refine ⟨rfl, List.ext_getElem (by simp [Oc.ans, n]) fun i a _ => by simp [Oc.an, List.getElem?_eq_getElem a], fun i l => ?_, fun j l => ?_⟩
  · simpa [Oc.an, Oc.ans, n, l] using (t i _ (List.getElem?_eq_getElem (n ▸ l))).1
  · obtain ⟨-, a, b⟩ := k (_, j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem l))
    have : j < 8 := l.trans_le (List.length_take_le _ _)
    rw [getElem!_pos _ j l]
    exact ⟨by rw [b]; omega, fun i v => by rw [a]; simpa [n, v] using (t i _ (List.getElem?_eq_getElem (n ▸ v))).2⟩
theorem octets_ok {st os} (h : octets g st = some os) : (∀ o ∈ os, (∃ no, octet g st no = some o) ∧ ∀ x ∈ o.xs, x ∈ st) ∧ ∀ x ∈ st, ∃ o ∈ os, x ∈ o.xs := by
  refine ⟨fun o m => (f2r (mapO h) o m).elim fun no e => ⟨⟨no, e.2⟩, fun x u => List.mem_of_mem_drop (List.mem_of_mem_take ((octet_ok e.2).1 ▸ u))⟩, fun x m => ?_⟩
  obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
  obtain ⟨o, a, e⟩ := f2l (mapO h) (i / 8) (List.mem_range.2 (by omega))
  refine ⟨o, a, (octet_ok e).1 ▸ List.mem_iff_getElem?.2 ⟨i % 8, ?_⟩⟩
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem l]
theorem Path.mono {O O' : Str → Str → Prop} (h : ∀ d s, O d s → O' d s) {w} : ∀ {os d s}, Path O w os d s → Path O' w os d s
  | [], _, _, x => h _ _ x
  | _ :: _, _, _, ⟨s', x, y⟩ => ⟨s', h _ _ x, y.mono h⟩
theorem Octet.Sp.move {o o' : Octet} {S S' : Str → Prop} (h : ∀ s, S s → S' s) (p : o'.places = o.places)
    (d : ∀ i < 7, ((o'.pts.getD i []).drop 64).take 60 = ((o.pts.getD i []).drop 64).take 60) {j b} (x : o.Sp S j b) : o'.Sp S' j b :=
  have u : ∀ {i os s}, i < 7 → o.Under S i j os s → o'.Under S' i j os s := fun l y => by
    rw [Octet.Under, d _ l]; exact Path.mono (fun _ _ z => ⟨h _ z.1, z.2⟩) y
  ⟨u (by decide) x.1, u (by decide) x.2.1, fun i l => u (by omega) (x.2.2.1 i l), fun q m => u (by decide) (x.2.2.2 q (p ▸ m))⟩
theorem gave_iff {d p} : Gave g d p ↔ ∃ k : Lab, k.1 = d ∧ gr g p k :=
  ⟨fun ⟨a, e, h⟩ => ⟨labW a, h, a, e, rfl⟩, by rintro ⟨_, rfl, a, e, rfl⟩; exact ⟨a, e, rfl⟩⟩
theorem pth_iff : ∀ {os d s}, Path (Gave g) 32 os d s ↔ Pth (gr g) os d s
  | [], _, _ => gave_iff
  | _ :: _, _, _ => exists_congr fun _ => and_congr gave_iff pth_iff
theorem read_of {V} (b : Bij (gr g)) {z : Seal} {a} (n : z.trees.length ≤ z.roots.length) (h : z.Holds V (z.cols (z.roots.map (found g))) a) : z.Read V g a := by
  refine ⟨fun d p p' x y => ?_, _, fun i q t m => ?_, h⟩
  · obtain ⟨k, rfl, x'⟩ := gave_iff.1 x
    obtain ⟨k', e, y⟩ := gave_iff.1 y
    exact b.2 _ _ _ x' (Subtype.ext e ▸ y)
  · have l := (List.getElem?_eq_some_iff.1 m).1.trans_le n
    have e : ∀ u, t.Found g z.roots[i] q u ↔ Col (gr g) (dirs (lg t.n) q) ((16 * t.w + 87) / 88) z.roots[i] u := fun u => by
      simp only [Tree.Found, pth_iff, lg_eq]; rfl
    simp only [List.getD_eq_getElem _ _ l, e, Seal.cols, colsL, Option.mem_def.1 m, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, Option.bind_some]
    unfold found
    split
    exacts [.inl (Exists.choose_spec ‹_›), .inr ⟨rfl, not_exists.1 ‹_›⟩]
theorem ac_apx (aty x) : acOf g aty x = (apx g aty x).map (·.ac) := by
  simp [acOf, apx, arnds, aq, ads, Apx.ac, acoin, List.zipIdx, Option.bind_assoc, Option.map_eq_bind]
def stepOf (xs : List Stmt) : ℕ := (xs.headD default).step
def brOf (xs : List Stmt) : ℕ := (xs.headD default).br
variable {X : Type} (M : Mods X) (c : Cfg) (nf : Nets X) (fl : Files X) (Q : (Str → Prop) → Item → Prop)
abbrev Nets.of (xs : List Stmt) : Files X := (nf.kit (brOf xs)).at (stepOf xs)
def Proves : Prop := ∀ l, ListOk fl.nco l → (M.ver fl l).Safe (fun z Us => ∀ i ∈ l, Q (Spelled 3 (z.Holds (mkV M) (z.cols Us))) i) []
/-- The last clause of SealLevels.frame, for one kit. -/
def Fine (g : Log) : Prop := Bij (gr g) ∧ ∀ (x : {l // ListOk fl.nco l}) (sid : Lab) s r, (step0 _ fl.fd fl.aty).Ev (gr g) x sid →
  (M.ver fl x.1).verify g sid.1 s = some r → ∀ i ∈ x.1, Q (Spelled 3 (r.1.Holds (mkV M) (r.1.cols (r.2.1.map (found g))))) i
def Oc.ctx (o : Oc) : Str := le 2 (brOf o.xs) ++ (le 1 (stepOf o.xs) ++ (nf.of o.xs).tb.co6 o.six)
/-- i is the item of group j of o. -/
structure IsItem (g : Log) (o : Oc) (j : ℕ) (i : Item) : Prop where
  st : i.st = o.xs[j]!.cut
  ok : i.Ok (fl.nco i.st.step) ∧ i.st.step = stepOf o.xs ∧ i.st.K = (fl.at (stepOf o.xs)).tb.K ∧ i.st.g % 8 = j
  co : let T := (fl.at (stepOf o.xs)).tb; (i.oct T).ctx = T.co6 o.six ∧ (i.oct T).places = places (o.an 6)
  dg : ∀ T, ∀ k < 7, (((o.rs.map (·.pt)).getD k []).drop 64).take 60 = (((i.oct T).pts.getD k []).drop 64).take 60
  ac : i.pair → ∃ a, apx g fl.aty o.xs[j]! = some a ∧ a.ac = i.ac
def Got (g : Log) (ys : List Mined) (R : Report) : Prop := ∃ os : List Oc, R.octets = os.map (fun o => o.pub (places (o.an 6)) (o.ctx nf)) ∧
  (∀ o ∈ os, (∃ st no, octet g st no = some o) ∧ (∀ x ∈ o.xs, ∃ y ∈ ys, x ∈ y.st) ∧ ∀ i < 7, (nf.of o.xs).tb.okA i (o.an i)) ∧
  (∀ y ∈ ys, ∀ x ∈ y.st, ∃ o ∈ os, x ∈ o.xs) ∧ (∀ o ∈ os, ∀ j < o.xs.length, let fl := nf.kit (brOf o.xs); ∃ z ∈ R.seals,
    (∀ a, o.xs[j]!.g < o.xs[j]!.R → apx g fl.aty o.xs[j]! = some a → a.tag (brOf o.xs) ∈ R.apps) ∧ ∃ i, IsItem fl g o j i ∧
    ∀ Q, Fine M fl Q g → ∃ S : Str → Prop, Q S i ∧ ∀ s, S s → Spelled 3 (z.Read (mkV M) g) s) ∧
  ∀ p ∈ R.apps, ∃ o ∈ os, ∃ x ∈ o.xs, ∃ a, x.g < x.R ∧ apx g (nf.kit (brOf o.xs)).aty x = some a ∧ p = a.tag (brOf o.xs)
variable {M c nf fl}
theorem keep_at {b s} (h : b < 2 ^ 16 ∧ s < 2) (t : Str) : let u := le 2 b ++ (le 1 s ++ t)
    val (u.take 2) = b ∧ val ((u.drop 2).take 1) = s ∧ (u.drop 2).drop 1 = t := by
  simp only [List.take_left' (le_len _ _), List.drop_left' (le_len _ _), val_le, and_true]; omega
theorem items_ok {st no o u n} (h : octet g st no = some o) (e : itemsOf c (nf.kit n) g n o = some u) : brOf o.xs = n ∧ u.1 = o.pub (places (o.an 6)) (o.ctx nf) ∧
    (∀ i < 7, (nf.of o.xs).tb.okA i (o.an i)) ∧ ∀ j < o.xs.length, ∃ i ∈ u.2, i.Ok ((nf.kit n).nco i.st.step) → IsItem (nf.kit n) g o j i := by
  obtain ⟨-, a, z, d⟩ := octet_ok h
  obtain ⟨_, e0, e'⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨rfl, -⟩ := test_ok.1 e0
  obtain ⟨co, e1, e⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨l, e2, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨k1, k2, k3⟩ := Tables.coins7 (a ▸ e1)
  have k2 : co.take _ = Tables.co6 _ o.six := (congrArg (·.getD []) k2).symm
  refine ⟨rfl, by rw [k2, k3]; rfl, fun i v => ⟨z i v, k1 i v⟩, fun j v => ?_⟩
  obtain ⟨i, m, y⟩ := f2l (mapO e2) _ (List.getElem_mem v)
  rw [← getElem!_pos o.xs j v, mkItem] at y
  split at y <;> [skip; cases y]
  obtain ⟨p0, -, p2⟩ := ‹_ ∧ _›
  obtain ⟨ac, q, rfl⟩ := Option.map_eq_some_iff.1 y
  refine ⟨_, m, fun f => ⟨rfl, ⟨f, p0, p2, (d j v).1⟩, ⟨k2, k3⟩, fun _ i w => ((d j v).2 i w).trans ?_, fun p => ?_⟩⟩
  · simp [Item.oct, w, Stmt.cut, sl, List.take_take]
  · rw [if_pos (show o.xs[j]!.g < o.xs[j]!.R from of_decide_eq_true p), ac_apx] at q
    exact Option.map_eq_some_iff.1 q
theorem mem_split {α : Type} {p : α → Bool} {f : List α → List α} (h : ∀ l a, a ∈ l → a ∈ f l) (l a) (m : a ∈ l) : a ∈ split p f l :=
  List.mem_append.2 ((List.mem_append.1 ((List.filter_append_perm p l).mem_iff.2 m)).imp (h _ _) (h _ _))
theorem seal_ok {its z r} (h : sealV M fl g its z = .ok r) : ∀ n ∈ z.1, its[n]!.Ok (fl.nco its[n]!.st.step) ∧ ∀ Q, Fine M fl Q g →
    ∃ S : Str → Prop, Q S its[n]! ∧ ∀ s, S s → Spelled 3 (r.1.Read (mkV M) g) s := by
  simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨-, ok, _, e, ⟨y, rs, _⟩, v, -, t, rfl⟩ := h
  obtain ⟨k, rfl, e'⟩ := step0_of ⟨_, ok⟩ e
  intro n m
  have m : _ ∈ sortL _ := mem_split (mem_split fun _ _ => id) _ _ (List.mem_map_of_mem (f := (its[·]!)) m)
  exact ⟨ok.1 _ m, fun Q F => ⟨_, F.2 _ k _ _ e' v _ m, fun s x a w => read_of (z := {y with roots := rs}) F.1 t (x a w)⟩⟩
theorem proofs_ok {k : Blk} {r} (h : proofs M c (nf.kit k.br) g k = .ok r) : Got M nf g k.ys r.1 := by
  simp only [proofs, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨os, e1, u, e2, -, cv, zs, e3, ap, e4, rfl⟩ := h
  replace e1 := mapO e1
  replace e2 := mapO e2
  replace e4 := mapO e4
  have a : ∀ o ∈ os.flatten, ∃ y ∈ k.ys, (∃ no, octet g y.st no = some o) ∧ ∀ x ∈ o.xs, x ∈ y.st := fun o m => by
    obtain ⟨l, m, w⟩ := List.mem_flatten.1 m
    exact (f2r e1 l m).imp fun y v => ⟨v.1, (octets_ok v.2).1 o w⟩
  have cov : ∀ y ∈ k.ys, ∀ x ∈ y.st, ∃ o ∈ os.flatten, x ∈ o.xs := fun y m x w => by
    obtain ⟨l, v, t⟩ := f2l e1 y m
    exact ((octets_ok t).2 x w).imp fun o z => ⟨List.mem_flatten.2 ⟨l, v, z.1⟩, z.2⟩
  refine ⟨os.flatten, ?_, fun o m => ?_, cov, fun o m j v => ?_, fun p m => ?_⟩
  · generalize os.flatten = l at e2 a
    clear cv e3
    induction e2 with
    | nil => rfl
    | cons x _ ih =>
      obtain ⟨_, -, ⟨_, t⟩, -⟩ := a _ (.head _)
      exact congrArg₂ _ (items_ok t x).2.1 (ih fun o m => a o (.tail _ m))
  · obtain ⟨y, w, ⟨no, t⟩, b⟩ := a o m
    obtain ⟨_, -, x⟩ := f2l e2 o m
    exact ⟨⟨_, _, t⟩, fun x v => ⟨y, w, b x v⟩, (items_ok t x).2.2.1⟩
  · obtain ⟨y0, y1, ⟨_, t⟩, y2⟩ := a o m
    obtain ⟨q, w, x⟩ := f2l e2 o m
    obtain ⟨i, b, s⟩ := (items_ok t x).2.2.2 j v
    obtain ⟨n, l, rfl⟩ := List.getElem_of_mem (List.mem_flatMap.2 ⟨q, w, b⟩)
    obtain ⟨z, z1, z2⟩ := List.mem_flatMap.1 (List.mem_mergeSort.1 (cv ▸ List.mem_range.2 l))
    obtain ⟨r, r1, r2⟩ := f2l (mapE e3) z z1
    obtain ⟨f, y⟩ := seal_ok r2 n z2
    rw [getElem!_pos _ n l] at f y
    rw [(items_ok t x).1]
    refine ⟨_, List.mem_map_of_mem r1, fun d p e => ?_, _, s f, y⟩
    obtain ⟨d', d1, d2⟩ := f2l e4 o.xs[j]! (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨y0, y1, y2 _ (getElem!_pos o.xs j v ▸ List.getElem_mem v)⟩, decide_eq_true p⟩)
    exact List.mem_map_of_mem (Option.some.inj (d2.symm.trans e) ▸ d1)
  · obtain ⟨d, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨x, x1, x2⟩ := f2r e4 d m'
    obtain ⟨y, y1, y2⟩ := List.mem_flatMap.1 (List.mem_filter.1 x1).1
    obtain ⟨o, o1, o2⟩ := cov y y1 x y2
    obtain ⟨_, -, ⟨_, t⟩, -⟩ := a o o1
    obtain ⟨_, -, e⟩ := f2l e2 o o1
    exact ⟨o, o1, x, o2, d, of_decide_eq_true (List.mem_filter.1 x1).2, (items_ok t e).1.symm ▸ ⟨x2, rfl⟩⟩
theorem Got.app {ys ys' R R'} : Got M nf g ys R → Got M nf g ys' R' → Got M nf g (ys ++ ys') ⟨R'.seals ++ R.seals, R'.octets ++ R.octets, R'.apps ++ R.apps⟩ := by
  rintro ⟨o', b1, b2, b3, b4, b5⟩ ⟨o, a1, a2, a3, a4, a5⟩
  refine ⟨o ++ o', by simp only [a1, b1, List.map_append], ?_⟩
  simp only [List.forall_mem_append]
  exact ⟨⟨fun o m => (a2 o m).imp_right (.imp_left fun h x w => (h x w).imp fun _ => .imp_left (List.mem_append_right _)),
      fun o m => (b2 o m).imp_right (.imp_left fun h x w => (h x w).imp fun _ => .imp_left (List.mem_append_left _))⟩,
    ⟨fun y m x w => (b3 y m x w).imp fun _ => .imp_left (List.mem_append_right _), fun y m x w => (a3 y m x w).imp fun _ => .imp_left (List.mem_append_left _)⟩,
    ⟨fun o m j w => (a4 o m j w).imp fun _ => .imp (List.mem_append_left _) (.imp_left fun h a p e => List.mem_append_left _ (h a p e)),
      fun o m j w => (b4 o m j w).imp fun _ => .imp (List.mem_append_right _) (.imp_left fun h a p e => List.mem_append_right _ (h a p e))⟩,
    fun p m => (a5 p m).imp fun _ => .imp_left (List.mem_append_left _), fun p m => (b5 p m).imp fun _ => .imp_left (List.mem_append_right _)⟩
def Report.Brief (R : Report) : Prop := R.seals.length ≤ 2 ^ 33 ∧ R.octets.length ≤ 2 ^ 41 ∧ R.apps.length ≤ 2 ^ 44
theorem run_got : ∀ {bs : List Str} {v v' : VS}, bs.foldlM (VS.step M c nf g) v = .ok v' → ∃ ks, LS.run c nf.net g v.s bs = some (v'.s, ks) ∧
    (v.R.Brief → v'.R.Brief) ∧ ∀ ys, Got M nf g ys v.R → Got M nf g (ys ++ ks.flatMap (·.ys)) v'.R
  | [], _, _, h => pure_ok.1 h ▸ ⟨_, rfl, id, fun _ x => (List.append_nil _).symm ▸ x⟩
  | b :: bs, v, _, h => by
    simp only [List.foldlM_cons, VS.step, bind_ok, orE_ok, pure_ok, test_ok] at h
    obtain ⟨_, ⟨q, e, -, -, m, -, r, p, -, n, rfl⟩, t⟩ := h
    obtain ⟨ks, t, n', k⟩ := run_got t
    refine ⟨q.2 :: ks, by rw [LS.run, e]; exact congrArg (Option.map _) t, fun _ => n' n, fun ys x => ?_⟩
    rw [List.flatMap_cons, ← List.append_assoc]; exact k _ (x.app (proofs_ok p))
/-- **What an accepting run gives.** -/
theorem run_ok {r bs R} (e : (mkV M).run c nf r g bs = some R) : nf.ok M c r ∧ ∃ s ks, ledgerV c nf.net g bs = some (s, ks) ∧
    R.Brief ∧ Got M nf g (ks.flatMap (·.ys)) R := by
  obtain ⟨v', e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e0
  rw [VS.init] at e1
  split at e1 <;> [skip; cases e1]
  obtain ⟨s0, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨ks, t, n, k⟩ := run_got (M := M) (c := c) (nf := nf) (g := g) (bs := bs) (v := ⟨s0, .init, ⟨[], [], []⟩, []⟩) (v' := v') (by
    revert e2; cases bs.foldlM (VS.step M c nf g) _ <;> rintro ⟨⟩; rfl)
  exact ⟨‹_›, _, ks, by rw [ledgerV, e3]; exact t, n ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, k [] ⟨[], rfl, nofun, nofun, nofun, nofun⟩⟩
end ByteValidator
#print axioms ByteValidator.run_ok
