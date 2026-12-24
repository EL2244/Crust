import Validator.ValidatorProofs.GlueIface
import Validator.ValidatorProofs.CoinLengths
import Validator.ValidatorProofs.SidBindsList
import Validator.ValidatorProofs.Frame
import Validator.ValidatorProofs.GFmt
import Validator.ValidatorProofs.ClearSide
/-! The glue: Parts from the leaf, seal and ledger results. -/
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
theorem read_of {V} (b : Bij (gr g)) {z : Seal} {rs a} (h : z.Holds V (z.cols ((z.root :: rs).map (found g))) a) : z.Read V g a := by
  refine ⟨fun d p p' x y => ?_, _, fun q => ?_, h⟩
  · obtain ⟨k, rfl, x'⟩ := gave_iff.1 x
    obtain ⟨k', e, y⟩ := gave_iff.1 y
    exact b.2 _ _ _ x' (Subtype.ext e ▸ y)
  · have e : ∀ u, z.Found g q u ↔ Col (gr g) (dirs (lg z.n) q) ((16 * z.w + 87) / 88) z.root u := fun u => by
      simp only [Seal.Found, pth_iff, lg_eq]; rfl
    show _ ∨ (found g z.root _).getD [] = [] ∧ _
    simp only [e]
    show Col _ _ _ _ ((found g z.root _).getD []) ∨ _
    unfold found
    split
    exacts [.inl (Exists.choose_spec ‹_›), .inr ⟨rfl, not_exists.1 ‹_›⟩]
theorem safe_true {ok} {fin : List Str → List Ans → Prop} (h : ∀ ms as, fin ms as) : ∀ n ms as, Core.Safe mL ok fin n ms as
  | 0, _, _ => h _ _
  | n + 1, _, _ => (mul_le_mul_of_nonneg_left ((TapeTheorems.Law.P_mono _ fun _ x => x.2 fun _ => safe_true h n _ _).trans (TapeTheorems.Law.P_false _).le) (by norm_num)).trans
      (by rw [mL]; norm_num)
variable {X : Type} {M : Mods X} {c : Cfg} {fl : Files X} (L : LeafI M c fl)
def LeafI.leaf : Leaf (mkV M) c fl where
  ok _ := fl.tb.okA
  places := places
  ctx _ := fl.tb.co6
  keep := M.keep fl
  chk h ms as := let x := h.xs[h.j]!.norm; (x.Fits ∧ x.pid = c.pid ∧ x.K = fl.tb.K) ∧ L.chk x (fl.tb.co6 as) h.c1 h.rt ms
  ports := L.ports
  keep_eq _ := rfl
  places_ok a := ⟨List.ne_nil_of_length_pos (by rw [places_len]; decide), places_lt a⟩
  know h f := by
    by_cases k : h.xs[h.j]!.norm.Fits ∧ h.xs[h.j]!.norm.pid = c.pid ∧ h.xs[h.j]!.norm.K = fl.tb.K
    · refine (L.know _ h.c1 h.rt f k.1 k.2.1 k.2.2).mono fun ms as x T a b d Kn e => (x T a b d.2 Kn e).imp fun w r => ?_
      exact ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩
    · exact safe_true (fun _ _ _ _ _ d => absurd d.1 k) _ _ _
theorem items_ok {st no o u} (h : octet g st no = some o) (e : itemsOf c fl g o = some u) : u.1 = L.leaf.pub o ∧ (∀ i < 7, fl.tb.okA i (o.an i)) ∧
    ∀ j < o.xs.length, ∃ i ∈ u.2, i.st.Fits → ∀ S S' : Str → Prop, (∀ s, S s → S' s) → L.Shows S i → L.leaf.Shows S' o j := by
  obtain ⟨-, a, z, d⟩ := octet_ok h
  obtain ⟨co, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨l, e2, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨k1, k2, k3⟩ := Tables.coins7 (a ▸ e1)
  have k2 : co.take fl.tb.n6 = fl.tb.co6 o.six := (congrArg (·.getD []) k2).symm
  refine ⟨by rw [k2, k3]; rfl, fun i v => ⟨z i v, k1 i v⟩, fun j v => ?_⟩
  obtain ⟨i, m, y⟩ := f2l (mapO e2) _ (List.getElem_mem v)
  rw [← getElem!_pos o.xs j v, mkItem] at y
  split at y <;> [skip; cases y]
  obtain ⟨-, p1, p2⟩ := ‹_ ∧ _›
  obtain ⟨ac, -, rfl⟩ := Option.map_eq_some_iff.1 y
  refine ⟨_, m, fun f S S' s ⟨b, b1, b2, b3, b4⟩ => ⟨b, ?_, ?_, ?_, ?_⟩⟩
  · refine (d j v).1 ▸ b1.move s k3.symm fun i w => ((d j v).2 i w).trans ?_
    simp [Item.oct, w, Stmt.cut, sl, List.take_take]
  · have n : o.bare[j]!.norm = o.xs[j]!.cut.norm := by simp [Oc.bare, v]; rfl
    show (_ ∧ _) ∧ L.chk o.bare[j]!.norm (fl.tb.co6 o.six) _ _ _
    dsimp only
    rw [n, ← k2]
    refine ⟨⟨⟨f.1, ?_, f.2.2⟩, p1, p2⟩, b2⟩
    have := f.2.1
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
    simp only [Stmt.norm, List.map_cons, List.map_nil, this, zero_len]
  · exact fun p w => (congrArg (M.keep fl · _ _ _ _) k2).symm.trans (b3 p ((congrArg (p ∈ ·) k3).mpr w))
  · exact ⟨fun j w => (b4.1 j w).imp_left (s _), fun t j w => (b4.2 t j w).imp_left (s _), b4.3.imp_left (s _), b4.4.imp_left (s _)⟩
/-- What the invariant of the log gives. -/
def LeafI.Fin (g : Log) : Prop := Bij (gr g) ∧ ∀ (x : {l // ListOk fl.tb.nco l}) (sid : Lab) s r, (step0 _ fl.fd fl.aty).Ev (gr g) x sid →
  (M.ver fl x.1).verify g sid.1 s = some r → ∀ i ∈ x.1, L.Shows (Spelled 3 (r.1.Holds (mkV M) (r.1.cols (r.2.1.map (found g))))) i
theorem seal_ok (F : L.Fin g) {its z r} (h : sealV M fl g its z = .ok r) : ∀ n ∈ z.1, its[n]!.st.Fits ∧
    ∃ S : Str → Prop, L.Shows S its[n]! ∧ ∀ s, S s → Spelled 3 (r.1.Read (mkV M) g) s := by
  simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨-, ok, _, e, ⟨y, rs, _⟩, v, rt, t, rfl⟩ := h
  obtain ⟨k, rfl, e'⟩ := step0_of ⟨_, ok⟩ e
  intro n m
  have m := List.mem_map_of_mem (f := (its[·]!)) m
  rw [← (List.filter_append_perm (·.pair) _).mem_iff] at m
  obtain ⟨rs, rfl⟩ := List.head?_eq_some_iff.1 t
  exact ⟨(ok.1 _ m).1, _, F.2 _ k _ _ e' v _ m, fun s x a w => read_of (z := {y with root := rt}) F.1 (x a w)⟩
/-- The claims of Parts.glue on forms ys and a report. -/
def LeafI.Got (g : Log) (ys : List Mined) (R : Report) : Prop := ∃ os : List Oc, R.octets = os.map L.leaf.pub ∧
  (∀ o ∈ os, (∃ st no, octet g st no = some o) ∧ (∀ x ∈ o.xs, ∃ y ∈ ys, x ∈ y.st) ∧ ∀ i < 7, fl.tb.okA i (o.an i)) ∧
  (∀ y ∈ ys, ∀ x ∈ y.st, ∃ o ∈ os, x ∈ o.xs) ∧ (L.Fin g → ∀ o ∈ os, ∀ j < o.xs.length, ∃ z ∈ R.seals, ∀ S : Str → Prop,
    (∀ s, Spelled 3 (z.Read (mkV M) g) s → S s) → L.leaf.Shows S o j)
theorem proofs_ok {k r} (h : proofs M c fl g k = .ok r) : L.Got g k.ys r.1 := by
  simp only [proofs, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨os, e1, u, e2, -, cv, zs, e3, rfl⟩ := h
  replace e1 := mapO e1
  replace e2 := mapO e2
  have a : ∀ o ∈ os.flatten, ∃ y ∈ k.ys, (∃ no, octet g y.st no = some o) ∧ ∀ x ∈ o.xs, x ∈ y.st := fun o m => by
    obtain ⟨l, m, w⟩ := List.mem_flatten.1 m
    exact (f2r e1 l m).imp fun y v => ⟨v.1, (octets_ok v.2).1 o w⟩
  refine ⟨os.flatten, ?_, fun o m => ?_, fun y m x w => ?_, fun F o m j v => ?_⟩
  · generalize os.flatten = l at e2 a
    clear cv e3
    induction e2 with
    | nil => rfl
    | cons x _ ih =>
      obtain ⟨_, -, ⟨_, t⟩, -⟩ := a _ (.head _)
      exact congrArg₂ _ (items_ok L t x).1 (ih fun o m => a o (.tail _ m))
  · obtain ⟨y, w, ⟨no, t⟩, b⟩ := a o m
    obtain ⟨_, -, x⟩ := f2l e2 o m
    exact ⟨⟨_, _, t⟩, fun x v => ⟨y, w, b x v⟩, (items_ok L t x).2.1⟩
  · obtain ⟨l, v, t⟩ := f2l e1 y m
    exact ((octets_ok t).2 x w).imp fun o z => ⟨List.mem_flatten.2 ⟨l, v, z.1⟩, z.2⟩
  · obtain ⟨_, -, ⟨_, t⟩, -⟩ := a o m
    obtain ⟨q, w, x⟩ := f2l e2 o m
    obtain ⟨i, b, s⟩ := (items_ok L t x).2.2 j v
    obtain ⟨n, l, rfl⟩ := List.getElem_of_mem (List.mem_flatMap.2 ⟨q, w, b⟩)
    obtain ⟨z, z1, z2⟩ := List.mem_flatMap.1 (List.mem_mergeSort.1 (cv ▸ List.mem_range.2 l))
    obtain ⟨r, r1, r2⟩ := f2l (mapE e3) z z1
    obtain ⟨f, S, y, p⟩ := seal_ok L F r2 n z2
    rw [getElem!_pos _ n l] at f y
    exact ⟨_, List.mem_map_of_mem r1, fun S' h => s f S S' (fun _ d => h _ (p _ d)) y⟩
theorem LeafI.Got.app {ys ys' R R'} : L.Got g ys R → L.Got g ys' R' → L.Got g (ys ++ ys') ⟨R'.seals ++ R.seals, R'.octets ++ R.octets⟩ := by
  rintro ⟨o', b1, b2, b3, b4⟩ ⟨o, a1, a2, a3, a4⟩
  refine ⟨o ++ o', by simp only [a1, b1, List.map_append], ?_⟩
  simp only [List.forall_mem_append]
  exact ⟨⟨fun o m => (a2 o m).imp_right (.imp_left fun h x w => (h x w).imp fun _ => .imp_left (List.mem_append_right _)),
      fun o m => (b2 o m).imp_right (.imp_left fun h x w => (h x w).imp fun _ => .imp_left (List.mem_append_left _))⟩,
    ⟨fun y m x w => (b3 y m x w).imp fun _ => .imp_left (List.mem_append_right _), fun y m x w => (a3 y m x w).imp fun _ => .imp_left (List.mem_append_left _)⟩,
    fun F => ⟨fun o m j w => (a4 F o m j w).imp fun _ => .imp_left (List.mem_append_left _),
      fun o m j w => (b4 F o m j w).imp fun _ => .imp_left (List.mem_append_right _)⟩⟩
omit L
theorem run_got : ∀ {bs : List Str} {v v' : VS}, bs.foldlM (VS.step M c fl g) v = .ok v' → ∃ ks, LS.run c fl.net g v.s bs = some (v'.s, ks) ∧
    (v.R.seals.length ≤ 2 ^ 33 ∧ v.R.octets.length ≤ 2 ^ 41 → v'.R.seals.length ≤ 2 ^ 33 ∧ v'.R.octets.length ≤ 2 ^ 41) ∧
    ∀ (L : LeafI M c fl) ys, L.Got g ys v.R → L.Got g (ys ++ ks.flatMap (·.ys)) v'.R
  | [], _, _, h => pure_ok.1 h ▸ ⟨_, rfl, id, fun _ _ x => (List.append_nil _).symm ▸ x⟩
  | b :: bs, v, _, h => by
    simp only [List.foldlM_cons, VS.step, bind_ok, orE_ok, pure_ok, test_ok] at h
    obtain ⟨_, ⟨q, e, m, -, r, p, -, n, rfl⟩, t⟩ := h
    obtain ⟨ks, t, n', k⟩ := run_got t
    refine ⟨q.2 :: ks, by rw [LS.run, e]; exact congrArg (Option.map _) t, fun _ => n' n, fun L ys x => ?_⟩
    rw [List.flatMap_cons, ← List.append_assoc]; exact k L _ (x.app L (proofs_ok L p))
/-- What an accepting run gives. -/
theorem run_ok {r bs R} (e : (mkV M).run c fl r g bs = some R) : M.ok c fl r ∧ ∃ s ks, ledgerV c fl.net g bs = some (s, ks) ∧
    (R.seals.length ≤ 2 ^ 33 ∧ R.octets.length ≤ 2 ^ 41) ∧ ∀ L : LeafI M c fl, L.Got g (ks.flatMap (·.ys)) R := by
  obtain ⟨v', e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e0
  rw [VS.init] at e1
  split at e1 <;> [skip; cases e1]
  obtain ⟨s0, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨ks, t, n, k⟩ := run_got (M := M) (c := c) (fl := fl) (g := g) (bs := bs) (v := ⟨s0, .init, ⟨[], []⟩, []⟩) (v' := v') (by
    revert e2; cases bs.foldlM (VS.step M c fl g) _ <;> rintro ⟨⟩; rfl)
  exact ⟨‹_›, _, ks, by rw [ledgerV, e3]; exact t, n ⟨Nat.zero_le _, Nat.zero_le _⟩, fun L => k L [] ⟨[], rfl, nofun, nofun, nofun⟩⟩
theorem brief (M : Mods X) : Brief (mkV M) := fun _ _ _ _ _ _ e => let ⟨_, _, _, _, n, _⟩ := run_ok e; n
theorem backed (M : Mods X) : Backed (mkV M) := fun _ _ _ _ _ e =>
  let ⟨_, x⟩ := Option.ne_none_iff_exists'.1 e; let ⟨_, _, _, t, _⟩ := run_ok x; ledgerV_backed t
/-- **The glue.** -/
theorem glue : Glue := by
  intro led X M c fl r h
  by_cases ok : M.ok c fl r
  · obtain ⟨L, s⟩ := h ok
    obtain ⟨I, i0, i1, i2, i3⟩ := SealLevels.frame (step0 fl.tb.nco fl.fd fl.aty) (fun x => M.ver fl x.1) fun x => s x.1 x.2
    refine ⟨⟨L.leaf, fun a b d e f => (stmtOf c fl.net a b d e f).bare, I, i0, i1, i2, fun g bs R e => ?_⟩⟩
    obtain ⟨-, s, ks, t, -, k⟩ := run_ok e
    obtain ⟨os, a1, a2, a3, a4⟩ := k L
    obtain ⟨b1, b2⟩ := led c fl.net g bs s ks t
    refine ⟨_, _, os, b1, a1, fun o m => (a2 o m).imp_right (.imp_left fun h x w => ?_), a3, fun n i o m j w => ?_⟩
    · obtain ⟨y, u, w⟩ := h x w
      obtain ⟨k, u, v⟩ := List.mem_flatMap.1 u
      obtain ⟨p, q, d1, d2, d3, d4⟩ := b2 k u y v x w
      exact ⟨p, q, d1, d2, d3, (congrArg Stmt.bare d4 :)⟩
    · obtain ⟨z, u, v⟩ := a4 (i3 n g i) o m j w
      exact v _ fun s x a y => ⟨z, u, x a y⟩
  · let L : LeafI M c fl := ⟨fun _ _ _ _ _ => False, fun _ => ⟨fun _ => [], fun _ => [], [], []⟩, fun _ _ _ _ _ _ _ => safe_true (fun _ _ _ _ _ => False.elim) _ _ _⟩
    exact ⟨⟨L.leaf, fun _ _ _ _ _ => default, fun _ _ => True, trivial, fun _ _ => id, fun _ _ _ _ _ =>
      ((TapeTheorems.Law.P_mono _ fun _ x => x trivial).trans (TapeTheorems.Law.P_false _).le).trans (by positivity), fun _ _ _ e => absurd (run_ok e).1 ok⟩⟩
end ByteValidator
#print axioms ByteValidator.glue
