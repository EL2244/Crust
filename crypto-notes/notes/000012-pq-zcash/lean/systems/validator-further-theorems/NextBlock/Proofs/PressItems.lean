import NextBlock.Proofs.FormGroups
import Validator.ValidatorProofs.Glue
/-! Presses in a row; V's items of a form. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open SealProver Q.Sure
theorem Apd.mono {A aty pc x y ac e} {g h : Log} (l : g.Le h) (a : Apd A aty pc x y g ac e) : Apd A aty pc x y h ac e :=
  ⟨a.1, a.2.1, fun u p q r => (a.2.2.1 u p q r).imp_left fun t k m => t k (l.trans m), a.2.2.2⟩
theorem Apd.congr {A aty pc y g ac e} {x u : Stmt} (m : u.m = x.m) (n : u.g = x.g) (a : Apd A aty pc x y g ac e) : Apd A aty pc u y g ac e := by
  unfold Apd asOf AS.ms at *; rw [m, n]; exact a
theorem ac_mono {g h : Log} (l : g.Le h) {aty x ac} (e : acOf g aty x = some ac) : acOf h aty x = some ac := by
  rw [ac_apx] at e ⊢; exact (Sq.map _ (Sq.map _ (Sq.arnds' ..))).mono l e
theorem presses_sure : PressS := by
  intro α B Φ A hm L e m ts l
  induction l with
  | nil => exact fun l0 g ms t => (List.append_nil l0 ▸ t [] g ms (.refl g) (fun _ => id) .nil :).le (by simp)
  | cons q l ih =>
    obtain ⟨q, z, tn⟩ := q
    intro l0 g ms t
    let x : Stmt := {(default : Stmt) with m := q.m, g := q.g}
    have := (press_goes ts z tn L q (x := x) ⟨rfl, rfl⟩ (k := id) (Φ := fun y h _ => ∃ ac a, Apd A q.ty (lk hm q.k (vk z)) x y h ac a) (g := g) (ms := ms)
      fun h _ ac a _ u v w => ⟨ac, a, rfl, u, fun s p q r => (v s p q r).imp_left fun t k m => ac_mono m t, w⟩).toSure.bind (B := B)
      fun y h ms' gr sb ⟨ac, a, p⟩ => ih (l0 ++ [y]) h ms' fun r h' _ gr' sb' f => (List.append_assoc l0 [y] r).symm ▸ t (y :: r) h' _ (gr.trans gr') (fun _ v => sb' (sb v))
        (.cons (fun u m n => ⟨ac, a, (p.mono gr').congr m.symm n.symm⟩) f)
    rw [press_bind] at this
    exact this.le (by simp; omega)
theorem mapM_of {α β : Type} {f : α → Option β} {k : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (k a)) → l.mapM f = some (l.map k)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (.head _), mapM_of fun b m => h b (.tail _ m)]; rfl
theorem chunks8 {α : Type} : ∀ m (l : List α), l.length ≤ 8 * m → (List.range m).flatMap (fun k => (l.drop (8 * k)).take 8) = l
  | 0, l, h => (List.length_eq_zero_iff.1 (by omega)).symm
  | m + 1, l, h => by
    have := chunks8 m (l.drop 8) (by simp; omega)
    simp only [List.drop_drop] at this
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_congr fun k _ => by rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_comm], this]
    exact List.take_append_drop 8 l
theorem form_items : ItemsS := by
  intro c fl s b n ys u h y T o d ⟨s2, lb⟩ p st
  have : ∀ g, ∃ ac a, g < n → if g < (ys g).x.R then Apd fl.x.ap fl.aty (u g).2.2.pc (ys g).x (y g) h ac a else ac = [] := fun g => by
    by_cases l : g < n ∧ g < (ys g).x.R
    · exact ((p g l.1).2 l.2).imp fun _ => .imp fun _ t _ => (if_pos l.2).mpr t
    · exact ⟨[], ⟨[], default, default⟩, fun m => (if_neg fun r => l ⟨m, r⟩).mpr rfl⟩
  choose ac e ap using this
  have xg : ∀ g < n, (st g).g = g := fun g l => (o.2 g l).2.2.1
  have A : ∀ g < n, g < (ys g).x.R → (st g).as = asOf (u g).2.2.pc (ys g).x (y g) ∧ Apd fl.x.ap fl.aty (u g).2.2.pc (ys g).x (y g) h (ac g) (e g) :=
    fun g l r => ⟨if_pos r, (if_pos r).mp (ap g l)⟩
  refine ⟨ac, e, fun g l => ⟨?_, fun r => (A g l r).2.1⟩, fun k gr => ⟨?_, ?_, fun g l => ?_⟩⟩
  · obtain ⟨⟨l1, -⟩, t⟩ := d g l
    obtain ⟨⟨m1, m2, m3⟩, m4⟩ := (t _).1 (ac g)
    have f := (o.2 g l).2.1
    have ln := f.2.1
    simp only [Stmt.fill, List.map, List.cons.injEq] at ln
    have pr : Item.pair ⟨(st g).cut, (u g).2.1, ac g⟩ = decide (g < (ys g).x.R) := congrArg (fun j => decide (j < _)) (xg g l)
    refine ⟨⟨m1, ⟨⟨f.1, by simp [st, stsOf, Stmt.cut, Stmt.fill, ln, l1], f.2.2⟩, ⟨(p g l).1.1.trans_lt s2, rfl, rfl, rfl⟩, m2, ?_⟩, m3⟩, m4.1, m4.2.1, m4.2.2, fun r => ?_⟩
    · rw [pr]
      by_cases r : g < (ys g).x.R
      · rw [decide_eq_true r]; exact ⟨(congrArg _ (A g l r).1).trans (A g l r).2.2.1.1, (A g l r).2.2.1.2⟩
      · rw [decide_eq_false r]; exact ⟨congrArg List.length (if_neg r), congrArg List.length ((if_neg r).mp (ap g l))⟩
    · obtain ⟨a1, -, -, a2, a3⟩ := A g l (of_decide_eq_true (pr.symm.trans r))
      rw [show (fl.on s).x.ap = fl.x.ap by unfold Files.on; split <;> rfl]
      exact ⟨(a2 (st g).cut a1 rfl rfl).2, by rw [← a1] at a3; exact a3⟩
  · have : ∀ no, ∃ (v : Oc) (w : Octet), 8 * no < n → octet k ((List.range n).map st) no = some v ∧
        itemsOf c fl k b v = some (w, (((List.range n).map fun g => (⟨(st g).cut, (u g).2.1, ac g⟩ : Item)).drop (8 * no)).take 8) := fun no => by
      by_cases l : 8 * no < n
      swap; · exact ⟨⟨[], []⟩, ⟨[], [], 0, [], []⟩, (absurd · l)⟩
      obtain ⟨v, v1, v2⟩ : ∃ v, octet k ((List.range n).map st) _ = some v ∧ _ := ((d _ l).2 _).2 k gr
      rw [Nat.mul_div_cancel_left _ (by omega)] at v1
      have xs := (octet_ok v1).1
      obtain ⟨m, em⟩ : ∃ m, min 8 (n - 8 * no) = m + 1 := ⟨min 8 (n - 8 * no) - 1, by omega⟩
      rw [slice] at xs
      have hd : v.xs.headD default = st (8 * no) := by rw [xs, em, List.range_succ_eq_map]; rfl
      refine ⟨v, ?_, fun _ => ⟨v1, ?_⟩⟩
      swap
      rw [itemsOf, hd, show (st (8 * no)).step = s from (p _ l).1.1, (test_ok (u := ())).2 ⟨(p _ l).1.2.2.2, lb⟩, Option.bind_some, v2, Option.bind_some, xs, List.mapM_map, slice,
        mapM_of fun j q => ?_]
      · rfl
      have q : 8 * no + j < n ∧ j < 8 := by have := List.mem_range.1 q; omega
      obtain ⟨v', v3, v4⟩ : ∃ v, octet k ((List.range n).map st) _ = some v ∧ _ := ((d _ q.1).2 _).2 k gr
      rw [show (8 * no + j) / 8 = no by omega, v1] at v3
      obtain rfl := Option.some.inj v3
      rw [Function.comp, mkItem, if_pos ⟨(p _ q.1).1.1, (p _ q.1).1.2.1, (p _ q.1).1.2.2.1⟩, Option.some.inj (v2.symm.trans v4), xg _ q.1]
      by_cases r : 8 * no + j < (st (8 * no + j)).R
      · rw [if_pos r, ((A _ q.1 r).2.2.2.1 (st _) (A _ q.1 r).1 rfl rfl).1 k gr]; rfl
      · rw [if_neg r, (if_neg r).mp (ap _ q.1)]; rfl
    choose v w t using this
    have t := fun no (m : no ∈ List.range ((n + 7) / 8)) => t no (by have := List.mem_range.1 m; omega)
    refine ⟨_, _, by rw [octets, List.length_map, List.length_range]; exact mapM_of fun no m => (t no m).1, by rw [List.mapM_map]; exact mapM_of fun no m => (t no m).2, by simp, ?_⟩
    rw [List.flatMap_map]
    exact chunks8 _ _ (by simp; omega)
  · refine ⟨_, mapM_of (k := fun x => (apx k fl.aty x).getD ⟨x, []⟩) fun x m => ?_⟩
    obtain ⟨m, r⟩ := List.mem_filter.1 m
    obtain ⟨g, l, rfl⟩ := List.mem_map.1 m
    have a := A g (List.mem_range.1 l) (xg g (List.mem_range.1 l) ▸ of_decide_eq_true r :)
    obtain ⟨z, q, -⟩ := Option.map_eq_some_iff.1 ((ac_apx ..).symm.trans ((a.2.2.2.1 (st g) a.1 rfl rfl).1 k gr))
    rw [q]; rfl
  · split_ifs with r
    exacts [((A g l r).2.2.2.1 (st g) (A g l r).1 rfl rfl).1 k gr, congrArg some ((if_neg r).mp (ap g l)).symm]
end ByteValidator
#print axioms ByteValidator.form_items
#print axioms ByteValidator.presses_sure
