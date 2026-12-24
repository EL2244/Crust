import Hiding.Code.BundleCloser
import Hiding.Proofs.PassingRows
import Hiding.Proofs.DeriveDepth
import Hiding.Proofs.SealGame
import Hiding.Proofs.OweInterface
import NextBlock.Proofs.WideListSeal
import Hiding.Proofs.ListSitesBound
/-! What is owed and passes is closed; tests end in 64 calls. -/
set_option linter.deprecated false
namespace ByteValidator
open Mk
variable {α β γ : Type}
theorem Pg.Ends.bind {Φ : α → Log → Prop} {Ψ : β → Log → Prop} {f : α → Pg 0 β} {m} : ∀ {t : Pg 0 α} {n g}, t.Ends Φ n g →
    (∀ x h, g.Le h → Φ x h → (f x).Ends Ψ m h) → (t.bind f).Ends Ψ (m + n) g
  | .out x, _, g, u, k => (k x g (.refl g) u).le (Nat.le_add_right _ _)
  | .ask .., _ + 1, _, u, k => ⟨Nat.succ_pos _, fun a h x y => bind (u.2 a h x y) fun z i v => k z i (x.trans v)⟩
theorem Q.Dp.ends : ∀ {t : Q α} {n} g, t.Dp n → t.pg.Ends (fun x h => t.run h = some x) n g
  | .done _, _, _, _ => rfl
  | .ask .., _, _, u => ⟨u.2.1, fun a h _ y => (ends h (u.2.2 a)).mono fun _ _ l e => Option.bind_eq_some_iff.2 ⟨a, l _ _ y, e⟩⟩
theorem each_ends {f : α → Pg 0 β} {P : α → β → Log → Prop} {Ψ : γ → Log → Prop} {w m} (mo : ∀ a b g h, g.Le h → P a b g → P a b h) : ∀ (l : List α) e g,
    (∀ a ∈ l, ∀ h, g.Le h → (f a).Ends (P a) w h) → (∀ r h, g.Le h → List.Forall₂ (P · · h) l r → (e r).Ends Ψ m h) → (eachP f l e).Ends Ψ (m + l.length * w) g
  | [], _, g, _, k => (k _ g (.refl g) .nil).le (Nat.le_add_right _ _)
  | a :: l, _, g, t, k => ((t a (.head _) g (.refl g)).bind fun b _ u p => each_ends mo l _ _ (fun a m h v => t a (.tail _ m) h (u.trans v))
      fun _ j v q => k _ j (u.trans v) (.cons (mo a b _ j v p) q)).le (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem seals_all {D : Prop} {v : α × Str → Except String β} : ∀ {ix sl}, List.Forall₂ (fun l s => D ∨ List.length s ≤ 172000 ∧ ∃ z, v (l, s) = .ok z) ix sl →
    D ∨ (∀ s ∈ sl, s.length ≤ 172000) ∧ ∃ zs, (ix.zip sl).mapM v = .ok zs
  | _, _, .nil => .inr ⟨nofun, _, rfl⟩
  | _, _, .cons a b => a.elim .inl fun ⟨x, z, e⟩ => (seals_all b).imp_right fun ⟨y, zs, f⟩ => ⟨List.forall_mem_cons.2 ⟨x, y⟩, z :: zs, by
    rw [List.zip_cons_cons, List.mapM_cons, e, f]; rfl⟩
theorem map_all {f : α → Option β} {e : γ → α} : ∀ {l r}, List.Forall₂ (fun a b => f (e a) = some b) l r → (l.map e).mapM f = some r
  | _, _, .nil => rfl
  | _, _, .cons a b => by rw [List.map_cons, List.mapM_cons, a, map_all b]; rfl
theorem acT_len {ty m n as ac} {g : Log} (h : (acT ty m n as).run g = some ac) : ac.length = 1454 := by
  simp only [acT, call_run, Option.bind_eq_some_iff, Q.run, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  simp [acoin, out_len]
attribute [local irreducible] testG testA coQ acT callsP rnds acOf in
/-- A group whose tests pass has an item, and calls. -/
theorem passes {c} {fl : Files Lib} {x : Stmt} {y : Str × Str} {g : Log} (s : x.step ≤ fl.x.two.toNat) (ok : (fl.on x.step).Full)
    (k : x.pid = c.pid ∧ x.K = (fl.at x.step).tb.K ∧ (¬ x.g < x.R → x.as = [])) (a : (checkQ (fl.at x.step).tb x y.1).run g = some true)
    (b : x.g < x.R → (chapQ fl.x.ap fl.aty x.m x.g ((y.1.drop 1728).take 112) (x.as, y.2)).run g = some true) :
    ∃ i, (itemT (fl.at x.step).tb fl.aty x).run g = some (some i) ∧ (∀ h, g.Le h → itemOf c fl h x = some i) ∧ i.st = x.cut ∧ i.Ok (fl.nco i.st.step) ∧
      LaidAs fl i (callsP (fl.at i.st.step).tb fl.x.ap i y) := by
  simp only [checkQ, chapQ, Q.run_bind, Option.bind_eq_some_iff, Q.run, Option.some.injEq, Option.any_eq_true] at a b
  obtain ⟨_, a, co, rfl, t⟩ := a
  obtain ⟨ac, e, u⟩ : ∃ ac, (if x.g < x.R then acT fl.aty x.m x.g x.as else .done []).run g = some ac ∧ if x.g < x.R then ac.length = 1454 ∧
      testA fl.x.ap x.m x.g ((y.1.drop 1728).take 112) x.as ac y.2 else ac = [] := by
    split; exacts [(b ‹_›).imp fun _ v => ⟨v.1, acT_len v.1, v.2⟩, ⟨_, rfl, rfl⟩]
  obtain ⟨p, q, l, r⟩ := passed_laid (i := ⟨x.cut, co, ac⟩) (y := y) ok ⟨t, fun p => on_ap fl _ ▸ (if_pos (of_decide_eq_true p)).mp u⟩
  refine ⟨⟨x.cut, co, ac⟩, by simp only [itemT, Q.run_bind, a, e, Option.bind_some]; rfl, fun h v => ?_, rfl, ⟨l.1.1, ⟨s.trans_lt (Nat.lt_succ_of_le fl.x.two.toNat_le), rfl, rfl, rfl⟩,
    (testG_ok t).1.2.1, ?_⟩, ⟨s, ok⟩, p, q, l, on_ap fl x.step ▸ r⟩
  · have e := Q.run_mono v _ e
    rw [apply_ite (Q.run h), ac_run] at e
    rw [itemOf, ← Option.bind_assoc, ← co_run, Q.run_mono v _ a]
    exact (if_pos ⟨rfl, k.1, k.2.1⟩).trans (congrArg (Option.map _) e)
  · split
    · exact (l.2.2.2.2 ‹_›).1
    · have n : ¬ x.g < x.R := fun n => ‹¬ _› (decide_eq_true n)
      exact ⟨congrArg List.length (k.2.2 n), congrArg List.length ((if_neg n).mp u)⟩
def GoodB (c : Cfg) (f : List ByteArray) (r : Coin) : Prop := let nf := (Raws.of f).load
  ¬ (nf.ok theM c r ∧ ∃ fl ∈ nf.k0 :: nf.ks, fl.testHonest r ∧ ¬ ∀ s ≤ fl.x.two.toNat, (fl.on s).Full)
theorem goodB_few (c f) : Pr (¬ GoodB c f ·) ≤ 1 / 2 ^ 110 := ((Pr_le fun _ => not_not.1).trans (full_all c _)).trans (by norm_num)
attribute [local irreducible] itemT shutP callsP checkQ chapQ LaidAs Item.Ok itemOf sealV Raws.load Raws.of Files.testHonest ApTab.can Files.Full listsZ oweU laxU wrapZ parse eachP DeadP Stmt.Fits in
theorem closes (ow : OweOk) (ol : ∀ b c f r g bs ty xs, oweU b c f r g bs = some (ty, xs) → xs.length ≤ 2 ^ 21) : Closes (W := theZ) theB DeadP GoodB := by
  rintro b c (f : List ByteArray) r ⟨bs, ty, L⟩ g h G (o : oweU b c (.of f) r g bs = some (ty, L.map Prod.fst)) t u
  have n := ol _ _ _ _ _ _ _ _ o
  obtain ⟨fl, m, ⟨ok, t3, rfl, y, hm⟩, X, ⟨n8, e0, I⟩, v⟩ := ow _ _ _ _ _ _ _ _ o
  rw [List.length_map] at n
  rw [List.forall_mem_map] at X
  have F := not_not.1 fun x => G ⟨ok, fl, m, t3, x⟩
  have ap : apT f = fl.x.ap := by
    rw [apT, ← hm]; exact (of_decide_eq_true (Bool.and_eq_true_iff.1 (ok_on (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ok).2 fl m)).1).1).2.symm
  have rn : ∀ q : Q Bool, q.pg ∈ ckS (W := theZ) theB f (bs, fl.aty, L) → q.run g = some true := fun q m => by
    have := t _ m; rwa [Q.pg_run, show (fun a => (Q.done a).run g) = some from rfl, Option.bind_fun_some] at this
  have P := fun z (a : z ∈ L) => passes (y := z.2) (X z a).1.2 (F _ (X z a).1.2) (X z a).2.2
    (rn _ (List.mem_flatMap.2 ⟨z, a, (X z a).1.1 ▸ .head _⟩)) fun p => rn _ (List.mem_flatMap.2 ⟨z, a, .tail _ (by rw [if_pos p, ← ap]; exact .head _)⟩)
  refine Q.Sure.le (Pg.Ends.sure (m := 0) (n := 0 + (listsZ bs).length * 2 ^ 45 + L.length * 78) (Φ := fun s h => DeadP h ∨ _) ?_ fun _ _ _ => .imp_left .inr) (by omega)
  show (closeB f _).Ends _ _ _
  rw [closeB]
  generalize ek : Nets.kit _ _ = fl'
  dsimp only
  refine each_ends (P := fun z i h => (itemT (fl'.at z.1.step).tb fl.aty z.1).run h = some i) (fun _ _ _ _ l => Q.run_mono l _) _ _ _ (fun z a h _ => Q.Dp.ends h ?_) fun w j l q => ?_
  · have := (X z a).2.1
    unfold itemT
    refine .bind (m := 15) (fun _ => .bind (m := 0) (fun _ => by exact trivial) ?_) (co_dp _ this _)
    unfold Stmt.Fits at this
    split; exacts [ac_dp y (List.cons.inj (List.cons.inj this.2.1).2).1 .., trivial]
  obtain rfl | rfl : L = [] ∨ fl' = fl := by cases L; exacts [.inl rfl, .inr (ek.symm.trans (X _ (.head _)).1.1)]
  · rw [e0 rfl] at v ⊢
    unfold eachP
    exact .inr fun k x => v k [] [] [] (u.trans (l.trans x)) rfl rfl nofun rfl
  replace q : List.Forall₂ (fun z i => (∀ h, g.Le h → itemOf c fl' h z.1 = some i) ∧ i.st = z.1.cut ∧ i.Ok (fl'.nco i.st.step) ∧
      LaidAs fl' i (callsP (fl'.at i.st.step).tb fl'.x.ap i z.2)) L (w.map (·.getD default)) := List.forall₂_map_right_iff.2 (((List.forall₂_and_left _ _).2 ⟨P, q⟩).imp
    fun z i ⟨⟨k, e, x⟩, d⟩ => by cases (Q.run_mono (u.trans l) _ e).symm.trans d; exact x)
  generalize w.map _ = its at q ⊢
  have ln := q.length_eq
  refine each_ends (P := fun ix s h => DeadP h ∨ List.length s ≤ 172000 ∧ ∃ z, ∀ k, h.Le k → sealV theM fl' k its.toArray (ix, s) = .ok z)
    (fun _ _ _ _ l => .imp (DeadP.mono l) (.imp_right (.imp fun _ x k v => x k (l.trans v)))) _ _ _ (fun ix a k _ => ?_) fun sl k x d => ?_
  · obtain ⟨n5, ts, t8, J⟩ := I ix a
    refine shut_wide (test3_ok t3).1 y n5.1 (((need_eq _ (sortL_perm _)).trans (congrArg _ (List.map_map.trans (List.map_congr_left fun i m => ?_)))).trans_le n5.2) t8 (fun i m => ?_) k
    · have li := (J i m).1
      rw [getElem!_pos (L.map _) i li, List.getElem_map]
      rw [List.length_map] at li
      show Stmt.kind (its.toArray[i]!).st = _
      rw [List.getElem!_toArray, getElem!_pos its i (ln ▸ li)]
      exact (congrArg Stmt.kind (q.get li (ln ▸ li)).2.1 :)
    obtain ⟨li, ri⟩ := J i m
    rw [getElem!_pos (L.map _) i li, List.getElem_map] at ri
    rw [List.length_map] at li
    have z := q.get li (ln ▸ li)
    rw [List.getElem!_toArray, getElem!_pos its i (ln ▸ li)]
    refine ⟨(congrArg Stmt.recs z.2.1 :) ▸ ri, z.2.2.1, ?_⟩
    cases e : List.lookup its[i] (its.zip (L.map (·.2))) with
    | none => exact absurd (List.lookup_eq_none_iff.1 e _ (List.getElem_mem (n := i) (by simp; omega))) (by simp)
    | some s =>
      obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
      exact List.forall₂_zip (R := fun i s => LaidAs fl' i (callsP (fl'.at i.st.step).tb fl'.x.ap i s)) (List.forall₂_map_right_iff.2 (q.flip.imp fun _ _ z => z.2.2.2)) (e ▸ List.mem_append_right _ (.head _))
  · refine (em _).imp_right fun D j s => ?_
    obtain ⟨s1, zs, s2⟩ := (seals_all (v := sealV theM fl' j its.toArray) (d.imp fun _ _ => .imp_right (.imp_right (.imp fun _ e => e j s)))).resolve_left D
    have e := u.trans (l.trans (x.trans s))
    exact v j its sl zs e (map_all (q.imp fun _ _ z => z.1 j e)) d.length_eq.symm s1 s2
theorem tamePack (cl fl J y i s t) (h : ∀ z ∈ J, (Prod.fst z : Stmt).Fits) : let B := mkB cl; (B.pack fl J y i).Deep 64 ∧
    (∀ z ∈ J, (B.check fl {z.1 with stub := t} s).Deep 64) ∧ ∀ ty m : Wd 32, (B.wire fl ty m i s y).Deep 64 ∧ ∀ w, (B.chap fl ty m i s w).Deep 64 :=
  ⟨(pack_dp _ h ..).pg, fun z m => (check_dp _ (h z m) ..).pg, fun ty m => ⟨(wire_dp ty.2 m.2 ..).pg, fun _ => (chap_dp _ ty.2 m.2 ..).pg⟩⟩
end ByteValidator
#print axioms ByteValidator.closes
#print axioms ByteValidator.goodB_few
#print axioms ByteValidator.tamePack
