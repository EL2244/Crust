import Hiding.Proofs.ExpandFixed
import Hiding.Proofs.PathClimbs
import Hiding.Proofs.ReleaseInduction
import Hiding.Proofs.SameTree
import Acceptance.AcceptanceProofs.DevicePress
/-! An approval on set answers passes its check. -/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
namespace ByteValidator
open ApprovalWords SealProver
attribute [local irreducible] H tab le zero apPlaces lk expand segs two frame ByteValidator.tn AP.free List.range Ans.out callQ sized
theorem AP.c_congr {a b : AP} {pc m g} (k : a.key = b.key) (h : a.m 1 = b.m 1 ∧ a.m 2 = b.m 2) (t : ∀ i < 64, a.o.top i = b.o.top i) {i} (l : i < 3) :
    a.c pc m g i = b.c pc m g i := by
  have : a.o.rt pc = b.o.rt pc := congrArg (frame _ _ <| pc ++ ·) (List.flatMap_congr fun i m => t i (List.mem_range.1 m))
  interval_cases i <;> simp only [AP.c, k, h, this, Nat.reduceAdd]
theorem AP.seg_at (a : AP) (rs) {q j} (l : q < 37) (m : j < 6) : a.seg rs (2 + 6 * q + j) = [(a.o.col q).take 32, sl (a.o.col q) 32 286].getD j (a.o.path q (j - 2)) ∧
    AP.wid (2 + 6 * q + j) = [32, 286].getD j 64 := by
  simp (disch := omega) only [AP.seg, AP.wid, if_pos, if_neg, show (2 + 6 * q + j - 2) / 6 = q by omega, show (2 + 6 * q + j - 2) % 6 = j by omega, and_self]
theorem test_pass {A m n pc s c0 c1 c2} {Y : Array Str} {salt X : ℕ → Str} (l : [m, pc, Y[0]!, c0, c1].map List.length = [32, 112, 32, 416, 816] ∧ n < 4096)
    (ls : ∀ p, (salt p).length = 32) (lv : ∀ p < 1024, Y[3 + p]!.length = 64) (E : expand A pc c0 c1 (apPlaces c2) s = (Y[1]!, Y[2]!, (apPlaces c2).map X))
    (o : ∀ q < 37, let p := (apPlaces c2)[q]!; Y[1027 + q]! = salt p ++ X p ∧ Y[3 + p]! = H (frame 28 0 (salt p ++ X p))) : let a := shownA Y (apPlaces c2)
    testA A m n pc ((List.range 3).flatMap fun i => (H ((shownA Y []).c pc m n i)).take 60) (c0 ++ (c1 ++ (c2 ++ [])))
      ((List.range 251).flatMap (a.seg fun k => a.o.top (shutT 4 (apPlaces c2)).toArray[k]!)) = true := by
  simp only [List.map_cons, List.cons.injEq] at l
  obtain ⟨n37, -, lt⟩ := places_ok c2
  have nd : ((apPlaces c2).map (· / 2 ^ 4)).Nodup := List.pairwise_map.2 ((ApprovalWords.rise c2).imp Nat.ne_of_lt)
  obtain ⟨f, w, x⟩ := expand_re A pc c0 c1 n37 s
  simp only [testA, AP.of, show (c0 ++ (c1 ++ (c2 ++ []))).drop 1232 = c2 by rw [List.append_nil, ← List.append_assoc, List.drop_left' (by simp [l])],
    List.take_left' l.1.2.2.2.1, show sl (c0 ++ (c1 ++ (c2 ++ []))) 416 816 = c1 by rw [sl, List.drop_left' l.1.2.2.2.1, List.take_left' l.1.2.2.2.2.1]]
  generalize apPlaces c2 = pl at *
  have sh := shut_len nd fun p u => by have := lt p u; omega
  have X' : ∀ q < 37, (pl.map X)[q]! = X pl[q]! := fun q u => by rw [getElem!_pos _ q (by simpa [n37]), List.getElem_map, getElem!_pos pl q]
  simp only [E] at f w x
  have tp : ∀ pl, ∀ t < 64, (shownA Y pl).o.top t = tn 29 (Y[3 + ·]!) 4 t := fun _ t => tab_get _
  have col : ∀ q < 37, (Y[1027 + q]!).take 32 = salt pl[q]! ∧ sl Y[1027 + q]! 32 286 = (pl.map X)[q]!.take 286 := fun q u => by
    rw [(o q u).1, sl, List.take_left' (ls _), List.drop_left' (ls _), X' q u]; exact ⟨rfl, rfl⟩
  generalize hr : (fun k : ℕ => (shownA Y pl).o.top (shutT 4 pl).toArray[k]!) = rs
  have r : ∀ k < 27, (shownA Y pl).seg rs (224 + k) = tn 29 (Y[3 + ·]!) 4 (shutT 4 pl)[k]! := fun k u => by
    rw [AP.seg, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, ← hr, ← tp pl _ (shut_lt (by omega))]; simp only [List.getElem!_toArray]
  obtain ⟨z, S⟩ := segs_flat (n := 251) (f := (shownA Y pl).seg rs) (w := AP.wid) fun k u => by
    obtain rfl | rfl | ⟨q, a, j, b, rfl⟩ | ⟨j, a, rfl⟩ : k = 0 ∨ k = 1 ∨ (∃ q < 37, ∃ j < 6, k = 2 + 6 * q + j) ∨ ∃ j < 27, k = 224 + j :=
      (em _).imp_right fun _ => (em _).imp_right fun _ => (em (k < 224)).imp (fun _ => ⟨(k - 2) / 6, by omega, (k - 2) % 6, by omega⟩) fun _ => ⟨k - 224, by omega⟩
    · exact l.1.2.2.1
    · exact f
    · rw [(AP.seg_at _ rs a b).1, (AP.seg_at (shownA Y pl) rs a b).2]
      have : pl[q]! < 2 ^ 10 := by rw [getElem!_pos pl q (by omega)]; exact lt _ (List.getElem_mem _)
      rcases j with _ | _ | j
      exacts [(congrArg _ (col q a).1).trans (ls _), (congrArg _ (col q a).2).trans (by rw [List.length_take, w q a]; rfl),
        tn_len _ _ fun _ => lv _ (Nat.xor_lt_two_pow ((Nat.div_le_self ..).trans_lt this) (by decide))]
    · rw [r j a, AP.wid, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact tn_len _ _ nofun
  generalize segs 251 AP.wid _ = G at z S
  have g := fun q j (a : q < 37) (b : j < 6) => (S _ (by omega)).trans (AP.seg_at _ rs a b).1
  rw [z, S 0 (by omega), S 1 (by omega), List.flatMap_congr fun q u => (g q 1 (List.mem_range.1 u) (by omega)).trans (col q (List.mem_range.1 u)).2,
    show expand A pc c0 c1 pl ((shownA Y pl).seg rs 1 ++ _) = _ from x]
  have top := fun t => Opn.top_tn (D := 4) (lv := (Y[3 + ·]!)) (col := fun q => G[2 + 6 * q]! ++ (pl.map X)[q]!) (path := fun q l => G[2 + 6 * q + (2 + l)]!) (rs := (G[224 + ·]!))
    (fun q u => ⟨by rw [show G[2 + 6 * q]! = _ from (g q 0 (by omega) (by omega)).trans (col q (by omega)).1, X' q (by omega)]; exact (o q (by omega)).2,
      fun i v => (g q _ (by omega) (by omega)).trans (by rw [add_comm]; rfl)⟩) (fun k u => (S _ (by omega)).trans (r k (by omega))) (t := t)
  have d : ∀ i, ((H ((shownA Y []).c pc m n i)).take 60).length = 60 := by simp
  simp only [Bool.and_eq_true, Opn.ok, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.map_cons, l, ApprovalWords.flat_len d, List.map_nil, true_and]
  refine ⟨⟨fun t u => top t u ▸ tn_len _ _ nofun, nd⟩, fun i u => ?_⟩
  rw [← List.append_nil (List.flatMap _ _), sl_flat d _ _ u, AP.c_congr (a := shownA Y []) ?_ ?_ ?_ u]
  exacts [rfl, ⟨rfl, rfl⟩, fun t v => (tp _ t v).trans (top t v).symm]
attribute [local irreducible] testA shutT AP.seg
theorem three_pass {A pc key key' s} {q : Req 1} {d : Dat} {an : Fin 3 → Ans} {lv salt X : ℕ → Str} {g y} (l : pc.length = 112 ∧ key.length = 32)
    (ls : ∀ p, (salt p).length = 32) (ll : ∀ p, (lv p).length = 64) (dx : d.x = (List.range 64).flatMap (tn 29 (((List.range 1024).map lv)[·]!) 4))
    (dr : d.rest (rdc 2 (an 2)) = (List.range 1024).map lv ++ ((List.range 1024).filter (· ∈ apPlaces (rdc 2 (an 2)))).map fun p => salt p ++ X p)
    (o : ∀ p ∈ apPlaces (rdc 2 (an 2)), lv p = H (frame 28 0 (salt p ++ X p))) (E : expand A pc (rdc 0 (an 0)) (rdc 1 (an 1)) (apPlaces (rdc 2 (an 2))) s =
      (d.m2 (rdc 0 (an 0)), d.m3 (rdc 0 (an 0)) (rdc 1 (an 1)), (apPlaces (rdc 2 (an 2))).map X))
    (h : (three q key key' pc d (fun _ => 0) (an ·) (fun i _ => rdc i (an i)) .done).Ran g y) :
    ((wireQ q.ty q.m q.g pc y).run g).bind (fun w => (chapQ A q.ty q.m q.g pc w).run g) = some true := by
  obtain ⟨_, a, -, sa, h, ra⟩ := call_ran (β := Str) h
  obtain ⟨_, b, -, sb, h, rb⟩ := call_ran (β := Str) h
  obtain ⟨_, c, -, sc, rfl, rc⟩ := call_ran (β := Str) h
  have e0 : acoin 0 a = rdc 0 (an 0) := (congrArg _ (sa _ rfl nofun)).trans (out_mix _ _ (by decide))
  have e1 : acoin 1 b = rdc 1 (an 1) := (congrArg _ (sb _ rfl nofun)).trans (out_mix _ _ (by decide))
  have e2 : acoin 2 c = rdc 2 (an 2) := (congrArg _ (sc _ rfl nofun)).trans (out_mix _ _ (by decide))
  have n0 : (rdc 0 (an 0)).length = 416 := out_len ..
  have n1 : (rdc 1 (an 1)).length = 816 := out_len ..
  obtain ⟨n37, -, lt⟩ := places_ok (rdc 2 (an 2))
  rw [filter_rise ((ApprovalWords.rise _).imp fun u => by omega) lt] at dr
  simp only [dr]
  beta_reduce at rb rc
  generalize rdc 0 (an 0) = c0, rdc 1 (an 1) = c1, rdc 2 (an 2) = c2 at *
  generalize d.m2 c0 = m2, d.m3 c0 c1 = m3 at *
  generalize hy : key :: m2 :: m3 :: _ = y
  have y3 : ∀ p < 1024, y.toArray[3 + p]! = lv p := fun p u => by rw [← hy, List.getElem!_toArray, add_comm]; exact map_get lv _ u
  have y0 : y.toArray[0]! = key ∧ y.toArray[1]! = m2 ∧ y.toArray[2]! = m3 := by subst hy; simp only [List.getElem!_toArray]; exact ⟨rfl, rfl, rfl⟩
  have rt : (shownA y.toArray []).o.rt pc = rtOf pc d.x := congrArg (frame _ _ <| pc ++ ·) (dx ▸ List.flatMap_congr fun t u => have := List.mem_range.1 u
    (tab_get _ this).trans (tn_congr 4 t fun p v => (y3 p (by omega)).trans ((map_get lv [] (n := 1024) (by omega)).symm.trans (by rw [List.append_nil]))))
  have k : ∀ i, ((H ((shownA y.toArray []).c pc q.m q.g i)).take 60).length = 60 := by simp
  have sl' := fun i (u : i < 3) => sl_flat k 3 [] u
  rw [List.append_nil] at sl'
  have ac : (acT q.ty q.m q.g ((List.range 3).flatMap fun i => (H ((shownA y.toArray []).c pc q.m q.g i)).take 60)).run g = some (c0 ++ (c1 ++ (c2 ++ []))) := by
    simp only [acT, aq, ads, show sl _ 0 60 = _ from sl' 0 (by omega), sl' (0 + 1) (by omega), sl' (1 + 1) (by omega), AP.c, rt,
      show (shownA y.toArray []).key = key from y0.1, show (shownA y.toArray []).m (0 + 1) = m2 from y0.2.1, show (shownA y.toArray []).m (1 + 1) = m3 from y0.2.2]
    refine (ra ..).trans ((rb ..).trans ((rc ..).trans ?_))
    rw [e0, e1, e2]; rfl
  simp only [wireQ, chapQ, Q.run_bind, ac, Option.bind_some, Q.run,
    show (c0 ++ (c1 ++ (c2 ++ []))).drop 1232 = c2 by rw [List.append_nil, ← List.append_assoc, List.drop_left' (by simp [n0, n1])]]
  refine congrArg some (test_pass ⟨by simp only [List.map_cons, q.m.2, l, y0, n0, n1, List.map_nil], q.g.2⟩ ls (fun p u => y3 p u ▸ ll p) (y0.2.1.symm ▸ y0.2.2.symm ▸ E) fun i u => ?_)
  have m : (apPlaces c2)[i]! ∈ apPlaces c2 := by rw [getElem!_pos _ i (by omega)]; exact List.getElem_mem _
  refine ⟨?_, (y3 _ (lt _ m)).trans (o _ m)⟩
  rw [← hy, List.getElem!_toArray, show 1027 + i = 1024 + i + 1 + 1 + 1 by omega]
  simp [n37, u, List.getElem?_append_right]
theorem map_look : ∀ {l : List ℕ} {v : List Str}, l.Nodup → l.length = v.length → (l.map fun p => ((l.zip v).lookup p).getD []) = v := fun {l v} n e => by
  have : v = l.map fun p => v[l.idxOf p]! := List.ext_getElem (by simp [e]) fun i a b => by rw [List.getElem_map, n.idxOf_getElem, getElem!_pos v i a]
  rw [this]; exact List.map_congr_left fun p => look
attribute [local irreducible] ApTab.test ApTab.can three wireQ chapQ ApprovalWords.core ApTab.wires rdc in
/-- **The approval half of Pass**, in modes 1 and 4. -/
theorem Mk.pass_a {B} (b : Mk.Is B) (w : ∀ f ty m g pc y, B.wire f ty m g pc y = (wireQ ty m g pc y).pg)
    (c : ∀ f ty m g pc w, B.chap f ty m g pc w = (chapQ (.can (theN.hm f)) ty m g pc w).pg) {n} (hn : n = 1 ∨ n = 4) (fl q) (z : Wd 32) (pc : Wd 112) (L g y)
    (o : B.ok fl []) (e : n < 4 → pc = lk (theN.hm fl) q.k (vk z)) (r : (approval (W := theN) n (theN.hm fl) q z pc L .done).Ran g y) :
    ∀ t ∈ ckA B fl q pc y, false ∉ (t.play (·.u.elim0) .done).run g := by
  have ts : (ApTab.can (theN.hm fl)).test (theN.hm fl) := b.ok _ _ o
  have D : theN.dev (theN.hm fl) = (ApTab.can (theN.hm fl)).dev := if_pos ts
  rw [approval_eq] at r
  obtain ⟨_, -, -, _, -, -, _, -, -, _, -, -, r⟩ := r
  have : ((wireQ q.ty q.m q.g pc y).run g).bind (fun w => (chapQ (.can (theN.hm fl)) q.ty q.m q.g pc w).run g) = some true := by
    generalize theN.hm fl = h at *
    rcases hn with rfl | rfl <;> simp only [apOf, D, Nat.reduceLT, Nat.lt_irrefl, if_true, if_false, lk_pc pc.2] at r
    · obtain ⟨u, v⟩ := dev_Z ts z q.k (rdc 0 (L.ans 0)) (rdc 1 (L.ans 1)) (rdc 2 (L.ans 2))
      rw [e (by omega)]
      refine three_pass (s := u L.sy) (salt := fun p => L.salt (.ofNat _ p)) (X := ((ApTab.can h).dev.core z q.k L.sy).1) ⟨lk_length .., L.key.2⟩ (fun _ => (L.salt _).2)
        (fun _ => H_len _) ?_ ?_ (fun _ _ => rfl) ?_ r
      exacts [rfl, rfl, v L.sy]
    · let op := apPlaces (rdc 2 (L.ans 2))
      let X := fun p => ((op.zip (expand (.can h) pc (rdc 0 (L.ans 0)) (rdc 1 (L.ans 1)) op L.sy).2.2).lookup p).getD []
      refine three_pass (s := L.sy) (q := {q with k := ⟨zero 32, by simp⟩}) (salt := fun p => L.salt (.ofNat _ p)) (X := X)
        (lv := fun p => if 5 < 4 ∨ p ∈ op then H (frame 28 0 (L.salt (.ofNat _ p) ++ X p)) else L.leaf (.ofNat _ p)) ⟨pc.2, L.key.2⟩ (fun _ => (L.salt _).2)
        (fun p => ?_) ?_ ?_ ?_ ?_ r
      exacts [by split; exacts [H_len _, (L.leaf _).2], rfl, rfl, fun p m => if_pos (.inr m),
        Prod.ext rfl (Prod.ext rfl (map_look (places_ok _).2.1 (by unfold expand; simp [op])).symm)]
  intro t m
  rw [List.mem_singleton.1 m, Pg.bind_play, w, Q.pg_run]
  simp only [c, Q.pg_run, Q.run, Option.bind_fun_some, this]
  nofun
end ByteValidator
#print axioms ByteValidator.Mk.pass_a
