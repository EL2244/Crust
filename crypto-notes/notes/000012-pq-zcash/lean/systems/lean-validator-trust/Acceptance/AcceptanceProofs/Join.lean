import Acceptance.AcceptanceProofs.JoinWords
import Acceptance.AcceptanceProofs.TreeMachine
import Acceptance.AcceptanceProofs.Calls
import Acceptance.AcceptanceProofs.Top
/-! The join: step 0, and an accepting run from its parts. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
namespace Tm
def sz : Tm → ℕ
  | raw _ => 0
  | call _ _ _ _ a b c => a.sz + (b.sz + (c.sz + 1))
def Kd : Tm → Prop
  | raw _ => True
  | call k _ _ _ a b c => k % 256 ≠ 2 ∧ a.Kd ∧ b.Kd ∧ c.Kd
theorem reach : ∀ (t : Tm) g, t.Kd → Reach (fun p => Sg p ∧ ¬ Sr p) (fun h => ∃ y, t.eval h = some y ∧ y.length = 32) t.sz g 0
  | raw _, _, _ => .here ⟨_, rfl, SealLevels.fit_len _ _⟩
  | call k t j i a b c, g, u => (a.reach g u.2.1).sure (fun _ => id) le_rfl fun _ _ ⟨x, e1, _⟩ => (b.reach _ u.2.2.1).sure (fun _ => id) le_rfl fun _ l2 ⟨y, e2, _⟩ =>
    (c.reach _ u.2.2.2).sure (fun _ => id) le_rfl fun _ l3 ⟨z, e3, _⟩ => .ask (SealLevels.gp k t j 0 i x (y ++ z)) ⟨by unfold Sg; exact lt_irrefl _, fun v => u.1 (congrArg Fin.val v.2)⟩ le_rfl
      fun h w l4 e4 => .here ⟨_, by
        rw [eval, (Sq.tm a).mono (l2.1.trans (l3.1.trans l4.1)) e1, (Sq.tm b).mono (l3.1.trans l4.1) e2, (Sq.tm c).mono l4.1 e3]
        exact congrArg (Option.map _) e4, CallFormat.lab_len w⟩
def Ok (l : List Tm) (n : ℕ) : Prop := (∀ t ∈ l, t.Kd) ∧ (l.map sz).sum ≤ n
variable {k : ℕ} (u : k % 256 ≠ 2)
include u
theorem leaves_ok : ∀ i l n, Ok l n → Ok (leaves k i l) (n + l.length) ∧ (leaves k i l).length ≤ l.length
  | _, [], _, h => ⟨h, le_rfl⟩
  | _, [_], _, h | _, [_, _], _, h => by simp_all [Ok, leaves, Kd, sz, nil]; try omega
  | i, a :: b :: c :: l, n, h => by
    have := leaves_ok (i + 1) l _ ⟨fun t m => h.1 t (by simp [m]), le_rfl⟩
    simp_all [Ok, leaves, Kd, sz]; omega
theorem up_ok (ht) : ∀ i l n, Ok l n → Ok (up k ht i l) (n + (l.length + 1) / 2) ∧ (up k ht i l).length = (l.length + 1) / 2
  | _, [], _, h => ⟨h, rfl⟩
  | _, [_], _, h => by simp_all [Ok, up, Kd, sz, nil]
  | i, a :: b :: l, n, h => by
    have := up_ok ht (i + 1) l _ ⟨fun t m => h.1 t (by simp [m]), le_rfl⟩
    simp_all [Ok, up, Kd, sz, nil]; omega
theorem top_ok : ∀ f ht l n, Ok l n → Ok [top k f ht l] (n + 3 * l.length + 1)
  | _, _, [], _, _ => by simp [Ok, top, Kd, sz, nil, u]
  | _, _, [_], _, h => by rw [top]; exact h.imp_right (·.trans (by omega))
  | 0, _, _ :: _ :: _, _, _ => by simp [Ok, top, Kd, sz, nil]
  | f + 1, ht, a :: b :: l, n, h => by
    obtain ⟨x, y⟩ := up_ok u ht 0 _ n h
    rw [top]
    exacts [(top_ok f _ _ _ x).imp_right (·.trans (by rw [y]; simp only [List.length_cons]; omega)), nofun, nofun]
theorem tree_ok {l n} (h : Ok l n) : Ok [tree k l] (n + 4 * l.length + 1) :=
  have x := leaves_ok u 0 l n h; (top_ok u _ _ _ _ x.1).imp_right (·.trans (by have := x.2; omega))
omit u in
theorem chunks_ok : ∀ n s, Ok (chunks n s) 0 ∧ (chunks n s).length = n
  | 0, _ => ⟨⟨nofun, le_rfl⟩, rfl⟩
  | n + 1, s => by have := chunks_ok n (s.drop 32); simp_all [Ok, chunks, Kd, sz]
theorem bytes_ok (s) : (bytes k s).Kd ∧ (bytes k s).sz ≤ s.length + 5 := by
  obtain ⟨a, b⟩ := tree_ok u (chunks_ok ((s.length + 31) / 32) s).1
  rw [(chunks_ok _ _).2] at b
  exact ⟨a _ (.head _), by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bytes] at b ⊢; omega⟩
omit u
theorem sid_ok {n fd aty e i} (h : ListOk n [i]) (p : i.pair) (a : aty.length = 32) (l : n i.st.step ≤ 2 ^ 20) : (sid fd aty e [i]).Kd ∧ (sid fd aty e [i]).sz ≤ 2 ^ 33 := by
  obtain ⟨⟨f, -, x1, x2, x3⟩, -⟩ := List.forall_mem_cons.1 h.1
  have x4 := (h.2.2.2 i.st.recs (.head _)).1
  have x5 := Stmt.head_len f
  have s := f.2.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
  have b1 := bytes_ok (k := 118) (by decide) (shape e [i] [i.st.recs])
  have b2 := bytes_ok (k := 86) (by decide) (zero 32 ++ i.st.recs.flatten)
  have b3 := bytes_ok (k := 38) (by decide) (i.st.head ++ i.st.stub ++ i.co)
  have b4 := bytes_ok (k := 70) (by decide) (aty ++ i.st.m ++ le 4 i.st.g ++ i.st.as ++ i.ac)
  have b5 := bytes_ok (k := 166) (by decide) (zero 33)
  have b6 : (shape e [i] [i.st.recs]).length = 560 := by simp [shape, zf]
  simp only [List.length_append, zero_len, le_len, p, if_true, b6] at x2 x3 b1 b2 b3 b4 b5
  refine ⟨?_, ?_⟩ <;> simp only [sid, show tabsOf [i] = [i.st.recs] from rfl, tree, leaves, top, up, item, p, if_true, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.replicate, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, Kd, sz, nil]
  exacts [by simp only [b1, b2, b3, b4, b5, and_true]; decide, by omega]
end Tm
variable {M : Mods Lib} {c : Cfg} {fl : Files Lib} {nf : Nets Lib} {g : Log}
theorem vstep_ok {v : VS} {b q m p} (e : v.s.step c nf.net g b = some q) (z : q.2.br = 0) (x : (more c nf.net nf.k0.rules g v.s q.1 v.m b q.2).toOption = some m)
    (y : proofs M c nf.k0 g q.2 = .ok p) (n : v.R = ⟨[], [], []⟩) (l : p.1.seals.length ≤ 1 ∧ p.1.octets.length ≤ 1 ∧ p.1.apps.length ≤ 1) :
    v.step M c nf g b = .ok ⟨q.1, m, p.1, p.2⟩ := by
  simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok, n, List.append_nil]
  exact ⟨q, e, (), by omega, m, by rw [z]; revert x; show _ → more c nf.net nf.k0.rules g v.s q.1 v.m b q.2 = _; cases more c nf.net nf.k0.rules g v.s q.1 v.m b q.2 <;> rintro ⟨⟩; rfl,
    p, by rw [z]; exact y, (), by omega, rfl⟩
theorem fold_ok {k p} (y : k.br = 0 → proofs M c nf.k0 g k = .ok p) (l : p.1.seals.length ≤ 1 ∧ p.1.octets.length ≤ 1 ∧ p.1.apps.length ≤ 1) : ∀ ks bs (v : VS),
    lm c nf g v.s v.m bs = some (ks ++ [k]) → (∀ q ∈ ks, q.ys = [] ∧ rlog q.cols = none) → v.R = ⟨[], [], []⟩ →
    ∃ v', bs.foldlM (VS.step M c nf g) v = .ok v' ∧ v'.R = p.1
  | ks, [], _, h, _, _ => by cases ks <;> cases h
  | ks, b :: bs, v, h, t, n => by
    simp only [lm, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨q, e, z, m, x, r, u, w⟩ := h
    rw [List.foldlM_cons]
    cases ks with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj w
      cases bs with
      | nil => exact ⟨_, by rw [vstep_ok e z x (y z) n l]; rfl, rfl⟩
      | cons => simp [lm, Option.bind_eq_some_iff] at u
    | cons _ ks =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj w
      obtain ⟨x1, x2⟩ := t _ (.head _)
      obtain ⟨v', a, d⟩ := fold_ok y l ks bs ⟨q.1, m, ⟨[], [], []⟩, []⟩ u (fun k w => t k (.tail _ w)) rfl
      exact ⟨v', by rw [vstep_ok (p := (⟨[], [], []⟩, [])) e z x (by simp [proofs, x1, x2, orE, test, bind, Except.bind, pure, Except.pure]) n (by simp)]; exact a, d⟩
theorem all_one {α : Type} {f : α → Bool} {i} (h : f i) : (([i].map fun i => Task.spawn fun _ => f i).map Task.get).all id := (Bool.and_true _).trans h
theorem seal_one {i : Item} {sl sid r} (p : i.pair) (z : i.st.step = 0) (lo : ListOk fl.nco [i]) (s : (Tm.sid fl.fd fl.aty (M.entry fl [i]) [i]).eval g = some sid)
    (v : (M.ver fl [i]).verify g sid sl = some r) (t : r.1.trees.length ≤ r.2.1.length) : sealV M fl g #[i] ([0], sl) = .ok ({r.1 with roots := r.2.1}, r.2.2) := by
  simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok, List.map_cons, List.map_nil, show #[i][0]! = i from rfl, show sortL [i] = [i] by simp [sortL, split, p, z]]
  exact ⟨(), lo, sid, s, r, v, (), t, rfl⟩
theorem accepts {ch x bl stub as o co i sl z} (b : Blocks c nf (2 ^ 20) ch x bl g) (sh : Shape c nf.k0 x) (l : stub.length = 420 ∧ as.length = 180) (ls : sl.length ≤ 2 ^ 20)
    (e1 : octet g [x.fill stub as] 0 = some o) (e2 : nf.k0.tb.coins 0 o.ans = some co) (e3 : mkItem c nf.k0 g 0 co (x.fill stub as) = some i)
    (sv : sealV M nf.k0 g #[i] ([0], sl) = .ok z) : ∃ R : Report, R.seals = [z.1] ∧ ∀ r, nf.ok M c r → (mkV M).run c nf r g (bl stub as sl) = some R := by
  obtain ⟨s, ks, k, b1, b2, b3, b4, b5, -⟩ := b stub as sl l.1 l.2 ls
  obtain ⟨y, e, u⟩ := List.map_eq_singleton_iff.1 b4
  have xs : o.xs = [x.fill stub as] := (octet_ok e1).1
  have p : (x.fill stub as).g < (x.fill stub as).R := sh.2.2.2.2.1.trans_lt sh.2.2.2.2.2.1
  obtain ⟨_, e4, -⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e3).2
  rw [if_pos p, ac_apx] at e4
  obtain ⟨a, e4, -⟩ := Option.map_eq_some_iff.1 e4
  obtain ⟨v, d1, d3⟩ := fold_ok (M := M) (p := (⟨[z.1], [o.pub (placesOf 40 (co.drop nf.k0.tb.n6)) (le 2 0 ++ (le 1 0 ++ co.take nf.k0.tb.n6))], [a.tag 0]⟩, [z.2]))
    (fun t => by simp [proofs, e, u, octets, e1, itemsOf, e2, xs, e3, e4, p, t, b5, orE, test, sv, bind, Except.bind, pure, Except.pure, Files.at,
      show (x.fill stub as).step = 0 from sh.2.2.2.1, show (x.fill stub as).br = 0 from sh.2.2.2.2.2.2.2.2]) ⟨le_rfl, le_rfl, le_rfl⟩ _ _ ⟨s, .init, ⟨[], [], []⟩, []⟩ b2 b3 rfl
  refine ⟨v.R, by rw [d3], fun r ok => ?_⟩
  show (after M c nf g r _).map _ = _
  rw [after, VS.init, if_pos ok, b1, Option.map_some, Option.bind_some, d1]; rfl
theorem mid_pad : mid padIn 3 = .replicate 25 0 := bitsE.injective (((kp.In 3).injective ((In_mid _ _).trans (bitsE.apply_symm_apply _))).trans
  (funext fun n => by revert n; decide +kernel))
/-- The seal s closes the item i, and holds states of L only. -/
def Shut (fl : Files Lib) (L : List St) (i : Item) (s : Str) (h : Log) : Prop := s.length ≤ 2 ^ 20 ∧ ∃ z, sealV theM fl h #[i] ([0], s) = .ok z ∧
  ∀ h' a, h.Le h' → z.1.Read theU h' a → a ∈ L
attribute [local irreducible] Tables.okW Files.wd Tables.pre SealLevels.back SealFront.front Tm.sid Tables.gw Tables.census Tables.censusFacts ApTab.test SealFront.Prog.wf Tables.ok callsR callsOf mid in
theorem shut_ok (F : fl.Full) (y : fl.aty.length = 32) {i b e} (p : i.pair) (z : i.st.step = 0) (t : i.st.recs.flatten.length < 2 ^ 32) (md : MadeBy fl i b e) (nw : New Sr g) :
    Reach Sg (fun h => ∃ s, Shut fl (.replicate 25 0 :: (callsR fl.tb i.st i.co b (e.reply (apPlaces (i.ac.drop 1232)))).map (mid · 3)) i s h) (2 ^ 33 + 2 ^ 43) g (1 / 4) := by
  have lo : ListOk fl.nco [i] := ⟨List.forall_mem_singleton.2 (z ▸ md.1.2.1), by simp [n0, z], Nat.le_of_ble_eq_true rfl, List.forall_mem_singleton.2 ⟨t, md.1.2.1.1.2.2⟩⟩
  have x := F.1.1
  simp only [Files.fixed, Bool.and_eq_true, decide_eq_true_eq] at x
  have := (Tables.ok_of _ x.1.1.1.1.1).n
  obtain ⟨k1, k2⟩ := Tm.sid_ok (fd := fl.fd) (e := theM.entry fl [i]) lo p y (by rw [z]; show fl.tb.nco ≤ _; unfold Tables.nco Tables.n6; omega)
  obtain ⟨In, e5, e6⟩ := prog_calls fl i b e F p md
  have o : fl.on i.st.step = fl := z ▸ rfl
  obtain ⟨f3, f1, f2⟩ := front_done fl i In (o.symm ▸ F) (by omega) p (o.symm ▸ e5)
  rw [o] at f3
  refine ((Tm.reach _ g k1).le k2 le_rfl).sure (fun _ => And.left) (by norm_num) fun g3 l3 ⟨sid, s1, s2⟩ => ((seal_full (f1.trans (by norm_num)) (fun s u => if_neg u.not_gt) f2 s2
    fun q u => (nw.ext l3 fun p u v => v.2 u) q ⟨not_lt.2 u.1, u.2⟩).mono (fun _ => not_lt.2) fun h l4 ⟨sl, r, v1, v2, v3, v4⟩ => ⟨sl, v1, _,
      seal_one p z lo ((Sq.tm _).mono l4.1 s1) (by
        rw [show theM.ver = Files.ver from rfl, Files.ver, XP.test, if_pos (all_one (by rw [o, md.1.1, z]; rfl))]; exact v2) v3, fun h' a u v => ?_⟩).le le_rfl (by norm_num)
  obtain ⟨j, rfl⟩ := v4 _ rfl rfl h' a u v
  beta_reduce
  by_cases d : j < SealFront.sites (fl.groups [i])
  · rw [if_pos d]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (mid · 3)) (calls_sub fl i b e (e6 j (by omega))))
  · rw [if_neg d, mid_pad]; exact .head _
end ByteValidator
