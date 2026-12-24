import UnprovedHeights.Proofs.SameState
import UnprovedHeights.Proofs.AcceptingRun
import ClearCoins.Proofs.ChainBalance
import ClearCoins.Proofs.SameColumns
import Validator.ValidatorProofs.Always
/-! Runs of either: against V's, against the ledger on blank blocks, on other columns. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.TakenAlike
open ExecLedger LedgerBytes LaxLedger ClearSideFacts
attribute [local irreducible] H hc grow shut zid
variable {X : Type} {M : Mods X} {c : Cfg} {nf : Nets X} {g : Log} {A : ℕ → Bool} {v v' w : VS} {b b' : Str} {bs bs' : List Str} {ks : List Blk} {r : Coin}
theorem leb_le : ∀ f x, (lebE f x).length ≤ f
  | 0, _ => le_rfl
  | f + 1, x => by have := leb_le f (x / 128); rw [lebE]; split <;> simp <;> omega
attribute [local irreducible] more in
theorem other_of (ro : Roomy c nf) (h : v.step M c nf g b = .ok v') (R l) : VS.other c nf g ⟨v.s, v.m, R, l⟩ b = .ok ⟨v'.s, v'.m, R, []⟩ := by
  simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨⟨s, k⟩, e, -, br, m, x, _, -, -, -, rfl⟩ := h
  have cb := (lax_facts (step_lax e)).1.1
  obtain ⟨-, n, l⟩ := col_ok cb
  obtain ⟨z, y⟩ := more_bare cb x
  obtain ⟨hh, -, rm, -⟩ := more_ok _ _ _ _ _ _ _ x
  have r7 := ro.2 (nf.kit k.br) (by rw [Nets.kit, List.getD_eq_getElem _ _ (Nat.lt_succ_of_le br)]; exact List.getElem_mem _)
  obtain ⟨f1, f2⟩ := (step_log (b' := b) (u' := []) e).1
  have z' : ∀ j, (at' k.cols j).length < 2 ^ 28 := fun j => by
    rw [at', List.getD_eq_getElem?_getD]; cases q : k.cols[j]?; exacts [by decide, z _ (List.mem_of_getElem? q)]
  obtain ⟨L, q⟩ := lax_stub (step_lax e)
  obtain ⟨p1, p2⟩ := fit (u := k.cols.set 8 (zero (at' k.cols 8).length)) l (by simp [n]) fun x o => (List.mem_or_eq_of_mem_set o).elim (z x) fun o => by rw [o, ExecLedger.zero_len]; exact z' 8
  obtain ⟨k', -, -, q3, q4⟩ := q _ _ (ExecLedger.zero_len _) p1 p2
  have ey : k'.ys.map (·.f) = k.ys.map (·.f) := by simpa only [nrm, List.map_map, Function.comp_def] using congrArg (fun k : Blk => k.ys.map (·.f)) q3
  have st := fun b' u' => (step_log (b' := b') (u' := u') (q4 _ e)).2
  simp only [ey, show k'.cols = k.cols.set 8 _ from (congrArg Blk.cols q3 :), p2] at st
  have a := at3 (e3 n [] [] []).2
  have aw := fun j => congrArg (at' · j) (blank.eq_1 c v.s.len (put3 k.cols [] [] []))
  simp only [show StateT.run' (forms c _ (List.getD _ 1 []).length) _ = _ from f1 _ (e3 n [] [] []).1, Option.getD_some, apply_ite at', ite_apply, a, at3 n, ← f2] at aw
  have zw : ∀ x ∈ blank c v.s.len (put3 k.cols [] [] []), x.length < 2 ^ 28 := fun x o => by
    obtain ⟨j, o, rfl⟩ := List.getElem_of_mem o
    rw [← List.getD_eq_getElem _ [], ← at', aw]
    have := z' j; have := z' 8; have := leb_le 5 ((k.ys.map (·.f)).map fun f => (f.n + 1) / 2).sum
    split_ifs <;> (try simp only [List.length_append, List.length_cons, List.length_nil, ExecLedger.zero_len]) <;> omega
  obtain ⟨o1, o2, -⟩ := like_blank cb zw
  obtain ⟨ls, st⟩ := st _ _ (by rw [List.map_map]; exact (Nat.le_of_add_left_le rm.le).trans (r7.trans (by decide))) o1 o2 (fun j o => by
    simp only [aw, at_set k.cols 8 _ _ (by omega), if_neg (by omega : j ≠ 10), if_neg (by omega : j ≠ 9)]
    split_ifs with p
    exacts [by rw [f2, p]; rfl, rfl, rfl, rfl]) (aw 9) (aw 10)
  refine bind_ok.2 ⟨_, orE_ok.2 cb, bind_ok.2 ⟨(), orE_ok.2 (test_ok.2 (List.forall_mem_append.2 ⟨z, zw⟩)), bind_ok.2 ⟨_, orE_ok.2 st, bind_ok.2 ⟨_, Eq.trans ?_ y, by rw [← hh]; rfl⟩⟩⟩⟩
  exact more_nrm.symm.trans ((congrArg (fun z : Blk => more c nf.net (nf.kit z.br).rules g v.s s v.m _ {z with cols := put3 k.cols [] [] [], lists := []}) q3).trans
    (more_nrm (k := {k with cols := _, lists := []})))
def Sub (w v : VS) : Prop := (w.s = v.s ∧ w.m = v.m) ∧ w.R.seals.length ≤ v.R.seals.length ∧ w.R.octets.length ≤ v.R.octets.length ∧ w.R.apps.length ≤ v.R.apps.length
theorem fold_sub (ro : Roomy c nf) : ∀ {bs : List Str} {v w}, Sub w v → bs.foldlM (VS.step M c nf g) v = .ok v' → ∃ w', bs.foldlM (VS.either M c nf g A) w = .ok w'
  | [], _, _, _, _ => ⟨_, rfl⟩
  | b :: _, v, ⟨_, _, R, l⟩, ⟨⟨rfl, rfl⟩, s⟩, h => by
    obtain ⟨u, e, h⟩ := bind_ok.1 h
    suffices ∃ w', VS.either M c nf g A ⟨v.s, v.m, R, l⟩ b = .ok w' ∧ Sub w' u from let ⟨_, x, y⟩ := this; (fold_sub ro y h).imp fun _ z => bind_ok.2 ⟨_, x, z⟩
    have o := other_of ro e R l
    simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok, List.length_append] at e s
    obtain ⟨q, e1, _, e2, m, e3, p, e4, _, e5, rfl⟩ := e
    rw [VS.either]
    split
    · exact ⟨_, o, ⟨rfl, rfl⟩, by simp only [List.length_append]; omega⟩
    · simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok, List.length_append]
      exact ⟨_, ⟨q, e1, (), e2, m, e3, p, e4, (), by omega, rfl⟩, ⟨rfl, rfl⟩, by simp only [List.length_append]; omega⟩
theorem step_len {net s s' k} (h : LS.step c net g s b = some (s', k)) : s'.len = s.len + 1 := by
  iterate 15 obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h; rfl
def Ow (c : Cfg) (m m' : Cs) (y : ℕ) (c0 : Str) (k : Blk) : Prop := let nc := ((leb 0 5).run' [c0]).getD 0; let a := (lebE 5 nc).length; let cb := sub c0 a (52 * nc)
  c0.length = a + 52 * nc + (lebE 5 k.ms.length).length + 83 * k.ms.length ∧ ∀ Cn, In Cn m →
    (∀ z ∈ k.ys.zip k.xs, ClearSideFacts.Made Cn (z.1.st.headD default).m (if z.1.ids.length = 0 then y else 0) (outs z)) → ClearSideFacts.Made Cn (tq 3 cb) y (chunks 52 nc cb) →
    In Cn m' ∧ ∀ y ∈ k.ys.zip k.xs, Took c Cn y
theorem either_inv (h : v.either M c nf g A b = .ok v') : ∃ b' k, (Like b' b ∧ v.s.step c nf.net g b' = some (v'.s, k)) ∧ Ow c v.m.coins v'.m.coins (val (b'.take 4)) (k.cols.getD 0 []) k ∧
    (v.s.len + 1 = c.stop → sub b 132 32 = zero 32) ∧ (v.R.Brief → v'.R.Brief) ∧ ∀ ys, Got M nf g ys v.R → Got M nf g (ys ++ k.ys.filter (!A ·.f.t)) v'.R := by
  have t : ∀ {b s k}, v.s.step c nf.net g b = some (s, k) → ∀ y ∈ k.ys, A y.f.t = A v.s.len := fun e y m => congrArg A (mines_n (lax_facts (step_lax e)).1.2.2 y m).2
  rw [VS.either] at h
  split at h <;> rename_i a <;> simp only [VS.step, VS.other, bind_ok, orE_ok, pure_ok, test_ok, List.forall_mem_append] at h
  · obtain ⟨u, x, -, ⟨-, z⟩, ⟨s, k⟩, e, m, y, rfl⟩ := h
    obtain ⟨o1, o2, o3⟩ := like_blank x z
    obtain ⟨-, n, l⟩ := col_ok x
    have d : (refit b (put3 u [] [] [])).take 164 = b.take 164 := List.take_left' (List.length_take_of_le (by omega))
    refine ⟨_, k, ⟨Like.symm ⟨_, _, x, o1, o2, o3⟩, e⟩, ?_, fun p => Eq.trans ?_ (more_stop y p), id, fun ys G => ?_⟩
    · rw [← Option.some.inj (o1.symm.trans (lax_facts (step_lax e)).1.1), show List.getD _ 0 [] = _ from (o3 0 (.inl (by decide))).trans ((e3 n [] [] []).1 0 (.inl (by decide))).symm,
        show List.take 4 _ = (refit b (put3 u [] [] [])).take 4 by simpa [List.take_take] using congrArg (List.take 4) (o2.trans d.symm)]
      exact more_own _ _ _ _ _ _ _ _ _ _ y
    · simpa only [sub, List.drop_take, List.take_take, min_self] using congrArg (sub · 132 32) d.symm
    · rwa [List.filter_eq_nil_iff.2 fun y m => by simp [t e y m, a], List.append_nil]
  · obtain ⟨⟨s, k⟩, e, -, -, m, y, p, q, -, n, rfl⟩ := h
    have x := (lax_facts (step_lax e)).1.1
    exact ⟨b, k, ⟨⟨_, _, x, x, rfl, fun _ _ => rfl⟩, e⟩, more_own _ _ _ _ _ _ _ _ _ _ y, more_stop y, fun _ => n,
      fun ys G => by rw [List.filter_eq_self.2 fun y m => by simp [t e y m, a]]; exact G.app (proofs_ok q)⟩
theorem fold_inv : ∀ {bs : List Str} {v}, bs.foldlM (VS.either M c nf g A) v = .ok v' → ∃ bs' ks, (List.Forall₂ Like bs' bs ∧ LS.run c nf.net g v.s bs' = some (v'.s, ks)) ∧
    (v.R.Brief → v'.R.Brief) ∧ ∀ ys, Got M nf g ys v.R → Got M nf g (ys ++ (ks.flatMap (·.ys)).filter (!A ·.f.t)) v'.R
  | [], _, h => pure_ok.1 h ▸ ⟨[], [], ⟨.nil, rfl⟩, id, fun _ x => (List.append_nil _).symm ▸ x⟩
  | b :: bs, v, h => by
    obtain ⟨u, e, h⟩ := bind_ok.1 h
    obtain ⟨b', k, ⟨a1, a2⟩, -, -, a3, a4⟩ := either_inv e
    obtain ⟨bs', ks, ⟨d1, d2⟩, d3, d4⟩ := fold_inv h
    exact ⟨b' :: bs', k :: ks, ⟨.cons a1 d1, by rw [LS.run, a2]; exact congrArg (Option.map _) d2⟩, d3 ∘ a3, fun ys x => by
      rw [List.flatMap_cons, List.filter_append, ← List.append_assoc]; exact d4 _ (a4 _ x)⟩
theorem after_inv (h : afterO M c nf g A r bs = some v) : (nf.ok M c r ∧ v.R.Brief) ∧ ∃ bs' ks, ledgerV c nf.net g bs' = some (v.s, ks) ∧ List.Forall₂ Like bs' bs ∧
    Got M nf g ((ks.flatMap (·.ys)).filter (!A ·.f.t)) v.R := by
  obtain ⟨_, a, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, a⟩ := Option.ite_none_right_eq_some.1 a
  obtain ⟨_, d, rfl⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨_, _, ⟨x, y⟩, z, u⟩ := fold_inv (opt_ok.1 e)
  exact ⟨⟨o, z ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩, _, _, Option.bind_eq_some_iff.2 ⟨_, d, y⟩, x, u [] ⟨[], rfl, nofun, nofun, nofun, nofun⟩⟩
theorem snoc_inv (h : afterO M c nf g A r (bs ++ [b]) = some v') : ∃ v, afterO M c nf g A r bs = some v ∧ v.either M c nf g A b = .ok v' := by
  simp only [afterO, Option.bind_eq_some_iff, opt_ok, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure, bind_ok] at h ⊢
  exact let ⟨_, a, _, d, e⟩ := h; ⟨_, ⟨_, a, d⟩, e⟩
theorem strip : ∀ {bs : List Str} {us : List (List Str)} {v}, us.Forall₂ (fun u' z => ∃ u ∈ cols z.1, u'.Forall₂ (·.length ≤ ·.length) u ∧
    ∀ j, A z.2 ∧ j ∈ [8, 9, 10] ∨ u'[j]? = u[j]?) (bs.zipIdx v.s.len) → bs.foldlM (VS.either M c nf g A) v = .ok v' →
    ∃ bs' : List Str, bs'.map cols = us.map some ∧ bs'.foldlM (VS.either M c nf g A) v = .ok v'
  | [], _, _, .nil, h => ⟨[], rfl, h⟩
  | b :: bs, u' :: _, v, .cons ⟨u, x, l, y⟩ t, h => by
    obtain ⟨w, e, h⟩ := bind_ok.1 h
    obtain ⟨_, _, ⟨-, s⟩, -⟩ := either_inv e
    obtain ⟨bs', p, q⟩ := strip (step_len s ▸ t) h
    suffices ∃ b', cols b' = u' ∧ v.either M c nf g A b' = .ok w from let ⟨b', i, j⟩ := this; ⟨b' :: bs', congrArg₂ _ i p, bind_ok.2 ⟨_, j, q⟩⟩
    by_cases a : A v.s.len; swap
    · exact ⟨b, List.ext_getElem? (fun j => (y j).resolve_left (a ·.1)) ▸ x, e⟩
    simp only [VS.either, if_pos a, VS.other, bind_ok, orE_ok, test_ok, List.forall_mem_append] at e ⊢
    obtain ⟨_, x', -, ⟨z, z'⟩, e⟩ := e
    cases x.symm.trans x'
    obtain ⟨-, n, o⟩ := col_ok x
    have o : (b.take 196).length = 196 := List.length_take_of_le o
    have n' := l.length_eq.trans n
    have z : ∀ x ∈ u', x.length < 2 ^ 28 := fun x m => let ⟨i, j, k⟩ := f2l l x m; k.trans_lt (z i j)
    have cb : cols (b.take 196 ++ body u') = some u' := by rw [cols, List.drop_left' o, ← n', StateT.run', many_body u' z]; rfl
    refine ⟨_, cb, _, cb, ?_⟩
    rw [show put3 u' [] [] [] = put3 u [] [] [] from List.ext_getElem? fun j => by
      simp only [put3, List.getElem?_set, List.length_set, n, n']
      split_ifs <;> first | rfl | exact (y j).resolve_left (by simp; omega), List.take_left' o,
      show refit (b.take 196 ++ body u') = refit b by funext; rw [refit, refit, List.take_append_of_le_length (by omega), List.take_take]; rfl]
    exact ⟨(), ⟨z, z'⟩, e⟩
attribute [local irreducible] frame ClearSideFacts.Made in
theorem own (bs) : ∀ {v ch}, afterO M c nf g A r bs = some v → parse c bs = some ch → (v.s.len = bs.length ∧ ch.len = bs.length) ∧ In (Of ch) v.m.coins ∧
    ∃ l ∈ evs c bs, (∀ u ∈ ch.moves, u.2.ids = [] ∨ ∃ z ∈ ch.txs, ClearSideFacts.Fact c ch bs l z u.2) ∧ ∀ z ∈ ch.txs, ∃ u ∈ ch.moves, ClearSideFacts.Fact c ch bs l z u.2 := by
  have B := @Option.bind_eq_some_iff
  induction bs using List.reverseRecOn with
  | nil => exact ClearSideFacts.own (M := M) colsI []
  | append_singleton bs b ih =>
    intro v' ch' a p
    obtain ⟨v, a, e⟩ := snoc_inv a
    rw [parse, List.foldlM_append] at p
    obtain ⟨ch, p, q⟩ := B.1 p
    obtain ⟨⟨n1, n2⟩, i, l, el, f1, f2⟩ := ih a p
    obtain ⟨b', k, ⟨lk, e⟩, ⟨x1, x2⟩, -⟩ := either_inv e
    obtain ⟨tx, ms, c1, c2, c3, c4⟩ := colsI _ _ _ _ _ _ _ e x1
    replace c3 := lk.ev _ c3
    obtain ⟨_, _, y1, y2, y3, y4⟩ := lk
    rw [y1] at c1
    replace c1 := (congrArg (· >>= (moves c b v.s.len).run') y2).trans (moves_e (fun _ => .inl) y1 y2 y4 y3 c1)
    replace c4 : List.Forall₂ (Seen b) _ _ := c4.imp fun _ _ => .imp_right (.imp_right (.imp_left fun s t => let ⟨_, m, j⟩ := s t
      ⟨_, y2, by cases y1.symm.trans m; exact j.imp fun i e => e.trans (congrArg (sub · _ _) (y4 11 (.inr (by decide))).symm)⟩))
    obtain ⟨_, q, ⟨⟩⟩ := B.1 q
    obtain ⟨_, -, q1⟩ := B.1 q; obtain ⟨_, -, q2⟩ := B.1 q1; obtain ⟨_, q3, ⟨⟩⟩ := B.1 q2
    cases (n2.trans n1.symm ▸ q3).symm.trans c1
    clear q q1 q2
    generalize hc : Chain.mk .. = ch'
    have t : ch'.txs = ch.txs ++ tx := hc ▸ rfl
    have w : ch'.moves = ch.moves ++ _ := (congrArg Chain.moves hc).symm
    have sb : ch.moves ⊆ ch'.moves := w ▸ List.subset_append_left _ _
    have nw : ∀ u ∈ ms ++ [_], (_, u) ∈ ch'.moves := fun u h => w ▸ List.mem_append_right _ (List.mem_map_of_mem h)
    obtain ⟨j, tk⟩ := x2 (Of ch') (fun a z h => (i a z h).mono sb) (fun y h => by
      obtain ⟨z, h, ⟨-, -, o, -⟩, -, -, -, u⟩ := f2l c4 y h
      have := made_of (nw _ (List.mem_append_left _ (List.of_mem_zip h).2))
      rw [u] at this
      simp only [← o, List.length_eq_zero_iff]; exact this) (by have := made_of (nw _ (List.mem_append_right _ (.head _))); rwa [if_pos rfl] at this)
    have f : ∀ z ∈ tx.zip ms, ClearSideFacts.Fact c ch' (bs ++ [b]) (l ++ _) z.1 z.2 := fun z h => (f2r c4 z h).imp fun y u =>
      ⟨tk y u.1, List.mem_append_right _ (List.mem_map_of_mem (f := fun y : Mined × Ext => (y.1.f.n, y.2.ev)) u.1), b, by simp, u.2⟩
    have o := fun z u => ClearSideFacts.Fact.mono (c := c) (z := z) (u := u) sb (List.subset_append_left bs [b]) (List.subset_append_left l ((k.ys.zip k.xs).map fun y => (y.1.f.n, y.2.ev)))
    refine ⟨⟨?_, by rw [← hc, List.length_append, ← n2]; rfl⟩, j, l ++ (k.ys.zip k.xs).map fun y => (y.1.f.n, y.2.ev), ?_, fun u h => ?_, fun z h => ?_⟩
    · exact ((step_len e).trans (congrArg (· + 1) n1)).trans (by simp)
    · obtain ⟨L, e1, rfl⟩ := Option.map_eq_some_iff.1 el
      rw [n1] at c3
      simp only [Option.mem_def, evs, List.zipIdx_append, Nat.zero_add, List.mapM_append, e1, List.zipIdx_singleton, List.mapM_cons, List.mapM_nil, c3]
      simp
    · rcases List.mem_append.1 (w ▸ h) with h | h
      · exact (f1 u h).imp_right (.imp fun _ => .imp (t ▸ List.mem_append_left _) (o _ _))
      obtain ⟨u, h', rfl⟩ := List.mem_map.1 h
      rcases List.mem_append.1 h' with h | h
      · obtain ⟨z, y, rfl⟩ := List.mem_map.1 ((List.map_snd_zip c2.ge).symm ▸ h : u ∈ (tx.zip ms).map Prod.snd)
        exact .inr ⟨_, t ▸ List.mem_append_right _ (List.of_mem_zip y).1, f z y⟩
      · exact .inl (List.mem_singleton.1 h ▸ rfl)
    · rcases List.mem_append.1 (t ▸ h) with h | h
      · exact (f2 z h).imp fun _ => .imp (@sb _) (o _ _)
      obtain ⟨z, y, rfl⟩ := List.mem_map.1 ((List.map_fst_zip c2.le).symm ▸ h : z ∈ (tx.zip ms).map Prod.fst)
      exact ⟨_, nw _ (List.mem_append_left _ (List.of_mem_zip y).2), f z y⟩
end ByteValidator.TakenAlike
