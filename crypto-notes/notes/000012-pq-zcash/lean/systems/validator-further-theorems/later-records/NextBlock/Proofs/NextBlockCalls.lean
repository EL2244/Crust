import NextBlock.Proofs.StateInvariant
import NextBlock.Proofs.FormReadBack
import NextBlock.Proofs.OrderRelation
import NextBlock.Proofs.OneFormBlock
import Acceptance.AcceptanceProofs.LedgerBack
/-! Calls of the next block; the state after a chain; the ledger takes the block. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block name fmd ByteValidator.dig zidQ digQ zcQ record cd tn piece
variable {c : Cfg} {net : Net} {g : Log} {X : Type} {M : Mods X} {nf : Nets X}
theorem zf2_does (f) : ∀ i w (l : List ℕ), w.length = 40 → Does (zf2Q f i w l) (l.length + 1) (zf2 · f i w l) (·.length = 40)
  | _, _, _ :: _ :: l, u => ((zc2 _ _ (by simp [u])).bind fun w u => zf2_does f _ w l u).le (by simp; omega) fun _ => id
  | _, _, [_], u => zc2 _ _ (by simp [u])
  | _, _, [], u => .pure u
theorem next_does {s : LS} {ms} {fo : List Form} (t : s.len < 2 ^ 25) (fr : s.fr.length = 25) (a : s.anc.head!.2.length = 40)
    (b : (s.born c ms fo).length ≤ 2 ^ 15 ∧ ∀ y ∈ s.born c ms fo, y.length = 62) (f : (fo.flatMap (·.filed c) :: s.cur).reverse.flatten.length ≤ 2 ^ 29)
    (sz : s.files.size = min (c.era s.len) 1023 + 1) (h : ∀ (i : ℕ) F, s.files[i]? = some F → FL F) :
    Does (nextQ c s ms fo) (2 ^ 16 + (2 ^ 29 + 300 + 2)) (nx c · s s.anc.head! ms fo) fun x => [x.r.2.1, x.r.2.2, x.F.nr.1, x.zd].map List.length = [64, 40, 32, 32] := by
  refine Does.bind (P := fun r => r.2.1.length = 64 ∧ r.2.2.length = 40) ?_ fun r u => Does.bind
    (P := fun b => min (c.era (s.len + 1)) 1023 < b.size ∧ ∀ (i : ℕ) F, b[i]? = some F → FL F) ?_ fun b v => ?_
  · simp only [grow, if_neg t.not_ge]
    refine ((fold (I := fun _ w => w.length = 40) (i := 0) _ (fun j z w e u => zc2 _ _ ?_) a).bind (m := 0) fun w u => .pure ⟨?_, u⟩).le (by simp; omega) fun _ => id
    · obtain ⟨y, m, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx (List.mem_of_getElem? e))
      simp [u, ← e, b.2 y m]
    · rcases e : s.fr with _ | _
      · simp [e] at fr
      · rw [rise]; split <;> exact rise_len _ _ _ _ (H_len _)
  · have e : c.era (s.len + 1) = c.era s.len + if (s.len + 1) % c.E = 0 then 1 else 0 := by simp only [Cfg.era, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
    simp only [shut]
    rw [← List.length_map val, ← List.length_mergeSort (le := fun a b => a ≤ b)] at f
    generalize List.mergeSort _ _ = k at f
    have r := rec_any (c.era s.len) f
    split
    · exact (push1 sz h fun F u => ((zc2 _ _ (by simp [u.2])).bind fun w v => (zf2_does _ _ _ k v).bind fun w v => add (n := 280) u _ r.2 (by omega) v).le (by omega) fun _ v => v.1).le le_rfl
        fun b v => ⟨by split at e <;> omega, v.2⟩
    · exact .pure ⟨by split at e <;> omega, h⟩
  · have l : min (c.ix (s.len + 1)) 1023 < b.size := (min_le_min_right _ (ix_le le_rfl)).trans_lt v.1
    have w := v.2 _ _ (Array.getElem?_eq_getElem l)
    simp only [Array.getElem?_eq_getElem l, Option.bind_some, getElem!_pos b (min (c.ix (s.len + 1)) 1023) l]
    exact (zid2 _ u.2 w.2).map fun z y => by simp [u, w.1, y]
theorem run_snoc {b s' k} : ∀ {bs s s1 ks}, LS.run c net g s bs = some (s1, ks) → s1.step c net g b = some (s', k) → LS.run c net g s (bs ++ [b]) = some (s', ks ++ [k])
  | [], _, _, _, h, e => by cases h; rw [List.nil_append, LS.run, e]; rfl
  | _ :: _, _, _, _, h, e => by
    obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨_, _⟩, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
    rw [List.cons_append, LS.run, a, Option.bind_some, run_snoc u e]; rfl
theorem j_all (ro : Roomy c nf) {r} (bs) : ∀ {v}, ByteValidator.after M c nf g r bs = some v → c.Ok ∧ ∃ ch ks ys, parse c bs = some ch ∧ ch.len = bs.length ∧
    ledgerV c nf.net g bs = some (v.s, ks) ∧ Inv c g v.s ch ys ∧ J c v ch ∧ v.m.hh = tipOf c bs := by
  induction bs using List.reverseRecOn with
  | nil =>
    intro v h
    rw [after_nil, VS.init] at h
    obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h).2
    have I := init_ok e
    refine ⟨I.1, _, [], _, rfl, rfl, by rw [ledgerV, e]; rfl, I.2, ?_, rfl⟩
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, u, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 u
    have w : (zf 40 c.pid).length = 40 := by simp [zf, I.1.pid]
    refine ⟨by simp, ⟨by simp, by simpa using w⟩, rfl, fun i F x => ?_, fun _ _ => Nat.two_pow_pos _, nofun, ⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩, ⟨le_rfl, rfl⟩, by simp⟩
    rcases i with _ | i <;> cases x; exact ⟨w, Nat.zero_le _, nofun, nofun⟩
  | append_singleton bs b ih =>
    intro v' h
    obtain ⟨v, e, h⟩ := Option.bind_eq_some_iff.1 (after_snoc M c nf g r bs b ▸ h)
    obtain ⟨o, ch, ks, ys, a1, a2, a3, I, j, -⟩ := ih e
    obtain ⟨ch', k, b1, b2, b3, I', j', b4⟩ := j_step (M := M) (b := b) (v' := v') o ro I j (by revert h; cases v.step M c nf g b <;> rintro ⟨⟩; rfl)
    obtain ⟨s0, e0, a3⟩ := Option.bind_eq_some_iff.1 a3
    exact ⟨o, ch', _, _, parse_snoc a1 b1, by simp [b2, a2], by rw [ledgerV, e0]; exact run_snoc a3 b3, I', j', by rw [b4, a2]; simp [tipOf]⟩
theorem flat_parts : ∀ ps : List Str, (ps.flatMap ptl).length + (ps.flatMap phd).length = ps.flatten.length
  | [] => rfl
  | p :: ps => by have := flat_parts ps; simp only [List.flatMap_cons, List.flatten_cons, List.length_append, ptl, phd, List.length_drop, List.length_take] at *; omega
theorem slots_ok (ok : c.Ok) {f : Form} (o : f.Ok c) {N : ℕ → List Str} {ch : Chain} {S : NSet} (e : f.nf = N (c.ix f.l) ++ if c.pb f.l then N (c.ix f.l + 1) else [])
    (l : ∀ i, (N i).length = f.n) (h : ∀ d < 2, (N (c.ix f.l + d)).Nodup ∧ ∀ y ∈ N (c.ix f.l + d), y ∉ ch.file c (c.ix f.l + d)) (j : ∀ z, S.contains z → ∃ y ∈ ch.file c z.1, z.2 = some y) :
    ∃ S', ([f].flatMap (·.slots c)).foldlM (file1 c) S = some S' := by
  have a : ∀ i < f.n, f.nf[i]? = (N (c.ix f.l + 0))[i]? := fun i m => by rw [e, List.getElem?_append_left (by rwa [l])]; rfl
  have b : ∀ i, f.nf[f.n + i]? = (if c.pb f.l then N (c.ix f.l + 1) else [])[i]? := fun i => by rw [e, List.getElem?_append_right (by rw [l]; omega), l, Nat.add_sub_cancel_left]
  rw [List.flatMap_singleton]
  refine file1_all _ _ (List.forall_mem_map.2 fun i m => ⟨fun x => ?_, fun x => ?_⟩) (List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i k} m n u => ⟨fun x => ?_, fun x => ?_⟩))
  · obtain ⟨y, u, v⟩ := j _ x
    exact (h 0 (by decide)).2 y (List.mem_of_getElem? ((a i (List.mem_range.1 m)).symm.trans v)) u
  · obtain ⟨y, u, v⟩ := j _ x
    have := List.mem_of_getElem? ((b i).symm.trans v)
    split at this
    exacts [(h 1 (by decide)).2 y this u, nomatch this]
  · have := x.2
    rw [Slot.filed, if_pos x.1, a i (List.mem_range.1 m), a k (List.mem_range.1 n)] at this
    exact u.ne ((List.getElem?_inj (by rw [l]; exact List.mem_range.1 m) (h 0 (by decide)).1).1 this)
  · obtain ⟨x, y⟩ := x
    dsimp only at x
    rw [Slot.filed, if_neg (by dsimp only; omega), b, b, if_pos ((era_window ok o.time.1 o.time.2.1).resolve_left (by omega)).1] at y
    exact u.ne ((List.getElem?_inj (by rw [l]; exact List.mem_range.1 m) (h 1 (by decide)).1).1 y)
def moved (c : Cfg) (f : Form) (R : ℕ) (ps : List Str) (y : ℕ) : List (ℕ × Move) := [(y, ⟨[(sgf c f R ps).txc, (sgf c f R ps).tpc], [], []⟩), (y, cb0)]
attribute [local irreducible] grow shut zid in
theorem block_any {f : Form} {R ps} (P : Plain c f R ps) {s : LS} {hh an rt lw zd y nm es} {x : Nx} {F : FS} {st as : ℕ → Str} {sl : Str} (e : s.len = f.t) (h8 : s.anc.head? = some an)
    (a1 : s.anc[f.t - f.l]? = some (rt, lw)) (a2 : s.files[c.ix f.l]? = some F) (hn : ([f].flatMap (·.slots c)).foldlM (file1 c) s.names = some nm) (l : rt.length = 64 ∧ zd.length = 32)
    (u : ∀ g < (f.n + 1) / 2, (st g).length = 420 ∧ st g = st (8 * (g / 8)) ∧ (as g).length = if g < R then 180 else 0) (t : f.t + 1 < 2 ^ 32 ∧ sl.length < 2 ^ 27 ∧ f.n < 4095)
    (E : (Raw es ∧ 0 < c.delay ∧ f.fee ≤ s.pool ∧ s.len < c.stop ∧ (es.length ≠ 0 → c.Open (c.br s.len) (s.len + c.delay + 1))) ∧ worth es ≤ (c.br s.len).sub) :
    let sb := ((List.range (((f.n + 1) / 2 + 7) / 8)).map (st <| 8 * ·)).flatten ++ ((List.range R).map as).flatten; let cs := f.cols ps (col0 es) sb sl (c.word f.t)
    let b := block (f.t + 1) hh (x.at c f.t) cs; let k := f.kern c R ps rt zd; let xs := (List.range ((f.n + 1) / 2)).map fun g => (k.st c net F y g).fill (st g) (as g)
    sb.length = 420 * (((f.n + 1) / 2 + 7) / 8) + 180 * R ∧ (cols b = some cs ∧ 0 < b.length ∧ val (b.take 4) = f.t + 1 → (∀ z ∈ xs, z.Fits) →
    (∀ ch : Chain, ch.len = f.t → ch.add c b = some ⟨f.t + 1, ch.mints ++ mintsOf f.t es, ch.forms ++ [f], ch.txs ++ [(f, sgf c f R ps)], ch.moves ++ moved c f R ps (f.t + 1)⟩) ∧
    (rlog cs).map (·.1) = some [(List.range ((f.n + 1) / 2), sl)] ∧ ∀ g, nx c g s an [] [f] = some x → zid g f.l lw F.fw = some zd → ByteValidator.dig g 1 rNx k.enc = some y →
      s.step c net g b = some (s.next c (mintsOf f.t es) [f] nm x (s.purse, s.pool + ((worth es : ℕ) - f.fee)), ⟨c.no (c.br f.t).bd, mintsOf f.t es, [⟨f, [], xs⟩], [⟨R, [], [], [], sb, k.ll⟩], cs, [(xs, sl)]⟩)) := by
  intro sb cs b k xs
  have r := P.R.1; have n := P.ok.1.nums; have w := (w_any P).2.2.1; have z := P.zero
  have l1 : ∀ y ∈ (List.range (((f.n + 1) / 2 + 7) / 8)).map (st <| 8 * ·), y.length = 420 := List.forall_mem_map.2 fun i m => (u _ (by have := List.mem_range.1 m; omega)).1
  have l2 : ∀ y ∈ (List.range R).map as, y.length = 180 := List.forall_mem_map.2 fun i m => have := List.mem_range.1 m; (u i (by omega)).2.2.trans (if_pos this)
  have f1 := flat_len l1; have f2 := flat_len l2; have c1 := chunks_flat ((List.range R).map as).flatten _ l1; have c2 := chunks_flat [] _ l2
  rw [List.length_map, List.length_range] at f1 f2 c1 c2
  have sl1 : sb.length = _ := List.length_append.trans (congrArg₂ _ f1 f2)
  refine ⟨sl1, fun ⟨b1, b2, b3⟩ fit => ?_⟩
  have h2 : rdBlk c f.t b.length cs = some ((mintsOf f.t es, [f]), _) := (bind_eq (mints_eq _ E.1.1.1 (fun x m => (E.1.1.2 x m).1) _)).trans (bind_eq (forms_any P [] _ _ b2))
  have h13 : (moves c b f.t).run' cs = some ([(f, sgf c f R ps)], moved c f R ps (f.t + 1)) := by
    rw [StateT.run', moves, b3, show cs = col0 es :: cs.tail from rfl, bind_eq (cb_eq _ _), show _ :: cs.tail = f.cols ps _ sb sl _ from rfl, bind_eq (forms_any P _ _ _ b2)]
    simp only [List.mapM_cons, List.mapM_nil, Form.clear, z, Nat.zero_min, num0, many, w, bind_assoc, pure_bind]
    refine (congrArg _ (bind_eq (parts_any (fun _ p => p) ..))).trans ?_
    rw [List.map_id']; rfl
  have rl := rlog_any (C := (f.n + 1) / 2) (by omega) t.2.1
  refine ⟨add_of b1 h2 h13, congrArg _ (rl ..), fun g h hz hy => ?_⟩
  have h3 : ([f].mapM (ext c) : Rd _) ([] :: [] :: [] :: [] :: [] :: (f.cols ps [] sb sl (c.word f.t)).drop 5) = some ([⟨R, [], [], [], sb, k.ll⟩], [[], [], [], [], [], [], [], [], []] ++ cs.drop 9) := by
    simp only [List.mapM_cons, List.mapM_nil, ext, w, z, if_true, bind_assoc, pure_bind]
    refine (bind_eq (parts_any (fun x p => le 4 x ++ fmd x p) ..)).trans ?_
    exact Get sb _ (nil _) sl1 rfl
  have xl : xs.length = (f.n + 1) / 2 := by simp [xs]
  have h6 : mine c net g s f ⟨R, [], [], [], sb, k.ll⟩ = some ⟨f, [], xs⟩ := by
    have ke : (⟨f.n, R, f.l, 0, f.fee, 0, (c.br f.t).bd, [], rt, zd, f.as, f.cms, k.ll, f.nf⟩ : Core) = k := rfl
    rw [List.append_nil] at c2
    simp only [mine, bind, P.ok, e, a1, a2, hz, z, ke, hy, test, and_self, if_true, Option.bind_some, show coreOf c k.enc = k from (core_any P l).1, sb, c1, List.drop_left' f1, c2, show idsOf [] = [] from rfl]
    rw [List.map_congr_left (g := fun g => (k.st c net F y g).fill (st g) (as g)) fun i m => by
      have m := List.mem_range.1 m
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, ← (u i m).2.1, show ((List.range R).map as).getD i [] = as i by
        by_cases v : i < R; exacts [by simp [v], by simp [v, List.length_eq_zero_iff.1 ((u i m).2.2.trans (if_neg v))]]]; rfl,
      if_pos fun x m => have := fit x m; ⟨⟨by simp only [this.1, Nat.zero_le, List.length_nil, and_self], this.2.1, nofun⟩, this.1.2.1⟩, if_pos (by simp)]; rfl
  have mo := mints_ok E.1.1 (t := s.len) (e ▸ P.ok.2.1)
  have := step_of (ms := mintsOf s.len es) (ls := [(xs, sl)]) b1 (by rw [e]; exact h2) h3 mo.1 hn (ys := [⟨f, [], xs⟩]) (by rw [mines, h6, Option.bind_some, mines]; rfl) h8 ((nx_eq E.1.2.1 ..).trans h)
    ((if_neg Bool.false_ne_true).trans (rl ..)) (by simp) (by rw [List.flatMap_singleton, ← xl]; exact cover_all _ _) ((congrArg (fun t => (moves c b t).run' cs) e).trans h13) ⟨rfl, by
      simp only [signsB, List.all_eq_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨(sgf_ok P rt zd).1, rfl, fun x => x.1.false⟩, trivial⟩, List.forall_mem_map.2 fun _ _ => ⟨(sgf_ok P rt zd).2, rfl, rfl⟩⟩⟩
    (spend_ok (congrArg c.word e.symm) E.1.1 (e ▸ And.intro P.ok.2.1 t.1) (by simp [moved, cb0, e]) ⟨E.1.2.2.2.1, mo.2.2.1 ▸ E.1.2.2.2.2, by simp [z]⟩ (by simp [z]) ⟨E.1.2.2.1, E.2⟩)
  rwa [e] at this
theorem due_le {s ch ys} (I : Inv c g s ch ys) : (s.ms.filter (·.t + c.delay = s.len)).length ≤ 1024 := by
  have sub : (s.ms.filter (·.t + c.delay = s.len)).Sublist ch.mints := List.filter_sublist.trans (I.ms ▸ List.filter_sublist)
  have := (List.subperm_of_subset (I.valid.places.sublist (sub.map _)) (l₂ := (List.range 1024).map (s.len - c.delay, ·)) (List.forall_mem_map.2 fun m u => List.mem_map.2
    ⟨m.i, List.mem_range.2 (I.valid.mints m (sub.subset u)).2.1, Prod.ext (by have := of_decide_eq_true (List.mem_filter.1 u).2; dsimp only; omega) rfl⟩)).length_le
  simpa using this
end ByteValidator.LedgerBytes
