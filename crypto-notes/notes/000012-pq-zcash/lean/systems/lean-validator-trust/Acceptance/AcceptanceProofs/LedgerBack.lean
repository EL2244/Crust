import Acceptance.AcceptanceProofs.PaymentTaken
import Acceptance.AcceptanceProofs.WalletWitness
/-! ByteValidator.ledBack. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block name fmd ByteValidator.dig nxQ initQ zidQ digQ LS.step more
theorem tn_one {lf : ℕ → Str} {p y} (h : ∀ q, lf q = if q = p then y else zero 64) : ∀ d q,
    tn 23 lf d q = if q = p / 2 ^ d then climb 23 (fun h => (p.testBit h, emp h)) y d else emp d
  | 0, q => by simpa [tn, climb, emp] using h q
  | d + 1, q => by
    rw [tn, tn_one h d, tn_one h d, climb, pairOf, Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul, emp]
    generalize p / 2 ^ d = r
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
variable {c : Cfg} {W : Wal} {fl : Nets Lib} {L : ℕ} (ok : W.Ok c fl L)
theorem mint_cm : (W.mint c).cm c = W.note.cm c := by simp only [Mint.cm, Mint.call, Mint.alc, Wal.mint, Nat.zero_div, Nat.zero_mod, add_zero]; rfl
theorem wal_note (w : Wallet) : w.note = w.wal.note := by simp only [Wallet.note, Mint.alc, Nat.zero_div, add_zero]; rfl
theorem born_eq {ch : Chain} (a : ch.mints = [W.mint c]) (b : ch.forms = []) (t) : ch.born c t = if c.delay = t then [W.note.cm c] else [] := by
  simp only [Chain.born, a, b, List.filter_cons, List.filter_nil, decide_eq_true_eq, List.flatMap_nil, List.append_nil, show (W.mint c).t = 0 from rfl, Nat.zero_add]
  rw [← mint_cm]; exact apply_ite (List.map _) (c.delay = t) _ _
def Idle (e : ℕ) (F : FS) : Prop := F.recs = recs0 e ∧ F.N = 0
theorem recs_succ (e) : recs0 (e + 1) = recs0 e ++ [record e []] := by rw [recs0, List.range_succ, List.map_append]; rfl
/-- After n blocks. -/
def Good (W : Wal) (c : Cfg) (fl : Nets Lib) (n : ℕ) (z : List Str × LS × Str) (h : Log) : Prop := ∃ s0 m, ∃ (ks : List Blk) (ch : Chain),
  (St z.2.1 m (if n = 0 then 0 else W.v) ∧ m.hh = z.2.2 ∧ (ch.len = n ∧ ch.mints = (if n = 0 then [] else [W.mint c]) ∧ ch.forms = []) ∧
    ∀ i F, z.2.1.files[i]? = some F → Idle i F) ∧ (min (n + 1) c.life ≤ z.2.1.anc.length ∧ (∀ q ∈ ks, q.ys = [] ∧ rlog q.cols = none) ∧ parse c z.1 = some ch) ∧
  ∀ k, h.Le k → LS.init c k = some s0 ∧ Inv c k z.2.1 ch [] ∧ ∀ r, lm c fl k s0 .init (z.1 ++ r) = (lm c fl k z.2.1 m r).map (ks ++ ·)
theorem lm_cons {k s m b s' m' q} (a : LS.step c fl.net k s b = some (s', q) ∧ q.br = 0) (e : more c fl.net fl.k0.rules k s s' m b q = .ok m') (r) :
    lm c fl k s m (b :: r) = (lm c fl k s' m' r).map (q :: ·) := by rw [lm, a.1, Option.bind_some, if_pos a.2, e]; rfl
theorem parse_snoc {bs b ch ch'} (h : parse c bs = some ch) (a : ch.add c b = some ch') : parse c (bs ++ [b]) = some ch' := by
  rw [parse] at h ⊢; rw [List.foldlM_append, h]; simpa using a
include ok
theorem init : Does (initQ c) (2 ^ 19) (LS.init c) fun s => (St s .init 0 ∧ s.anc.length = 1) ∧ ∀ i F, s.files[i]? = some F → Idle i F := by
  have n := ok.net.1
  have w : (zf 40 c.pid).length = 40 := by simp [zf, n.pid]
  unfold initQ LS.init
  simp only [test, if_pos n, bind, Option.bind_some]
  refine ((dg (n := 0) (.inl rfl) _ (by decide) (by simp [zf, n.pid])).bind (m := 0) fun z u => .pure ⟨⟨⟨⟨fun _ => Std.HashSet.not_mem_empty, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
    List.forall_mem_singleton.2 w, fun i F e => ?_⟩, rfl⟩, fun i F e => ?_⟩).le (by omega) fun _ => id
  · rcases i with _ | i <;> cases e; exact ⟨u, w⟩
  · rcases i with _ | i <;> cases e; exact ⟨rfl, rfl⟩
theorem nx_ok {n z h ms} {P : ℕ → FS → Prop} {fo : List Form} (G : Good W c fl n z h) (l : n ≤ W.t) (b : z.2.1.ms.length + ms.length + (fo.flatMap (·.cms)).length ≤ 2 ∧ ∀ y ∈ fo.flatMap (·.cms), y.length = 62)
    (f : (fo.flatMap (·.filed c)).length ≤ 2) (q : ∀ i F, Idle i F → P i F) (p : let e := c.era n; let k := ((fo.flatMap (·.filed c)).map val).mergeSort
      ∀ F G, P e F → G.recs = F.recs ++ [record e k] ∧ G.N = k.length → P (e + 1) G) : z.2.1.anc.head? = some z.2.1.anc.head! ∧ Does (nxQ c z.2.1 ms fo) 14 (nx c · z.2.1 z.2.1.anc.head! ms fo)
      fun x => [x.r.2.1, x.r.2.2, x.F.nr.1, x.zd].map List.length = [64, 40, 32, 32] ∧ ∀ i F, x.fs[i]? = some F → FL F ∧ P i F := by
  obtain ⟨_, m, _, ch, ⟨S, -, e, pf⟩, ⟨an, -⟩, k⟩ := G
  have I := (k h (.refl h)).2.1
  have t := ok.time; have := era_mono (c := c) (s := n) (t := W.t + c.delay); unfold Wal.Time at t
  have e := I.len.trans e.1
  obtain ⟨a, r, u⟩ := List.exists_cons_of_length_pos (by omega : 0 < z.2.1.anc.length)
  have cu : (fo.flatMap (·.filed c) :: z.2.1.cur).reverse.flatten = fo.flatMap (·.filed c) := by rw [List.reverse_cons, List.flatten_concat, S.e.2.1]; rfl
  rw [← e] at p this
  exact ⟨by rw [u]; rfl, nx_does (by omega) I.fr.1 (S.len.1 _ (by rw [u]; exact .head _)) ⟨by
      have := List.length_filter_le (·.t + c.delay = z.2.1.len) (z.2.1.ms ++ ms); simp only [LS.born, List.length_append, List.length_map] at *; omega,
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => by simp [Mint.cm], b.2⟩⟩ (cu.symm ▸ f) (by have := I.files.1; rw [← I.len] at this; omega)
    (fun i F u => ⟨S.len.2 i F u, q i F (pf i F u)⟩) (cu.symm ▸ p)⟩
theorem upTo (g ms) : ∀ n, n ≤ W.t → (W.upTo c n).Goes Sa (fun z h _ => Good W c fl n z h) (2 ^ 19 + 14 * n) g ms 0
  | 0, _ => (init ok g ms).sure (n' := 0) (fun _ => id) le_rfl fun s h _ _ _ ⟨q, e⟩ => .here ⟨s, .init, [], ⟨0, [], [], [], []⟩, ⟨q.1.1, rfl, ⟨rfl, rfl, rfl⟩, q.2⟩,
      ⟨(min_le_left _ _).trans_eq q.1.2.symm, nofun, rfl⟩, fun k l => ⟨e k l, (init_ok (e k l)).2, fun r => by simp⟩⟩
  | n + 1, l => (upTo g ms n (by omega)).sure (n' := 14 + 0) (fun _ => id) le_rfl fun z h ms _ _ G => by
    have v := ok.val; have t := ok.time; have r := ok.caps; have := era_mono (c := c) (s := n + c.delay) (t := W.t + c.delay); unfold Wal.Time Wal.Caps at *
    have ⟨s0, m, ks, ch, ⟨S, hh, e, _⟩, ⟨n1, n2, n4⟩, k⟩ := G
    have I := (k h (.refl h)).2.1
    have el := I.len.trans e.1
    have m1 : z.2.1.ms.length ≤ 1 := by rw [I.ms, e.2.1]; exact (List.length_filter_le _ _).trans (by split <;> simp)
    obtain ⟨a, d⟩ := nx_ok ok (ms := if n = 0 then [W.mint c] else []) (fo := []) G (by omega) ⟨by split <;> simp <;> omega, nofun⟩ (Nat.zero_le _) (fun _ _ => id) fun F G u x =>
      ⟨by rw [x.1, u.1, recs_succ]; simp, by simpa using x.2⟩
    refine (d h ms).sure (fun _ => id) le_rfl fun x h' _ gr _ ⟨q, y⟩ => .here ?_
    generalize he : (if n = 0 then [(W.mint c).ow ++ _ ++ _] else []) = es
    have ml : W.mr.length = 12 := by have := ok.len.1; simp only [List.map, List.cons.injEq] at this; exact this.2.2.2.1
    have dr : ((W.mint c).ow ++ W.mr ++ le 7 W.v).drop 76 = le 7 W.v := List.drop_left' (by simp [Wal.mint, ml])
    have vl : val (le 7 W.v) = W.v := (ExecLedger.val_le _ _).trans (Nat.mod_eq_of_lt (by omega))
    have me : mintsOf n es = if n = 0 then [W.mint c] else [] := by
      subst he; split
      · simp only [‹n = 0›, mintsOf, List.zipIdx_singleton, List.map, dr, vl]; simp [Wal.mint]
      · rfl
    obtain ⟨m', u, mv, ⟨S', h1⟩, h2, h3, h4⟩ := quiet_step (c := c) (net := fl.net) (ru := fl.k0.rules) (es := es) S (br0 ok (by omega)) (by subst he; split <;> simp)
      (by subst he; split; exacts [List.forall_mem_singleton.2 ⟨by simp [Wal.mint, ml], by rw [dr, vl]; omega⟩, nofun]) (by rw [el]; dsimp only at r ⊢; omega)
      (by subst he; dsimp only at r ⊢; split <;> simp only [List.length_cons, List.length_nil] <;> omega) a ⟨q.1, fun i F u => (q.2 i F u).1⟩
    simp only [el, me, hh] at S' h1 h3 h4
    refine ⟨s0, m', ks ++ [u], _, ⟨by convert S' using 1; cases n <;> simp [Wal.mint], h1, ⟨rfl, by rw [e.2.1]; split <;> rfl, by rw [e.2.2]; rfl⟩, fun i F u => (q.2 i F u).2⟩,
      ⟨by simp only [LS.next, List.length_cons, List.length_take]; omega, List.forall_mem_append.2 ⟨n2, List.forall_mem_singleton.2 h2⟩, parse_snoc n4 (h3 ch e.1)⟩,
      fun j l => ⟨(k j (gr.1.trans l)).1, ?_, fun r => ?_⟩⟩
    · obtain ⟨_, x, -, w, -⟩ := ExecLedger.step_ok ok.net.1 (k j (gr.1.trans l)).2.1 (h4 j (y j l)).1.1
      cases x.symm.trans (h3 ch e.1)
      rwa [h2.1] at w
    rw [List.append_assoc, (k j (gr.1.trans l)).2.2, List.singleton_append, lm_cons (h4 j (y j l)).1 (h4 j (y j l)).2, Option.map_map]
    exact congrArg (Option.map · _) (funext fun _ => by simp)
end LedgerBytes
open LedgerBytes ExecLedger
attribute [local irreducible] H hc block name fmd ByteValidator.dig nxQ initQ zidQ digQ LS.step more cd
theorem ledBack : LedBack := fun c fl W L hm g ms ok => by
  have t := ok.time; have v := ok.net; have := era_mono (c := c) (W.t.le_add_right c.delay); have ie := ix_le (c := c) t.2.1; unfold Wal.Time Wal.NetOk at *
  refine ((upTo ok g ms _ le_rfl).sure (n' := 2 + (7 + (14 + 0))) (fun _ => id) le_rfl fun z h ms _ _ G => ?_).le (by omega) le_rfl
  have ⟨s0, m, ks, ch, ⟨S, hh, e, pf⟩, ⟨n1, n2, n4⟩, k⟩ := G
  rw [if_neg (by omega)] at e
  rw [if_neg (by omega)] at S
  have I := (k h (.refl h)).2.1
  have el := e.1
  have m0 : z.2.1.ms = [] := by rw [I.ms, e.2.1]; simp [Wal.mint]; omega
  obtain ⟨a, d⟩ := nx_ok ok (ms := []) (fo := [W.form c]) (P := fun _ _ => True) G le_rfl (by simp [m0, Wal.form]) (by simp [Wal.form, Form.filed]) (fun _ _ _ => trivial) fun _ _ _ _ => trivial
  have a1 : z.2.1.anc[W.t - W.l]? = some z.2.1.anc[W.t - W.l]! := by simp [show W.t - W.l < z.2.1.anc.length by omega]
  have a2 : z.2.1.files[c.ix W.l]? = some z.2.1.files[c.ix W.l]! := by have := I.files.1; rw [el] at this; simp [show c.ix W.l < z.2.1.files.size by omega]
  have rt := I.anc _ _ a1 (by omega)
  rw [show ch.len - (W.t - W.l) = W.l by omega, tn_one (p := Wal.place c) (y := W.leaf c) fun q => by
    rw [Chain.leaf, born_eq e.2.1 e.2.2, Wal.place]
    split
    · by_cases u : q % 2 ^ 15 = 0
      · rw [u, if_pos (by omega), ← ‹c.delay = q / 2 ^ 15›]; simp [Wal.leaf, Option.filter, t.1]
      · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
    · rw [if_neg (by omega)]; rfl, if_pos (by unfold Wal.place; omega)] at rt
  have fL := S.len.2 _ _ a2
  generalize z.2.1.files[c.ix W.l]! = F, z.2.1.anc[W.t - W.l]! = an at a1 a2 rt fL
  refine (zid2 _ (S.len.1 _ (List.mem_of_getElem? a1)) fL.2 h ms).sure (fun _ => id) le_rfl fun zd h1 ms g1 _ ⟨l1, y1⟩ => (dg (n := 6) (.inl rfl) _ (by decide) (core_eq ok l1).2 h1 ms).sure (fun _ => id) le_rfl
    fun y h2 ms g2 _ ⟨l2, y2⟩ => (d h2 ms).sure (fun _ => id) le_rfl fun x h3 ms g3 _ ⟨l3, y3⟩ => .here ?_
  have ls : [zd, y.1, F.nr.1].map List.length = [32, 32, 32] := by simp [l1, l2, fL.1]
  have sk := stmt_ok ok ls (zero_len 420) []
  refine ⟨has ok hm _ _ _, ⟨sk.1, rfl, sk.2.1, sk.2.2.1, rfl, Nat.one_pos, (by decide : (2 + 1) / 2 = 1), ?_, no0⟩,
    ⟨W.t + 1, ch.mints ++ [], ch.forms ++ [W.form c], ch.txs ++ (paid W c fl.net).1, ch.moves ++ (paid W c fl.net).2⟩, ⟨by rw [e.2.1]; rfl, by rw [e.2.2]; rfl⟩, fun j l st as sl u1 u2 u3 => ?_⟩
  · have := List.sum_le_card_nsmul ((recs0 (c.ix W.l)).map List.length) 22024 (List.forall_mem_map.2 fun r m => by have := (recs_ok ok _).1 r m; omega)
    refine (List.length_flatten.trans_le this).trans_lt ?_
    simp only [recs0, List.length_map, List.length_range, smul_eq_mul]; omega
  obtain ⟨s', m', q, p2, p3, p4, p5⟩ := pay_step ok (lw := an.2) S ⟨I.len.trans el, m0⟩ (fun i F u => (pf i F u).2) a l3.1 (a1.trans (congrArg _ (Prod.ext rt rfl))) a2 (pf _ _ a2).1 ls ⟨u1, u2, u3⟩
  rw [hh] at p4 p5
  have k := k j (g1.1.trans (g2.1.trans (g3.1.trans l)))
  obtain ⟨p5, p6⟩ := p5 j (y3 j l) (y1 j (g2.1.trans (g3.1.trans l))) (y2 j (g3.1.trans l))
  exact ⟨s0, ks, q, k.1, by rw [k.2.2, lm_cons p5 p6]; rfl, n2, by rw [p2]; rfl, p3, parse_snoc n4 (p4 ch el)⟩
theorem wal_paid {c} {w : Wallet} {bs ch} (t : c.ix w.l < 1024) (h : parse c bs = some ch) (e : ch.mints = [w.wal.mint c] ∧ ch.forms = [w.wal.form c]) : w.Paid c bs := by
  rw [Wallet.Paid, wal_note]
  exact ⟨_, h, _, e.2, e.1 ▸ congrArg ([·]) mint_cm, ⟨Nat.two_pos, _, t, .inl rfl⟩, rfl, by simp [Wal.form, Form.alc, Form.Ac, Wallet.wal]⟩
theorem wal_ok {c} {fl : Nets Lib} {w : Wallet} {e} (r : e ∈ rdy c fl) (u : e.1 ≤ w.fee ∧ w.t ≤ e.2) (f : w.Fits c) (y : w.Y.length = 48) : w.wal.Ok c fl (2 ^ 20) := by
  obtain ⟨⟨t, n, k, o⟩, r⟩ := Option.ite_none_right_eq_some.1 r
  rw [← Option.some.inj r] at u
  clear r
  obtain ⟨l, v, d, f⟩ := f
  dsimp only at u
  rw [wal_note] at f
  generalize List.foldl _ _ _ - 1 = T at t n k u o
  rw [Cfg.br, List.filter_eq_nil_iff.2 fun z m => by have := o z m; simp; omega, List.getLastD_nil] at v
  have := era_mono (c := c) (w.t.le_add_right c.delay); have := era_mono (c := c) (Nat.add_le_add_right u.2 c.delay)
  have i : c.ix w.l ≤ c.ix T := Nat.div_le_div_right (by omega)
  have c1 := fun b => cd_le (b := b) i
  have := c1 fl.k0.rules.r[25]!; have := c1 fl.k0.rules.r[29]!
  simp only [List.map, List.cons.injEq] at l
  refine ⟨⟨⟨(by decide : 1 ≤ 16), l.2.1, l.2.2.1, fun p _ => ?_⟩, rfl, Nat.succ_pos _, rfl⟩, by simp [Wallet.wal, l, y], by simp only [Wallet.wal]; omega, by simp only [Wallet.wal, Wal.Time]; omega,
    ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1, i.trans n.2.2.2.2.1, n.2.2.2.2.2⟩, by simp only [Wallet.wal, Wal.Caps, List.length_nil] at k ⊢; omega,
    List.nodup_cons.2 ⟨mt List.mem_singleton.1 (f (c.era w.t) (by omega)), List.nodup_singleton _⟩, fun z m => u.2.trans_lt (o z m)⟩
  simp only [Wallet.wal, Wallet.acct, Acct.node]
  split
  exacts [⟨H_len _, by rintro _ _ ⟨⟩; exact ⟨y, l.1⟩⟩, ⟨H_len _, nofun⟩]
end ByteValidator
#print axioms ByteValidator.ledBack
