import NextBlock.Proofs.TreesAndSeats
import Validator.ValidatorProofs.LedgerSteps
/-! The order's witnesses meet the whole relation; its names are free. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 300
set_option maxRecDepth 4000
namespace ByteValidator.LedgerBytes
open ExecLedger
attribute [local irreducible] H name fmd lk aes sw fldB cat le least vk
/-- What V's tests give of the chain. -/
structure Fit (c : Cfg) (ch : Chain) : Prop where
  born : ∀ t < ch.len, (ch.born c t).length < 2 ^ 15
  len : ∀ f ∈ ch.forms, (∀ y ∈ f.cms, y.length = 62) ∧ ∀ y ∈ f.nf, y.length = 32
  file : ∀ f, (ch.file c f).length ≤ 2 ^ 29
variable {c : Cfg} {ch : Chain} {w : Wish} {z e} (G : w.Guard c ch z e) (S : Fit c ch) (n : e.n < 4096 ∧ e.K < 1023)
theorem shape {O : Ord} {g x net F y r zd} (n0 : O.n = 2 * O.C) (hg : g < O.C) (e : x = ((O.form c ch).kern c (O.R c ch) O.parts r zd).st c net F y g) :
    (x.fee = O.cost g ∧ x.vp = 0 ∧ x.vn = 0) ∧ (x.a = name (H (O.plan c ch g).B) ∧ x.a' = name (H (O.plan c ch (prev O.n g)).B)) ∧ ∀ j < 2,
      x.cm j = (H (cmc c (O.out (2 * g + j)).1 x.al j (O.out (2 * g + j)).2)).take 62 ∧ x.nf 0 j = name (H ((O.inp c ch (2 * g + j)).yc c (c.ix O.l))) ∧
      (c.pb O.l → x.nf 1 j = name (H ((O.inp c ch (2 * g + j)).yc c (c.ix O.l + 1)))) := by
  subst e
  refine ⟨⟨rfl, ite_self _, ite_self _⟩, by simp [Core.st, Core.grp, Form.kern, Ord.form, hg, show prev O.n g < O.C from prev_lt hg], fun j l => ?_⟩
  have a : 2 * g < O.n := by omega
  have b : 2 * g + 1 < O.n := by omega
  have u : (2 * g + 1) / 2 = g := by omega
  interval_cases j <;> simp +contextual [Core.st, Core.grp, Core.A, Form.kern, Ord.form, Ord.names, Stmt.cm, Stmt.nf, List.getElem?_append, u, a, b]
theorem bal_gen {a b : ℕ → ℕ} {n g fee} (n0 : n = 2 * ((n + 1) / 2)) (hg : g < (n + 1) / 2) (h1 : Ord.tot a (2 * g + 2) + fee < 2 ^ 51) (h2 : Ord.tot b n = Ord.tot a n + fee) :
    let s := fun g => (2 ^ 64 + Ord.tot b (2 * g + 2) - Ord.tot a (2 * g + 2) - fee) % 2 ^ 64; let k := if g = 0 then fee else 0
    a (2 * g + 0) + k < 2 ^ 51 ∧ a (2 * g + 1) < 2 ^ 51 ∧ (s g + a (2 * g + 0) + a (2 * g + 1) + k + 0) % 2 ^ 64 = (s (prev n g) + b (2 * g + 0) + b (2 * g + 1) + 0) % 2 ^ 64 := by
  have s4 := tot_two a g
  have s5 := tot_two b g
  simp only [prev]
  split
  · subst g
    rw [show 2 * ((n + 1) / 2 - 1) + 2 = n by omega]
    have : ∀ f, Ord.tot f (2 * 0) = 0 := fun _ => rfl
    rw [this] at s4 s5; omega
  · rw [show 2 * (g - 1) + 2 = 2 * g by omega]; omega
include S
theorem leaf_len (l p) : (ch.leaf c l p).length = 64 := by
  rcases Ctx.leaf_cases (c := c) (ch := ch) l p with e | ⟨t, -, y, m, e⟩ <;> rw [e]
  · rfl
  rcases List.mem_append.1 m with m | m
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp [Mint.cm]
  · obtain ⟨f, u, v⟩ := List.mem_flatMap.1 m; rw [wd_len, (S.len f (List.mem_filter.1 u).1).1 y v]
theorem path_eq (l p) : ch.path c l p = side (tn 23 (ch.leaf c l)) p := congrArg (side · p) (funext₂ (tnS_eq fun d q h => (tn_shift d q q fun i u => by
  rw [Chain.leaf]
  rcases of_decide_eq_true h with h | ⟨h, v⟩
  · rw [decide_eq_false (show ¬ (q * 2 ^ d + i) / 2 ^ 15 < l by omega)]; cases (ch.born c _)[(q * 2 ^ d + i) % 2 ^ 15]? <;> rfl
  · have : (q * 2 ^ d + i) / 2 ^ 15 = q * 2 ^ d / 2 ^ 15 ∧ q * 2 ^ d % 2 ^ 15 ≤ (q * 2 ^ d + i) % 2 ^ 15 := by clear v; interval_cases d <;> omega
    rw [this.1, List.getElem?_eq_none (v.trans this.2)]; rfl).trans (tn_emp d q)))
theorem gap_ok {f y r} (u : name y ∉ ch.file c f) (t : Tops c ch f r ∧ (ch.file c f).length / 3 / 2 ^ 19 < ntops r) : let a := ch.gap c f (name y)
    (∀ t < 4, (a.k t).length = 32) ∧ a.t < 3 ∧ (a.x < 342 ∧ a.x < ntops r) ∧ (val (a.k a.t) < val (name y) ∧ val (name y) < val (a.k (a.t + 1))) ∧
    (∀ t < 19, (a.p t).2.length = 64) ∧ climb 25 a.p (H (frame 24 0 a.leaf)) 19 = topAt r a.x := by
  have l : ∀ x ∈ ch.file c f, x.length = 32 := fun x m => by
    obtain ⟨g, a, b⟩ := List.mem_flatMap.1 m
    exact (S.len g (List.mem_filter.1 a).1).2 x (List.mem_of_mem_drop (List.mem_of_mem_take b))
  have k : ∀ j, val (ch.key c f j) = (0 :: ((ch.file c f).map val).mergeSort).getD j (2 ^ 256 - 1) := fun j => (ExecLedger.val_le _ _).trans (Nat.mod_eq_of_lt (by
    rw [List.getD_eq_getElem?_getD]
    cases e : (0 :: ((ch.file c f).map val).mergeSort)[j]?
    · decide
    rcases List.mem_cons.1 (List.mem_of_getElem? e) with rfl | m
    · decide
    · obtain ⟨x, a, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 m); exact l x a ▸ ExecLedger.val_lt x))
  obtain ⟨a, b⟩ := gap_ex (name_in y).2 ((ch.file c f).map val).mergeSort 0 (name_in y).1 fun m => by
    obtain ⟨x, a, e⟩ := List.mem_map.1 (List.mem_mergeSort.1 m); exact u (val_inj ((l x a).trans (name_len y).symm) e ▸ a)
  have := S.file f
  simp only [Chain.gap, Gap.leaf, funext₂ (tnS_eq (z := fun _ q => (ch.file c f).length < q) fun d q h => pad_eq f d q (of_decide_eq_true h)), k, ← Nat.add_assoc,
    Nat.div_add_mod]
  rw [List.length_mergeSort, List.length_map] at a
  generalize List.length (List.takeWhile _ _) = j at *
  exact ⟨fun _ _ => le_len _ _, by omega, by omega, b, fun _ _ => tn_len (fun _ => H_len _) _ _, (climb_side 25 (H ∘ ch.flc c f) (j / 3) 19).trans (t.1 _ (by omega)).symm⟩
include G
theorem inp_ok (sd i) : let u := Ord.inp c ⟨w, sd⟩ ch i; let bl := w.ins[i]?.elim w.a.bl (·.2); let y := u.o.cm c; let s := ch.seek c w.l y
    (u.o.Fits ∧ bl.length = 32 ∧ u.o.ak = H (two 3 0 bl (H w.a.po))) ∧ u.o.v = w.ins[i]?.elim 0 (·.1.v) ∧ (u.real = false → u.b = c.ix w.l ∧ u.o.v = 0 ∧ u.s.length = 32) ∧
    (u.real = true → (u.b < 1023 ∧ ∀ f < 1024, u.o.nf c f ∉ ch.file c f) ∧
      climb 23 (ch.path c w.l (s * 2 ^ 15 + (ch.born c s).idxOf y)) (wd y u.b) 40 = tn 23 (ch.leaf c w.l) 40 0) := by
  obtain ⟨⟨fa, -⟩, ⟨-, hi⟩, -, -, h1, -, h3, h4, -⟩ := G
  simp only [Ord.inp]
  cases e : w.ins[i]? with
  | none => exact ⟨⟨⟨H_len _, rfl, rfl, rfl, Nat.two_pow_pos _, Nat.two_pow_pos _⟩, fa.2.2.1, rfl⟩, rfl, fun _ => ⟨rfl, rfl, le_len _ _⟩, nofun⟩
  | some x =>
    obtain ⟨a1, a2, a3, ⟨u, a4, a5⟩, a6⟩ := hi x (List.mem_of_getElem? e)
    obtain ⟨s, k⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨u, List.mem_range.2 (by omega), decide_eq_true a5⟩ :
      ((List.range w.l).find? (x.1.cm c ∈ ch.born c ·)).isSome)
    have b1 := List.mem_range.1 (List.mem_of_find?_eq_some k)
    have b2 := List.idxOf_lt_length_of_mem (show x.1.cm c ∈ ch.born c s by simpa using List.find?_some k)
    have b3 := S.born s (by omega)
    simp only [Chain.seek, k, Option.getD_some]
    refine ⟨⟨a1, a2, by rw [a3, Acct.akc, Acct.po, node_bl]; rfl⟩, rfl, nofun, fun _ => ⟨⟨(era_mono (by omega)).trans_lt h4, a6⟩, ?_⟩⟩
    generalize hj : List.idxOf (x.1.cm c) _ = j at *
    rw [path_eq S, ← show ch.leaf c w.l (s * 2 ^ 15 + j) = wd (x.1.cm c) (c.era s) by
      rw [Chain.leaf, show (s * 2 ^ 15 + j) / 2 ^ 15 = s by omega, show (s * 2 ^ 15 + j) % 2 ^ 15 = j by omega, List.getElem?_eq_getElem b2]
      subst hj; simp [show s < w.l by omega, Option.filter], climb_side, show (s * 2 ^ 15 + j) / 2 ^ 40 = 0 by omega]
theorem sums (sd) {g} : let O : Ord := ⟨w, sd⟩; g < O.C → (∀ i, (O.out i).1.length = 64) ∧ (O.out (2 * g + 0)).2 + O.cost g < 2 ^ 51 ∧ (O.out (2 * g + 1)).2 < 2 ^ 51 ∧
    (O.sm c ch g + (O.out (2 * g + 0)).2 + (O.out (2 * g + 1)).2 + O.cost g + 0) % 2 ^ 64 =
      (O.sm c ch (prev O.n g) + (O.inp c ch (2 * g + 0)).o.v + (O.inp c ch (2 * g + 1)).o.v + 0) % 2 ^ 64 := by
  intro O hg
  have V := fun i => (inp_ok G S sd i).2.1
  obtain ⟨-, -, ⟨o1, o2, -, -, v1, v2, -⟩, ⟨n0, n1, n2, -⟩, -⟩ := G
  have ol : ∀ i, (O.out i).1.length = 64 ∧ (O.out i).2 = ((w.own, w.rest) :: w.outs)[i]?.elim 0 (·.2) := fun i => by
    rw [Ord.out, List.getD_eq_getElem?_getD]
    cases e : ((w.own, w.rest) :: w.outs)[i]?
    exacts [⟨o1, rfl⟩, ⟨(List.forall_mem_cons (p := fun o : Str × ℕ => o.1.length = 64)).2 ⟨o1, o2⟩ _ (List.mem_of_getElem? e), rfl⟩]
  have so : ∀ m, Ord.tot (O.out · |>.2) m = ((((w.own, w.rest) :: w.outs).take m).map (·.2)).sum := fun m => by rw [funext fun i => (ol i).2, tot_take]
  have s1 : Ord.tot (O.out · |>.2) (2 * g + 2) ≤ w.rest + (w.outs.map (·.2)).sum := (so _).trans_le (((List.take_sublist _ _).map _).sum_le_sum (by simp))
  have s2 : Ord.tot (O.out · |>.2) w.parts.length = w.rest + (w.outs.map (·.2)).sum := (so _).trans (by rw [List.take_of_length_le n2]; rfl)
  have s3 : Ord.tot (O.inp c ch · |>.o.v) w.parts.length = (w.ins.map (·.1.v)).sum := by rw [funext V, tot_take, List.take_of_length_le n1]
  rw [Wish.rest] at s1 s2
  refine ⟨fun i => (ol i).1, bal_gen (a := (O.out · |>.2)) (b := (O.inp c ch · |>.o.v)) (fee := w.fee) n0 hg ?_ ?_⟩
  · generalize Ord.tot _ _ = u at s1; omega
  · exact s3.trans (Eq.trans (by omega) (congrArg (· + w.fee) s2.symm))
omit S in
theorem key_ok (sd g) : let k := Ord.key ⟨w, sd⟩ g; w.seats.getD g 0 < 16 ∧ (k.1 = vk (z.getD g (w.fr g 5)) ∧ k.2.length = 64) ∧
    (g < w.a.t → w.a.pl (w.seats.getD g 0) = .key k.1 k.2) := by
  obtain ⟨⟨fa, -, l1, l2, -, ky⟩, -⟩ := G
  by_cases u : g < w.a.t
  · obtain ⟨a, r, b⟩ := ky (w.seats[g], z[g]) (List.mem_iff_getElem.2 ⟨g, by simp; omega, List.getElem_zip⟩)
    simp only [Ord.key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l1 ▸ u), List.getElem?_eq_getElem (l2 ▸ u), Option.map_some, Option.getD_some] at b ⊢
    rw [b]
    exact ⟨a, ⟨rfl, ((fa.2.2.2 _ a).2 _ _ b).2⟩, fun _ => rfl⟩
  · simp [Ord.key, u, List.getElem?_eq_none (l1.trans_le (not_lt.1 u)), List.getElem?_eq_none (l2.trans_le (not_lt.1 u))]
include n
theorem names_free (p : ¬ Pair nmf (w.Lists c ch)) : ∀ d < 2, let f := c.ix w.l + d; ((w.ord c ch).names c ch f).Nodup ∧ ∀ y ∈ (w.ord c ch).names c ch f, y ∉ ch.file c f := by
  obtain ⟨-, ⟨ni, hi⟩, -, ⟨-, n1, -, -, n4, -⟩, -, -, -, -, h5⟩ := G
  have no := no_of p
  have nt : ∀ o ∈ w.ins.map (·.1), ∀ f < 1024, ∀ s ∈ [o.nkc c, o.pkc c, o.owc c, o.call c, o.yc c f, two 12 0 (H (o.yc c f)) []], w.Lists c ch s :=
    fun o m f l s u => .inl (.note m l u)
  have hs : ∀ o ∈ w.ins.map (·.1), ExecLedger.Has c (w.Lists c ch) o := fun o m => ⟨by obtain ⟨x, a, rfl⟩ := List.mem_map.1 m; exact (hi x a).1,
    fun s u => nt o m 0 (by decide) s (List.mem_of_mem_take (i := 4) u)⟩
  have f0 := S.file (c.ix w.l); have f1 := S.file (c.ix w.l + 1)
  have di : ∀ f ∈ [c.ix w.l, c.ix w.l + 1], Set.InjOn (dname c w.salt · f) (Finset.range ((ch.file c (c.ix w.l)).length + (ch.file c (c.ix w.l + 1)).length + 2 * w.parts.length)) := fun f l i a j b e => by
    have a := (Finset.mem_range.1 a).le
    have b := (Finset.mem_range.1 b).le
    have := no.full (.inr ⟨i, a, f, l, .head _⟩) (.inr ⟨j, b, f, l, .head _⟩) (no.name (.inr ⟨i, a, f, l, .tail _ (.head _)⟩) (.inr ⟨j, b, f, l, .tail _ (.head _)⟩) (by simp) e)
    rw [List.mem_pair] at l
    have := congrArg val (List.append_cancel_right ((two_inj (by omega) (by omega) this).2 (by simp) rfl).1)
    rw [ExecLedger.val_le, ExecLedger.val_le] at this; omega
  have lo : ∀ {p n j k}, least p n j = k → (∃ i < j + n, j ≤ i ∧ p i) → p k := fun e h => e ▸ least_ok _ _ h
  have k : ∀ m ≤ w.parts.length - w.ins.length, (w.seeds c ch m).length = m ∧ ∀ d < 2, let f := c.ix w.l + d; let L := w.ins.map (·.1.nf c f) ++ (w.seeds c ch m).map (dname c w.salt · f)
      L.Nodup ∧ ∀ y ∈ L, y ∉ ch.file c f := fun m => by
    induction m with
    | zero =>
      refine fun _ => ⟨rfl, fun d u => ?_⟩
      have l : c.ix w.l + d < 1024 := by omega
      simp only [Wish.seeds, List.map_nil, List.append_nil]
      refine ⟨?_, List.forall_mem_map.2 fun x m => (hi x m).2.2.2.2 _ l⟩
      rw [show w.ins.map (·.1.nf c (c.ix w.l + d)) = (w.ins.map (·.1)).map (·.nf c (c.ix w.l + d)) by rw [List.map_map]; rfl]
      exact ni.map_on fun o a o' b e => note_eq (fun _ x _ y e => no.c32 x y (by simpa [List.take_take] using congrArg (List.take 32) e)) (hs o a) (hs o' b)
        (yc_inj (by omega) (by omega) (no.full (nt o a _ l _ (by simp)) (nt o' b _ l _ (by simp)) (no.name (nt o a _ l _ (by simp)) (nt o' b _ l _ (by simp)) (by simp) e)))
    | succ m ih =>
      intro u
      obtain ⟨a, b⟩ := ih (by omega)
      rw [Wish.seeds]
      generalize w.seeds c ch m = l at *
      generalize ej : least _ _ _ = j
      have : ∀ d < 2, dname c w.salt j (c.ix w.l + d) ∉ ch.file c (c.ix w.l + d) ++ (w.ins.map (·.1.nf c (c.ix w.l + d)) ++ l.map (dname c w.salt · (c.ix w.l + d))) := by
        obtain ⟨i, x⟩ := avoid (di _ (.head _)) (di _ (.tail _ (.head _))) (a := ch.file c (c.ix w.l) ++ (w.ins.map (·.1.nf c (c.ix w.l)) ++ l.map (dname c w.salt · (c.ix w.l))))
          (b := ch.file c (c.ix w.l + 1) ++ (w.ins.map (·.1.nf c (c.ix w.l + 1)) ++ l.map (dname c w.salt · (c.ix w.l + 1)))) (by simp only [List.length_append, List.length_map]; omega)
        exact And.elim two01 (of_decide_eq_true (lo ej ⟨i, by omega, i.zero_le, decide_eq_true x.2⟩))
      refine ⟨by simp [a], fun d v => ?_⟩
      have q := List.mem_append.not.1 (this d v)
      simp only [List.map_append, ← List.append_assoc]
      exact ⟨(List.nodup_concat _ _).2 ⟨fun x => q (.inr x), (b d v).1⟩ |> (List.concat_eq_append ▸ ·), List.forall_mem_append.2 ⟨(b d v).2,
        List.forall_mem_singleton.2 fun x => q (.inl x)⟩⟩
  intro d u f
  obtain ⟨a, b⟩ := k (w.parts.length - w.ins.length) (by omega)
  rw [show (w.ord c ch).names c ch f = w.ins.map (·.1.nf c f) ++ (w.seeds c ch (w.parts.length - w.ins.length)).map (dname c w.salt · f) from
    List.ext_getElem (by simp [Ord.names, Ord.n, Wish.ord, a]; omega) fun i x y => ?_]
  · exact b d u
  simp only [Ord.names, List.getElem_map, List.getElem_range, Ord.inp, Wish.ord, List.getElem_append, List.length_map]
  by_cases l : i < w.ins.length
  · simp only [List.getElem?_eq_getElem l, dif_pos l]; rfl
  · simp only [List.getElem?_eq_none (not_lt.1 l), dif_neg l]
    rw [List.getD_eq_getElem]; rfl
theorem rel_any (net hm sd zd y) {F : FS} (t : ∀ f, f < c.ix w.l → Tops c ch f (F.recs.getD f []) ∧ (ch.file c f).length / 3 / 2 ^ 19 < ntops (F.recs.getD f [])) :
    let O : Ord := ⟨w, sd⟩; ∀ g < O.C, let x := ((O.form c ch).kern c (O.R c ch) w.parts (tn 23 (ch.leaf c w.l) 40 0) zd).st c net F y g
    RelFull c hm x (O.po c ch hm g) (O.wit c ch g) (O.seat c ch g) (O.more c ch g) ∧ (Tie (fun _ => True) x (portsOf (O.po c ch hm g)) ∧ O.po c ch hm g < 2 ^ 14464) ∧
      (O.seat c ch g).Y = vk (z.getD g (w.fr g 5)) := by
  intro O g hg x
  have I := fun j => inp_ok G S sd (2 * g + j)
  have kk := key_ok G sd
  obtain ⟨ol, s1, s2, bal⟩ := sums G S sd hg
  obtain ⟨⟨fa, t0, l1, -, nd, -⟩, -, -, ⟨n0, -, -, n3, -⟩, h1, -, h3, -, h5⟩ := G
  have gn : g < (w.parts.length + 1) / 2 := hg
  have pl := prev_lt gn
  obtain ⟨⟨x1, x2, x3⟩, ⟨x4, x5⟩, x6⟩ := shape (O := O) (x := x) n0 hg rfl
  have p1 : x.p = 1 ↔ c.pb w.l := Bool.toNat_eq_one
  obtain ⟨d0, d1, d2, ⟨b1, b2⟩, d3, d4, d5, d6, d7⟩ := po_two (P := O.po c ch hm g) rfl ⟨(w.fr g 3).2, by unfold lk; exact (ApprovalWords.flat_get _ (fun _ => bytes_len _) 7).1⟩
  generalize O.po c ch hm g = P at *
  have y0 : ∀ j < 2, (portsOf P).y0 j = H ((O.inp c ch (2 * g + j)).yc c (c.ix w.l)) := two01 d0.1 d0.2
  have y1 : x.p = 1 → ∀ j < 2, (portsOf P).y1 j = H ((O.inp c ch (2 * g + j)).yc c (c.ix w.l + 1)) := fun p => two01 (d1 p).1 (d1 p).2
  have B : ∀ g, two 13 (O.n + 4096 * g) (O.fr g 0 ++ le 8 (O.sm c ch g) ++ (le 2 (O.acc (g + 1)) ++ le 2 (O.rem g) ++ zero 20)) (H (O.plan c ch g).D3) = (O.plan c ch g).B :=
    fun g => by simp [Plan.B, two, Ord.plan, (O.fr g 0).2, (by decide : zero 0 = [])]
  have ac : ∀ k, O.acc k < 2 ^ 16 := fun k => by
    induction k with
    | zero => exact Nat.two_pow_pos _
    | succ k ih => exact Nat.xor_lt_two_pow (by split; exacts [Nat.pow_lt_pow_right one_lt_two (kk k).1, by decide]) ih
  have tm : 2 ^ w.a.t ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos fa.1
  have rm : ∀ k, O.rem k < 2 ^ 16 := fun k => (Nat.div_le_self _ _).trans_lt (by show 2 ^ w.a.t - 1 < _; omega)
  have r0 : ∀ k, w.a.t ≤ k → (2 ^ w.a.t - 1) / 2 ^ k = 0 := fun k u => Nat.div_eq_of_lt (by have := Nat.pow_le_pow_right two_pos u; have := Nat.two_pow_pos k; omega)
  have pv : g ≠ 0 → prev O.n g + 1 = g := fun u => by rw [prev, if_neg u]; omega
  have ab := acc_bit (O := O) l1 nd
  have cp : O.cap g ≤ (O.out (2 * g + 0)).2 + O.cost g := (Nat.add_comm ..).trans_le (Nat.add_le_add_right (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) _)
  have lx : O.lmax g < 2 ^ 56 := show w.l + _ < _ by omega
  have su := seat_up fa (kk g).1
  have s6 := su 4 le_rfl
  rw [show w.seats.getD g 0 / 2 ^ 4 = 0 by have := (kk g).1; omega] at s6
  have lf : g < w.a.t → w.a.node 0 (w.seats.getD g 0) = H (two 2 0 (H (vkc (O.key g).1)) (O.key g).2) := fun u => by rw [Acct.node, (kk g).2.2 u]; rfl
  have yl : (O.key g).1.length = 48 := (kk g).2.1.1 ▸ vk_len _
  have pt : ∀ p t, (ch.path c w.l p t).2.length = 64 := fun p t => by rw [path_eq S]; exact tn_len (leaf_len S _) _ _
  have gp := fun j r f (a : (O.inp c ch (2 * g + j)).b ≤ f) (b : f < c.ix w.l) => gap_ok S (((I j).2.2.2 r).1.2 f (by omega)) (t f b)
  have on : g < w.a.t → (O.acc g).testBit (w.seats.getD g 0) = false := fun u => by
    have := ab (w.seats.getD g 0) (g + 1)
    rw [Ord.acc, if_pos u, Nat.testBit_xor, Nat.testBit_two_pow_self, decide_eq_true (List.mem_take_iff_getElem.2 ⟨g, by show g < min _ w.seats.length; omega,
      (List.getD_eq_getElem _ _ _).symm⟩)] at this
    simpa using this
  refine ⟨⟨⟨⟨fun j _ r => ⟨(I j).1.1, fun _ _ => trivial, ((I j).2.2.2 r).1.1.trans (by decide), (congrArg _ ((I j).2.2.2 r).2).mp (climbs (by simp) _ fun _ _ => pt _ _).2,
      fun f a b => have q := gp j r f a b; ⟨_, q.1, ⟨_, q.2.1, q.2.2.2.1⟩, trivial, _, .inl ⟨_, q.2.2.1.2, q.2.2.2.2.2⟩, (climbs (H_len _) _ q.2.2.2.2.1).2⟩⟩,
      fun j _ r => ((I j).2.2.1 r).2, fun j m => ⟨trivial, y0 j m⟩, fun p j m => ⟨trivial, y1 p j m⟩,
      fun j m => ⟨ol _, two01 (P := fun j => (O.out (2 * g + j)).2 < 2 ^ 51) ((Nat.le_add_right _ _).trans_lt s1) s2 j m, trivial, (x6 j m).1⟩, by rw [x1, x2, x3]; exact bal,
      ⟨by simp [Ord.wit, (O.fr _ 0).2], Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩, fun _ _ => trivial, b1.trans (congrArg H (B g).symm),
      b2.trans (congrArg H (B _).symm)⟩, fun j _ _ => ⟨(I j).1.2.1, trivial, (I j).1.2.2⟩, ⟨trivial, ?_⟩,
      ⟨rfl, Nat.le_add_right .., Nat.le_add_right .., (cp.trans_lt s1).trans (by decide), lx.trans (by decide)⟩, ⟨⟨rfl, rfl⟩, ac _, rm _, ac _, rm _, (by omega : 2 ^ w.a.t - 1 < _)⟩, ⟨H_len _, trivial, rfl⟩,
      ⟨s6.1, fa.2.1, trivial, rfl⟩, fun u : g = 0 => r0 _ (by rw [prev, if_pos u]; show _ ≤ (w.parts.length + 1) / 2 - 1 + 1; omega), fun (u : g ≠ 0) i => ?_, ?_,
      fun u => have u : g < w.a.t := of_decide_eq_true u; ⟨u.trans_le (le_max_left _ _), (kk g).1, fun v => (congrArg (O.acc · |>.testBit _) (pv v)).trans (on u),
        ?_, ⟨yl, (kk g).2.1.2, trivial, trivial⟩, (congrArg (ClimbsAt _ _ · _ _) (lf u)).mp s6.2.2.2, (O.fr g 1).2, trivial⟩⟩,
    fun j _ => ⟨(I j).1.1, (I j).1.2.1, (I j).1.2.2, fun r => ((I j).2.2.1 r).1, fun _ _ => pt _ _, fun r => ((I j).2.2.2 r).2⟩,
    fun j _ r f a b => have q := gp j r f a b; ⟨q.1, q.2.1, q.2.2.1.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.trans (if_pos q.2.2.1.2).symm⟩,
    fun p => d2 (by rw [show O.l = w.l from rfl, Bool.eq_false_iff.2 (mt p1.2 p)]; rfl),
    ⟨cp, s1, lx, ?_, ?_,
      fun u => List.getD_eq_default _ _ (l1.trans_le (not_lt.1 (of_decide_eq_false u)))⟩, ⟨by simpa [Ord.seat, Ord.more, yl, fun j => (O.fr g j).2] using (kk g).2.1.2, fun t m => (su t m.le).2.1 m⟩,
    fun u => (congrArg (upAt _ _ · _) (lf (of_decide_eq_true u)).symm).trans s6.2.2.1, d3, d4, d5, fun n m => ?_⟩,
    ⟨⟨fun j m => ⟨trivial, (x6 j m).2.1.trans (congrArg _ (y0 j m).symm)⟩, fun p j m => ⟨trivial, ((x6 j m).2.2 (p1.1 p)).trans (congrArg _ (y1 p j m).symm)⟩, ⟨trivial, x4.trans (congrArg _ b1.symm)⟩, trivial, x5.trans (congrArg _ b2.symm)⟩, d7⟩, (kk g).2.1.1⟩
  · show H (two 15 0 (if g = 0 then _ else _) _) = H (two 15 0 (if g = 0 then (O.out (2 * g + 0)).1 else _) _)
    split; exacts [by subst g; rfl, rfl]
  · show (O.acc (prev O.n g + 1)).testBit i = true → (O.acc (g + 1)).testBit i = true
    rw [pv u, ab, ab]
    exact fun v => decide_eq_true (List.take_subset_take_left _ g.le_succ (of_decide_eq_true v))
  · show (2 ^ w.a.t - 1) / 2 ^ (g + 1) = (if g = 0 then 2 ^ w.a.t - 1 else (2 ^ w.a.t - 1) / 2 ^ (prev O.n g + 1)) / if decide (g < w.a.t) then 2 else 1
    split
    · subst g; simp [t0]
    rw [pv ‹_›]
    split
    exacts [by rw [Nat.div_div_eq_div_mul, pow_succ], by have := not_lt.1 (mt decide_eq_true ‹_›); rw [r0 g this, r0 _ (this.trans g.le_succ)]]
  · show (O.acc (g + 1)).testBit (w.seats.getD g 0) = true
    rw [Ord.acc, if_pos u, Nat.testBit_xor, on u, Nat.testBit_two_pow_self]; rfl
  · show (2 ^ w.a.t - 1) % 2 = 1
    obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero t0.ne'
    have := Nat.two_pow_pos k
    rw [e, pow_succ]; omega
  · show (if g < w.a.t then _ else _) ^^^ O.acc g = (if decide (g < w.a.t) then _ else _) ^^^ if g = 0 then 0 else O.acc (prev O.n g + 1)
    refine congrArg₂ _ (if_congr decide_eq_true_iff.symm rfl rfl) ?_
    split; exacts [by subst g; rfl, by rw [pv ‹_›]]
  · rw [d6 n m, Nat.testBit_xor]
    refine congrArg (· ^^ _) (b2_inj ?_)
    exact (congrArg (tb · n) (fldB_eq ..)).trans ((tb_fld m).trans (by rw [zero_add]; rfl))
end ByteValidator.LedgerBytes
#print axioms ByteValidator.LedgerBytes.rel_any
#print axioms ByteValidator.LedgerBytes.names_free
