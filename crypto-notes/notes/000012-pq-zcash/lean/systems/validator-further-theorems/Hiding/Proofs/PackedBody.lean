import Hiding.Proofs.PathClimbs
import Hiding.Proofs.ShownRows
/-! A body packed from what is shown passes Check. -/
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator.Mk
open SealProver Tables
attribute [local irreducible] H frame two le zero tn shown segs sized GP.alg GP.hints Tables.gw Tables.okW places name
theorem strata (a) : (places a).map (· / 2 ^ 10) = opnL fun k => w32n a (40 + k) := by
  rw [places_eq, List.map_map, List.map_congr_left (g := Prod.fst) fun z _ => by have := (w32n a z.2).2; simp only [Function.comp]; omega, List.zipIdx_map_fst]
theorem sh_congr {b b' : GP} {x} (e : b'.c1d x = b.c1d x) (m : ∀ j < 6, b'.m (j + 1) = b.m (j + 1)) {i} (l : i < 7) (s : b'.no i = b.no i ∧ ∀ h < 3, b'.sib i h = b.sib i h) :
    ∀ h ≤ 3, b'.sh x i h = b.sh x i h
  | 0, _ => by
    clear s; simp only [GP.sh]
    induction i with
    | zero => rw [GP.c, GP.c, e]
    | succ i ih => rw [GP.c, GP.c, ih (by omega), GP.ms, GP.ms, m i (by omega)]
  | h + 1, u => by rw [GP.sh, GP.sh, sh_congr e m l s h (by omega), s.1, s.2 h u]
theorem sl_le (po) {o n} (h : o + n ≤ 1696) : sl (le 1696 po) o n = le n (po / 2 ^ (8 * o)) := by
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le h
  rw [e, add_assoc, le_add, le_add, sl, List.drop_left' (le_len ..), List.take_left' (le_len ..), pow_mul]; rfl
theorem testG_pack {T : Tables} (k : T.Ok) (N : T.NPW = 113) {x co po bt} {b : GP} {lv : ℕ → Str} {a : Ans} (f : x.Fits) (lc : co.length = T.nco) (P : Plain T (co.take T.n6))
    (hp : placesOf 40 (co.drop T.n6) = places a) (F : Fit k x po (co.take T.n6) bt) (lt : po < 2 ^ 14464) (y1 : x.p ≠ 1 → po / 2 ^ 1024 % 2 ^ 1024 = 0)
    (tie : Tie (fun _ => True) x (portsOf po)) (h1 : b.key.length = 32 ∧ b.po = le 1696 po ∧ b.pc = le 112 (po / 2 ^ 13568)) (hm : ∀ j < 6, b.m (j + 1) = (shown T x bt).2 co (j + 1))
    (hs : ∀ i < 7, (∀ h < 3, (b.sib i h).length = 64) ∧ b.no i < 2 ^ 32 ∧ sl x.stub (60 * i) 60 = (H (b.sh x i 3)).take 60)
    (hc : ∀ q < 40, (∃ s : Str, s.length = 32 ∧ b.o.col q = s ++ (shown T x bt).1 (places a)[q]!) ∧ lv (places a)[q]! = H (frame 28 0 (b.o.col q)) ∧
      ∀ l < 10, b.o.path q l = tn 29 lv l ((places a)[q]! / 2 ^ l ^^^ 1)) (hl : ∀ p < 2 ^ 16, (lv p).length = 64) (ht : ∀ t < 64, b.o.top t = tn 29 lv 10 t) :
    let s := (List.range 624).flatMap (b.seg T fun k => b.o.top (shutT 10 (places a)).toArray[k]!); testG T x co s ∧ le 1808 po <+: s.drop 32 := by
  intro s
  have pe : le 1808 po = b.po ++ b.pc := by rw [h1.2.1, h1.2.2, show 13568 = 8 * 1696 from rfl, pow_mul]; exact le_add 1696 112 po
  refine ⟨?_, pe ▸ ⟨_, ((congrArg (List.drop 32 <| List.flatMap _ ·) (List.range_add (n := 3) (m := 621))).trans ((congrArg _ List.flatMap_append).trans
    ((congrArg _ (List.append_assoc b.key (b.po ++ (b.pc ++ [])) _)).trans ((List.drop_left' h1.1).trans (by rw [List.append_nil]))))).symm⟩⟩
  have pz : poOf (b.c x 0) (b.o.rt b.pc) = po ∧ 1760 ≤ (b.c x 0).length := by
    obtain ⟨t1, e1⟩ := frame_app 30 (2 ^ 32) (b.c1d x)
    obtain ⟨t2, e2⟩ := frame_app 31 LaidStrings.tRt (b.pc ++ (List.range 64).flatMap b.o.top)
    have nx : x.nx.length = 32 := congrArg (·[7]!) f.2.1
    have lp : b.po.length = 1696 := h1.2.1 ▸ le_len ..
    rw [GP.c, e1, Opn.rt, e2, GP.c1d, poOf, sl, sl, ← List.append_assoc, List.append_assoc, List.drop_left' (by simp [nx, h1.1]), List.append_assoc, List.take_left' lp, List.drop_zero,
      List.append_assoc, List.take_left' (h1.2.2 ▸ le_len ..), ← pe, val_le, show 256 ^ 1808 = 2 ^ 14464 from (pow_mul 2 8 1808).symm, Nat.mod_eq_of_lt lt]
    exact ⟨rfl, by clear lt y1 pe; simp only [List.length_append, nx, h1.1, lp]; omega⟩
  have ti : b.tie x := by
    have e := fun t (l : 64 * t + 64 ≤ 1696) => congrArg name (h1.2.1 ▸ sl_le po l : sl b.po _ _ = _).symm
    refine decide_eq_true ⟨⟨(tie.n0 0 (by decide)).2.trans (e 0 (by decide)), (tie.n0 1 (by decide)).2.trans (e 1 (by decide)), tie.a.2.trans (e 4 (by decide)), tie.a'.2.trans (e 5 (by decide))⟩, ?_⟩
    split
    · exact ⟨(tie.n1 ‹_› 0 (by decide)).2.trans (e 2 (by decide)), (tie.n1 ‹_› 1 (by decide)).2.trans (e 3 (by decide))⟩
    · rw [h1.2.1, sl_le po (by decide)]; exact val_inj (by simp) ((val_le ..).trans ((y1 ‹_›).trans (val_zero _).symm))
  have l1 : b.po.length = 1696 ∧ b.pc.length = 112 := ⟨h1.2.1 ▸ le_len .., h1.2.2 ▸ le_len ..⟩
  replace h1 := h1.1
  clear lt y1 pe tie
  have n40 := places_len a
  have nd : ((places a).map (· / 2 ^ 10)).Nodup := strata a ▸ opnL_nodup _
  have sn := shut_len nd fun p m => by have := places_lt a p m; omega
  have ok := P.okW (i := ⟨x, co, []⟩) (a := a) fun q => by rw [Item.pl, hp]; simp
  have pq : ∀ q : ℕ, (Item.pl T ⟨x, co, []⟩)[q]! = (places a)[q]! := fun q => by rw [Item.pl, hp]; simp
  have lm := fun j l => (congrArg List.length (hm j l)).trans (shown_len co l)
  have cl : ∀ q < 40, (b.o.col q).length = 32 + 2 * T.ns := fun q l => by obtain ⟨u, v, e⟩ := (hc q l).1; rw [e, List.length_append, v, (shown_col F.1 _).1]
  have sg : ∀ q < 40, ∀ r < 14, ∀ rs, b.seg T rs (40 + 14 * q + r) = [(b.o.col q).take 16, (b.o.col q).drop 32, zero (GP.wid T (40 + 14 * q + r)), sl (b.o.col q) 16 16].getD r (b.o.path q (r - 4)) ∧
      GP.wid T (40 + 14 * q + r) = [16, 2 * T.ns, 128 * T.NB - 16 - 2 * T.ns, 16].getD r 64 := fun q l r m rs => by
    simp (disch := omega) only [GP.seg, GP.wid, if_neg, if_pos, show (40 + 14 * q + r - 40) / 14 = q by omega, show (40 + 14 * q + r - 40) % 14 = r by omega, and_self]
  obtain ⟨sz, S⟩ := segs_flat (n := 624) (f := b.seg T fun k => b.o.top (shutT 10 (places a)).toArray[k]!) (w := GP.wid T) fun j l => by
    by_cases u : j < 12
    · have := lm 4 (by omega)
      interval_cases j
      exacts [h1, l1.1, l1.2, lm 0 (by omega), lm 1 (by omega), lm 2 (by omega), lm 3 (by omega), List.length_take_of_le (this.ge.trans' (by simp; omega)), zero_len _,
        List.length_drop.trans (by rw [this]; simp [GP.wid]; omega), lm 5 (by omega), zero_len _]
    by_cases v : 40 ≤ j ∧ j < 600
    · obtain ⟨q, r, m, n, rfl⟩ : ∃ q r, q < 40 ∧ r < 14 ∧ j = 40 + 14 * q + r := ⟨(j - 40) / 14, (j - 40) % 14, by omega⟩
      have := cl q m
      rw [(sg q m r n _).1, (sg q m r n zero).2]
      rcases r with _ | _ | _ | _ | r
      exacts [List.length_take_of_le (by omega), List.length_drop.trans (by simp [this]), zero_len _, sl_len (by omega), (congrArg _ ((hc q m).2.2 r (by omega))).trans (tn_len _ _ fun e =>
        hl _ (Nat.xor_lt_two_pow ((Nat.div_le_self ..).trans_lt (pq q ▸ ok.2 q m)) (by decide)))]
    · simp (disch := omega) only [GP.seg, GP.wid, if_neg]
      split_ifs <;> try omega
      exacts [le_len .., (hs _ (by omega)).1 _ (by omega), by rw [List.getElem!_toArray, ht _ (shut_lt (by omega))]; exact tn_len _ _ nofun]
  simp only [testG, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, hp, GP.hints_iff, GP.alg_iff _ _ _ _ (show T.NP3 ≤ 1024 by have := k.n; unfold NP3 m3; omega)]
  change ∀ j < 624, (segs 624 (GP.wid T) s)[j]! = _ at S
  generalize segs 624 (GP.wid T) s = A at sz S ⊢
  generalize hb : GP.of (places a) A = d
  have co' : ∀ q < 40, d.o.col q = b.o.col q := fun q l => by
    subst hb
    refine (congrArg₂ _ ((S _ (by omega)).trans (sg q l 0 (by omega) _).1) (congrArg₂ _ ((S _ (by omega)).trans (sg q l 3 (by omega) _).1) ((S _ (by omega)).trans (sg q l 1 (by omega) _).1))).trans ?_
    exact (congrArg _ ((congrArg _ (List.drop_drop (i := 16) (j := 16)).symm).trans (List.take_append_drop ..))).trans (List.take_append_drop ..)
  have tp : ∀ t < 64, d.o.top t = tn 29 lv 10 t := fun t l => by
    subst hb
    refine Opn.top_tn (fun q m => ⟨(hc q (n40 ▸ m)).2.1.trans (congrArg (H <| frame 28 0 ·) (co' q (n40 ▸ m)).symm), fun l u => (S _ (by omega)).trans ((sg q (n40 ▸ m) _ (by omega) _).1.trans ?_)⟩)
      (fun j u => (S _ (by omega)).trans ?_) l
    · rw [List.getD_eq_default _ _ (by exact Nat.le_add_right 4 l), Nat.add_sub_cancel_left, (hc q (n40 ▸ m)).2.2 l u]
    · simp (disch := omega) only [GP.seg, if_neg, Nat.add_sub_cancel_left, List.getElem!_toArray, ht _ (shut_lt u)]
  have e0 : d.key = b.key ∧ d.po = b.po ∧ d.pc = b.pc := hb ▸ ⟨S 0 (by omega), S 1 (by omega), S 2 (by omega)⟩
  have rt : d.o.rt d.pc = b.o.rt b.pc := by rw [Opn.rt, Opn.rt, e0.2.2, List.flatMap_congr fun t m => (tp t (List.mem_range.1 m)).trans (ht t (List.mem_range.1 m)).symm]
  have c1 : d.c1d x = b.c1d x := by rw [GP.c1d, GP.c1d, rt, e0.1, e0.2.1]
  have em : ∀ j < 6, d.m (j + 1) = b.m (j + 1) := fun j l => by
    subst hb; interval_cases j
    exacts [S 3 (by omega), S 4 (by omega), S 5 (by omega), S 6 (by omega), (congrArg₂ _ (S 7 (by omega)) (S 9 (by omega))).trans (List.take_append_drop ..), S 10 (by omega)]
  have md := madeM k N (i := ⟨x, co, []⟩) ⟨P.len, P.th, P.root⟩ ok F pz.2 pz.1 (s := x.nx) (congrArg (·[7]!) f.2.1) (m := d.ms x) fun j l => by rw [← hm j l, ← em j l]; exact frame_app ..
  refine ⟨⟨⟨sz, f, lc⟩, ok.1⟩, ⟨⟨⟨⟨⟨⟨S 8 (by omega), S 11 (by omega)⟩, fun q l => ⟨(S _ (by omega)).trans ((sg q l 2 (by omega) _).1.trans (congrArg _ (sg q l 2 (by omega) zero).2)), fun j u v => ?_⟩⟩,
    decide_eq_true ⟨fun t l => tp t l ▸ tn_len _ _ nofun, nd⟩⟩, fun i l => (hs i l).2.2.trans (congrArg (List.take 60 <| H ·) (sh_congr c1 em l ?_ 3 le_rfl).symm)⟩,
    by rwa [GP.tie, e0.2.1]⟩, by rw [rt, GP.c, c1]; exact md.1⟩, fun q l => ?_⟩
  · obtain ⟨z, y, e⟩ := (hc q l).1
    rw [co' q l, e, ← sl_drop, List.drop_left' y]; exact (shown_col F.1 _).2 j u v
  · subst hb
    refine ⟨(congrArg val (S _ (by omega))).trans ?_, fun h u => (S _ (by omega)).trans ?_⟩ <;> simp (disch := omega) only [GP.seg, if_neg, if_pos, Nat.add_sub_cancel_left]
    exacts [(val_le ..).trans (Nat.mod_eq_of_lt (hs i l).2.1), congrArg₂ _ (by omega) (by omega)]
  · obtain ⟨z, y, e⟩ := (hc q l).1
    obtain ⟨t, u⟩ := frame_app 28 0 (d.o.col q)
    rw [u, co' q l, e, ← pq]; exact md.2 q l z t y
end ByteValidator.Mk
#print axioms ByteValidator.Mk.testG_pack
