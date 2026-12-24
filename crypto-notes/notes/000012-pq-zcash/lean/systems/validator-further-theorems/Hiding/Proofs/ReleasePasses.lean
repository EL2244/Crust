import Hiding.Proofs.ReleaseLog
import Hiding.Proofs.PackedBody
import Hiding.Proofs.PathClimbs
import Hiding.Proofs.SameTree
/-! A release on set answers passes its checks. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator.ReleaseLog
open Mk
theorem rise (a) : (places a).Pairwise (· < ·) := by
  rw [places_eq, List.pairwise_map]
  have : ((opnL fun k => w32n a (40 + k)).zipIdx.map Prod.fst).Pairwise (· < ·) := by rw [List.zipIdx_map_fst]; exact List.pairwise_lt_range.filter _
  exact (List.pairwise_map.1 this).imp fun {u v} h => by have := (w32n a u.2).2; omega
theorem coins_flat {T : Tables} : ∀ (l : List Ans) i, (∀ z ∈ l.zipIdx i, (T.coin z.2 z.1).isSome) → T.coins i l = some ((l.zipIdx i).flatMap fun z => (T.coin z.2 z.1).getD [])
  | [], _, _ => rfl
  | a :: l, i, h => by
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (h (a, i) (.head _))
    rw [Tables.coins, e, coins_flat l _ fun z m => h z (.tail _ m), List.zipIdx_cons, List.flatMap_cons, e]; rfl
theorem sl7 {f : ℕ → Str} {n} (h : ∀ j, (f j).length = n) {i} (l : i < 7) : sl ((List.range 7).flatMap f) (n * i) n = f i :=
  List.append_nil (List.flatMap _ _) ▸ ApprovalWords.sl_flat h _ _ l
theorem c_eq {b b' : GP} {x u : Stmt} (e : b.c1d x = b'.c1d u) (m : b.ms x = b'.ms u) : ∀ i, b.c x i = b'.c u i
  | 0 => by rw [GP.c, GP.c, e]
  | i + 1 => by rw [GP.c, GP.c, c_eq e m i, m]
theorem tn_lt {f f' : ℕ → Str} : ∀ d s, (∀ p < 2 ^ d * (s + 1), f p = f' p) → tn 29 f d s = tn 29 f' d s
  | 0, s, h => h s (by omega)
  | d + 1, s, h => by
    rw [pow_succ, mul_assoc] at h
    rw [tn, tn, tn_lt d _ fun p l => h p (l.trans_le (Nat.mul_le_mul_left _ (by omega))), tn_lt d (2 * s + 1) h]
/-- The parts of group j in what is shown. -/
theorem parts {N M : ℕ} {G : List (Str × Bd)} {cs : List Str} {pl : List ℕ} (ds ns) (l : pl.length = 40 ∧ M = N + 47) (h : ∀ g ∈ G, g.2.2.2.2.length = N) {j} (u : j < G.length) :
    let Y := (ds :: ns :: G.flatMap fun g => g.1 :: (List.range 6).map (fun i => g.2.2.1 (cs.take (i + 1))) ++ g.2.2.2.2 ++ pl.map g.2.2.2.1).toArray; let o := 2 + M * j
    Y[o]! = G[j].1 ∧ (∀ i < 6, Y[o + (i + 1)]! = G[j].2.2.1 (cs.take (i + 1))) ∧ (∀ p < N, Y[o + 7 + p]! = G[j].2.2.2.2[p]!) ∧ ∀ q < 40, Y[o + (N + 7) + q]! = G[j].2.2.2.1 pl[q]! := by
  intro Y o
  have e : ∀ k < M, Y[o + k]! = _ := fun k v => (show Y[o + k]! = (List.flatMap _ G)[M * j + k]! by
    rw [List.getElem!_toArray, show o + k = M * j + k + 1 + 1 by omega]; rfl).trans (flat_at v G j u fun g m => by simp [h g m]; omega)
  have n := h _ (List.getElem_mem u)
  refine ⟨e 0 (by omega), fun i v => (e _ (by omega)).trans ?_, fun p v => ?_, fun q v => ?_⟩
  · simp [List.getElem?_append_left, v]
  · rw [Nat.add_assoc, e _ (by omega), Nat.add_comm]; simp [List.getElem?_append_left, List.getElem?_append_right, n, v]
  · rw [Nat.add_assoc, e _ (by omega), show N + 7 + q = q + N + 6 + 1 by omega]; simp [List.getElem?_append_right, n, l.1, v]
theorem sh_st (b : GP) {x u : Stmt} (e : u.nx = x.nx ∧ u.g = x.g) (i) : ∀ h, b.sh u i h = b.sh x i h
  | 0 => c_eq (by rw [GP.c1d, GP.c1d, e.1]) (by unfold GP.ms; rw [e.1]) i
  | h + 1 => by rw [GP.sh, GP.sh, sh_st b e i h, e.2]
theorem shown_st (T) (x : Stmt) (s w) : shown T ({x with stub := s} : Stmt).cut w = shown T x w := by unfold shown Mk.msg SealProver.msg Mk.Ph SealProver.Phi; rfl
attribute [local irreducible] H two frame sheaf tn List.range Array.range rdz places testG Tables.plain Tables.coin tbOf fill real le GP.seg shutT tab Fit Mk.msg SealProver.col in
theorem _root_.ByteValidator.passG {B} (b : Is B) (pk : ∀ f J y j, B.pack f J y j = (packQ (tbOf f J[j]!.1.br J[j]!.1.step) J y j).pg)
    (ck : ∀ f x s, B.check f x s = (checkQ (tbOf f x.br x.step) x s).pg) {n} (n0 : 0 < n) (c fl J L g y) (G : Guard B n c fl J)
    (r : (release B n c fl L J .done).Ran g y) (y0 : y ≠ []) : ∀ t ∈ ckG B fl J y, false ∉ (t.play (·.u.elim0) .done).run g := by
  refine List.forall_mem_cons.2 ⟨fun w => y0 (by simpa [Pg.play, Q.run] using w), List.forall_mem_map.2 fun ⟨z, j⟩ m => ?_⟩
  rw [release_eq, relT] at r
  simp only [if_neg (show ¬ n < 1 by omega)] at r
  have hd := (Formed.hd G.1).1
  obtain ⟨a, no, h1, h2, rfl, h4⟩ := ran_rounds _ L.ans (B.plain fl (hdX J)) _ (by simp only [rzOf, List.length_append, hd]; omega) y0 r
  clear r y0
  obtain ⟨jl, e⟩ := List.mem_zipIdx' m
  obtain ⟨⟨j8, tb⟩, ⟨nO, N, lt⟩, k, bl, wit⟩ := formed b G.1 _ m
  obtain ⟨y1, e1, -, f⟩ := G.1
  have x1 : hdX J = y1.x := by obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.1 e1; rfl
  obtain ⟨t, zg, ft, -, -, tie⟩ := f _ m
  simp only [Prod.mk.injEq, ← x1] at t zg
  have C7 : ∀ i ≤ 7, Cn L.ans (B.plain fl (hdX J)) i = (Cn L.ans (B.plain fl (hdX J)) 7).take i := fun i l =>
    (snoc_take _ (List.take_prefix_take_left l)).trans (by rw [List.length_take, List.length_finRange, Nat.min_eq_left l]; rfl)
  have pl6 : B.places (Cn L.ans (B.plain fl (hdX J)) 7)[6]! = places (a 6) := by rw [h2, b.places, ← placesS_eq]; simp [rdz]
  have bo : ∀ y i, ∃ (w : (ℕ → Str) × (List Str → Str)) (lv : ℕ → Str), (w = if n < 3 then coreB c fl y (L.sy i) else simB fl y.x y.po (Cn L.ans (B.plain fl (hdX J)) 7) (L.sy i)) ∧
      ((∀ p, (lv p).length = 64) ∧ ∀ p ∈ places (a 6), lv p = H (frame 28 0 ((L.salt i (.ofNat _ p)).1 ++ w.1 p))) ∧ bodyOf B n c fl L (hdX J) y i =
      ((hdX J).nx ++ le 1696 y.po ++ H (frame 31 LaidStrings.tRt (le 112 (y.po / 2 ^ 13568) ++ (List.range 64).flatMap (tn 29 lv 10))), w.2,
        fun p => (L.salt i (.ofNat _ p)).1 ++ w.1 p, (List.range 65536).map lv) := fun y i => by
    refine ⟨_, fun p => if n < 2 ∨ p ∈ places (a 6) then H (frame 28 0 _) else L.leaf i (.ofNat _ p), rfl, ⟨fun p => by dsimp only; split; exacts [H_len _, (L.leaf _ _).2], fun p u => if_pos (.inr u)⟩, ?_⟩
    rw [← pl6, bodyOf, b.core, b.sim, Array.toList_map, Array.toList_range, List.flatMap_congr fun s u => tn_lt 10 s fun p v => by
      have := List.mem_range.1 u
      rw [getElem!_pos _ p (by simp; omega), Array.getElem_map, Array.getElem_range]]
    rfl
  choose w lv hw hl hb using bo
  have gl : (GOf B n c fl J L).length = J.length := by simp [GOf]
  have gg : ∀ i (u : i < J.length) (v : i < (GOf B n c fl J L).length), (GOf B n c fl J L)[i] = ((L.key (.ofNat 8 i)).1, bodyOf B n c fl L (hdX J) J[i] (.ofNat 8 i)) := fun i u _ => by simp [GOf]
  simp only [hb] at gg
  generalize GOf B n c fl J L = Gs at *
  generalize hW : Wn _ _ _ _ = W at *
  have W0 : W 0 = wOf Gs := hW ▸ rfl
  have Ws : ∀ i < 6, W (i + 1) = ((W i).zip Gs).map fun z => H (two 30 ((i + 2) * 2 ^ 32) z.1 (H (msS (i + 1) (hdX J).nx (z.2.2.2.1 ((Cn L.ans (B.plain fl (hdX J)) 7).take (i + 1)))))) :=
    fun i l => by rw [← hW, Wn, C7 _ (by omega), rzOf]; simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (show i < 7 by omega), msS, Nat.add_assoc (6 * 2 ^ 40)]
  have pp : ∀ i < 7, (tbOf fl z.x.br z.x.step).plain ((Cn L.ans (B.plain fl (hdX J)) 7).take (i + 1)) := fun i l => by
    rw [← C7 _ l, ← tb]; exact (congrFun₃ b.plain ..).symm.trans (h1 i l).2
  have bt : ∃ v, Fit k z.x z.po (((tbOf fl z.x.br z.x.step).coS (Cn L.ans (B.plain fl (hdX J)) 7)).take (tbOf fl z.x.br z.x.step).n6) v ∧
      w z (.ofNat 8 j) = Mk.body (tbOf fl z.x.br z.x.step) z.x v := by
    rw [hw]; split
    exacts [⟨_, fit_real k bl (bits_off _ _) (wit (G.2 (by omega) _ (List.fst_mem_of_mem_zipIdx m))) _ _, coreB_eq ..⟩, ⟨_, fit_sim k bl N lt _ _, simB_eq ..⟩]
  obtain ⟨v, F, bt⟩ := bt
  have jj : (J.map fun y => (y.x, y.po))[j]! = (z.x, z.po) := by simp [jl, ← e]
  simp only [rzOf, pl6, filter_rise (n := 65536) (rise _) (places_lt _), pk, ck, jj, Pg.bind_play, Q.pg_run, packQ, Q.run_bind] at h4 ⊢
  clear hW hw hb C7 wit pl6
  generalize Cn L.ans (B.plain fl (hdX J)) 7 = C at *
  generalize tbOf fl z.x.br z.x.step = T at *
  have P := fun i (u : i < J.length) => gg i u (gl ▸ u) ▸ parts (N := 65536) (M := 65583) (G := Gs) (cs := C) ((List.range 7).flatMap fun j => tlZ ((hdX J).g / 8) j (sheaf j (no j) (W j) 2 0))
    ((List.range 7).flatMap fun j => le 4 (no j)) ⟨places_len (a 6), rfl⟩ (fun g u => by obtain ⟨i, l, rfl⟩ := List.getElem_of_mem u; simp [gg i (gl ▸ l)]) (j := i) (gl ▸ u)
  dsimp only at P
  generalize hY : List.toArray (_ :: _ :: _) = Y
  rw [hY] at P
  have Y0 : ∀ i < 7, sl Y[0]! (64 * i) 60 = (H (sheaf i (no i) (W i) 2 0)).take 60 ∧ val (sl Y[1]! (4 * i) 4) = no i := fun i l => by
    rw [← hY]
    exact ⟨((List.take_take (i := 60) (j := 64)).symm.trans (congrArg _ (sl7 (fun _ => by simp [tlZ]) l))).trans (by simp [tlZ, List.take_take]),
      (congrArg val (sl7 (fun _ => le_len ..) l)).trans (by rw [val_le]; exact Nat.mod_eq_of_lt (h1 i l).1)⟩
  rw [List.flatMap_congr fun i u => (Y0 i (List.mem_range.1 u)).1]
  have S := fun i => sl7 (f := fun i => (H (sheaf i (no i) (W i) 2 0)).take 60) (n := 60) (i := i) (by simp)
  have ls : ((List.range 7).flatMap fun i => (H (sheaf i (no i) (W i) 2 0)).take 60).length = 420 := ApprovalWords.flat_len (w := 60) (fun _ => by simp) 7
  generalize List.flatMap _ (List.range 7) = st at S ls ⊢
  obtain ⟨u, u1, u2⟩ := h4 st S
  have c7 : C.length = 7 := by simp [h2]
  have co : T.coins 0 ((List.range 7).map a) = some (T.coS C) := by
    rw [coins_flat _ _ fun z e => ?_, h2, Tables.coS, ← List.map_map, List.zipIdx_map (f := rdz), List.flatMap_map]
    · simp only [Prod.map, id, rdz, Tables.coin_ans k nO]
    obtain ⟨l, e⟩ := List.mem_zipIdx' (x := z.1) (i := z.2) e
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at l e
    have := pp _ l
    simp only [Tables.plain, Bool.and_eq_true, List.length_take, c7, Nat.min_eq_left (show z.2 + 1 ≤ 7 from l), Nat.add_sub_cancel] at this
    rw [e, ← Tables.coin_ans k nO]
    exact (show (C.take (z.2 + 1))[z.2]! = (a z.2).out 32704 1 by simp [h2, l, rdz]) ▸ this.1.1
  have lc : (T.coS C).length = T.nco := by
    have := (SealProver.coins_snoc (Tables.coins7 co).2.1 (a := a 6) (by simp [Tables.coin]; rfl)).symm.trans (Eq.trans (by simp [List.range_succ]) co)
    rw [← Option.some.inj this, List.length_append, (Tables.plain_ok (by omega) fun i u => pp i (by omega)).len]
    simp [List.length_flatMap, places_len, Tables.nco]
  have cq : (coQ T {z.x with stub := st}).run g = some (some (T.coS C)) := Option.join_eq_some_iff.1 ((co_run _ _ []).trans (by
    simp only [t, show z.x.g / 8 = (hdX J).g / 8 by omega, ← List.append_assoc, u1, Option.bind_some, u2, co]))
  have hp := (Tables.coins7 co).2.2
  have tp : ∀ i (u : i < J.length), ∀ s < 64, tn 29 (Y[2 + 65583 * i + 7 + ·]!) 10 s = tn 29 (lv J[i] (.ofNat 8 i)) 10 s := fun i u s l =>
    tn_lt 10 s fun p v => ((P i u).2.2.1 p (by omega)).trans (by simp [show p < 65536 by omega])
  have wd : ∀ i < 7, W i = ((J.map fun y => (y.x, y.po)).zipIdx.map fun z => shownG Y z.1.2 z.2 (places (a 6))).map fun b => H (b.c z.x i) := fun i => by
    induction i with
    | zero =>
      refine fun _ => W0.trans (List.ext_getElem (by simp [wOf, gl]) fun i l _ => ?_)
      have l : i < J.length := by simpa [wOf, gl] using l
      simp only [wOf, List.getElem_map, List.getElem_zipIdx, gg i l, c1z, GP.c, GP.c1d, shownG, Opn.rt, Opn.full, Nat.zero_add, (P i l).1, t, List.append_assoc]
      rw [List.flatMap_congr fun s u => ((tab_get _ (List.mem_range.1 u)).trans (tp i l s (List.mem_range.1 u))).symm]
    | succ i ih =>
      refine fun l => (Ws i (by omega)).trans (List.ext_getElem (by simp [ih (by omega), gl]) fun q _ v => ?_)
      have v : q < J.length := by simpa using v
      simp only [ih (by omega), List.getElem_map, List.getElem_zip, List.getElem_zipIdx, gg q v, GP.c, GP.ms, Nat.zero_add, t]
      exact congrArg (fun s => H (two _ _ _ (H (msS _ _ s)))) ((P q v).2.1 i (by omega)).symm
  have ln := ft.2.1
  simp only [List.map, List.cons.injEq] at ln
  obtain ⟨p1, p2, p3, p4⟩ := P j jl
  have l2 := (hl z (.ofNat 8 j)).2
  simp only [← e, bt] at p2 p3 p4 l2
  have pq : ∀ q < 40, (places (a 6))[q]! ∈ places (a 6) := fun q l => by rw [getElem!_pos _ q (by rwa [places_len])]; exact List.getElem_mem _
  have p3 : ∀ p < 65536, Y[2 + 65583 * j + 7 + p]! = lv z (.ofNat 8 j) p := fun p l => (p3 p l).trans (by simp [l])
  simp only [cq, Option.bind_some, Q.run, Option.getD_some, hp]
  generalize hb : ({shownG Y z.po j (places (a 6)) with sib := _} : GP) = bb
  have := testG_pack k N (x := ({z.x with stub := st} : Stmt).cut) (b := bb) (lv := (Y[2 + 65583 * j + 7 + ·]!)) ⟨ft.1, by simp [Stmt.cut, ln, ls], ft.2.2⟩ lc
    (Tables.plain_ok (by omega) fun i u => pp i (by omega)) hp (by unfold Fit at F ⊢; exact F) lt tie.2.1 ⟨tie.2.2.1, tie.2.2.2, tie.2.2.3, tie.2.2.4⟩ (hb ▸ ⟨(congrArg _ p1).trans (L.key _).2, rfl, rfl⟩)
    (fun i l => by rw [← hb, shown_st]; exact (p2 i l).trans ((body_eq c7 pp ..).trans (if_pos (by omega)))) (fun i l => ?_)
    (fun q l => by
      rw [← hb, shown_st]
      exact ⟨⟨_, (L.salt _ _).2, p4 q l⟩, (p3 _ (places_lt _ _ (pq q l))).trans ((l2 _ (pq q l)).trans (congrArg (fun s => H (frame _ _ s)) (p4 q l).symm)), fun _ _ => rfl⟩)
    (fun p l => (congrArg _ (p3 p l)).trans ((hl _ _).1 p)) fun s l => hb ▸ tab_get _ l
  · subst hb
    rw [if_pos this.2, Q.pg_run, checkQ, Q.run_bind, cq]
    exact fun e => Bool.false_ne_true ((Option.some.inj e).symm.trans this.1)
  have lw : ∀ s ∈ W i, s.length = 64 := by rw [wd i l]; exact List.forall_mem_map.2 fun _ _ => H_len _
  have n1 : bb.no i = no i := hb ▸ (Y0 i l).2
  have := sh_eq lw (b := bb) (x := z.x) (i := i) (j := j) ⟨by simpa [wd i l] using jl, by omega⟩
    (by rw [wd i l, c_eq (b := bb) (x := z.x) (b' := shownG Y z.po j (places (a 6))) (u := z.x) (hb ▸ rfl) (hb ▸ rfl)]; simp [jl, ← e]) (by rw [wd i l, ← hb]; exact congrArg (sibOf i · j) (tab_get _ l))
  exact ⟨fun h _ => this.2 h, n1 ▸ (h1 i l).1, by rw [sh_st bb (x := z.x) (u := ({z.x with stub := st} : Stmt).cut) ⟨rfl, rfl⟩, this.1, n1]; exact S i l⟩
end ByteValidator.ReleaseLog
#print axioms ByteValidator.passG
