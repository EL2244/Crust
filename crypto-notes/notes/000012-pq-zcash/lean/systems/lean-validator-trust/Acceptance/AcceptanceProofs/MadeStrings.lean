import Acceptance.AcceptanceProofs.ProverMessages
import Acceptance.AcceptanceProofs.GoodAnswers
import Acceptance.AcceptanceProofs.Made
/-! After seven good answers the strings of the group are Made. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator.SealProver
open ApprovalWords Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum dot dotAt symsGo fit Tables.colW Tables.cx nvP Phi vv mz lay first tau zv le zero H Tables.aw
theorem kws_take (s : Str) {N o n} (h : o + 16 * n ≤ N) : kws ((s.take N).drop o) n = kws (s.drop o) n := by
  rw [kws, kws, words_eq, words_eq, tab_congr fun i l => word_cut s (by omega)]
theorem ckw_take (s : Str) {N i} (h : 16 * i + 16 ≤ N) : ckw (s.take N) i = ckw s i := congrArg phi (word_cut s (o := 0) (by omega))
variable {T : Tables} (k : T.Ok) {bit : ℕ → ℕ → ℕ → Bool} {po : ℕ}
theorem cn_take (s : Str) (N) : let n := T.cn (s.take N); let m := T.cn s; (20480 ≤ N → n.M = m.M ∧ n.a = m.a) ∧ (20480 + 16 * T.nv ≤ N → n.c = m.c) ∧
    (20496 + 16 * T.nv ≤ N → n.r0 = m.r0) ∧ (20512 + 16 * T.nv ≤ N → n.r1 = m.r1) ∧ (20528 + 16 * T.nv ≤ N → n.r2 = m.r2) :=
  have r := fun j l (h : 16 * (1280 + j + T.nv) + 16 ≤ N) => (T.cn_r _ j l).trans ((ckw_take s h).trans (T.cn_r s j l).symm)
  ⟨fun h => ⟨kws_take s (o := 0) (by omega), kws_take s (by omega)⟩, kws_take s, fun h => r 0 (by omega) (by omega), fun h => r 1 (by omega) (by omega), fun h => r 2 (by omega) (by omega)⟩
attribute [local irreducible] Tables.cn kws
theorem msg_take (x) (s : Str) {i} (l : i < 6) : msg T x bit (T.cn (s.take (upto T (i + 1)))) (i + 1) = msg T x bit (T.cn (s.take T.n6)) (i + 1) := by
  have a := cn_take (T := T) s (upto T (i + 1))
  have b := cn_take (T := T) s T.n6
  have e : T.n6 = upto T 6 := by simp [upto, n6]; omega
  have u : 20528 + 16 * T.nv ≤ T.n6 := by unfold n6; omega
  interval_cases i <;> simp only [msg_eq, Nat.reduceAdd, e] <;> simp only [← e, b.1 (by omega), b.2.1 (by omega), b.2.2.1 (by omega), b.2.2.2.1 (by omega), b.2.2.2.2 u] <;>
    generalize T.cn (s.take _) = n at a <;> simp only [upto, List.take, List.sum_cons, List.sum_nil] at a
  · rw [(a.1 (by omega)).1, (a.1 (by omega)).2]
  · rw [a.2.1 (by omega)]
  · rw [a.2.1 (by omega), a.2.2.1 (by omega)]
  · rw [a.2.1 (by omega), a.2.2.1 (by omega), a.2.2.2.1 (by omega)]
  · rw [a.2.2.1 (by omega), a.2.2.2.1 (by omega), a.2.2.2.2 (by omega)]
theorem msg_len (x n) {i} (l : i < 6) : (msg T x bit n (i + 1)).length = 16 * [640, 316, 156, T.NP3, 1624 + T.DL, 876][i]! := by
  interval_cases i <;> simp only [msg_eq, m1, Nat.reduceAdd, wbs_len, ubs_len] <;> rfl
theorem mz_sum (m p) : ∑ j ∈ range 7008, sym m (32 + 2 * j) * aeval (wt p) (Xp j) = ((mz m).eval (wtB p) : B16) := by unfold mz; rw [nv_eval]; rfl
variable {i : Item} {a : ℕ → Ans} (g : ∀ j < 7, good T j (a j)) (h : T.coins 0 ((List.range 7).map a) = some i.co)
include g h
theorem coins_ok : let co := i.co.take T.n6; (i.co.length = T.nco ∧ T.cTh co ∉ Sub 64 ∧ ∀ p < 2 ^ 16, (T.cn co).Mx (Xt (wt p) 1 10) ≠ 0) ∧
    T.okW i ∧ ∀ q < 40, (i.pl T)[q]! < 2 ^ 16 := by
  obtain ⟨w, y, c, d, e⟩ := coins6 (t := [a 6]) h
  have l0 : (w 0).length = 16 * 1280 := coin_len (by omega) (c 0 (by omega))
  have l1 : (w 1).length = 16 * T.nv := coin_len (by omega) (c 1 (by omega))
  have l2 : (w 2).length = 16 * 1 := coin_len (by omega) (c 2 (by omega))
  have l3 : (w 3).length = 16 * 1 := coin_len (by omega) (c 3 (by omega))
  have l4 : (w 4).length = 16 * 1 := coin_len (by omega) (c 4 (by omega))
  have l5 : (w 5).length = 32 + 2 * T.nO + 10240 := coin_len (by omega) (c 5 (by omega))
  have ly : y.length = 160 := by
    rw [← Option.some.inj d]; simp [List.length_flatMap, places_len]
  have u : 30800 + 16 * T.nv ≤ T.n6 := by unfold n6; omega
  have t : T.cTh (i.co.take T.n6) ∉ Sub 64 := by
    obtain ⟨v, f, r⟩ := Option.map_eq_some_iff.1 (c 5 (by omega))
    rw [cTh, ckw_take _ (by omega), e, show 1284 + T.nv = 1280 + (T.nv + (1 + (1 + (1 + (1 + 0))))) by omega, ckw_skip _ l0, ckw_skip _ l1, ckw_skip _ l2, ckw_skip _ l3,
      ckw_skip _ l4, ← r, List.append_assoc, ckw_skip _ (by simp [out_len]; omega), List.append_assoc, ckw_app _ (first4_len (by rw [out_len]; omega) f).ge, ckw, phi_mem64]
    simpa using (first4_mem f).1
  have nr : ∀ p < 2 ^ 16, (T.cn (i.co.take T.n6)).Mx (Xt (wt p) 1 10) ≠ 0 := fun p l => by
    have := g 0 (by omega)
    simp only [good, Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at this
    have := bne_iff_ne.1 (of_all this.2 l)
    rwa [Option.some.inj (c 0 (by omega)), ← List.take_left' (l₂ := w 1 ++ (w 2 ++ (w 3 ++ (w 4 ++ (w 5 ++ y))))) l0, ← e, Cn.Mx, ((cn_take _ _).1 le_rfl).1,
      ← ((cn_take _ T.n6).1 (by omega)).1] at this
  have pl : ∀ q : ℕ, (i.pl T)[q]! = (places (a 6))[q]! := fun q => by rw [Item.pl, (coins7 h).2.2]; simp
  have lt : ∀ q < 40, (i.pl T)[q]! < 2 ^ 16 := fun q l => by have := places_rng (a 6) l; rw [pl]; omega
  refine ⟨⟨by rw [e, nco, n6]; simp only [List.length_append]; omega, t, nr⟩, ?_, lt⟩
  simp only [okW, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, bne_iff_ne]
  exact ⟨inv_of (by rw [cn_th]; exact deg_iff.2 t), fun q l => ⟨pl q ▸ places_rng (a 6) l, nr _ (lt q l)⟩⟩
include k
theorem made (N : T.NPW = 113) (off : ∀ j b i, j < 56 ∨ 56 + T.g.size ≤ j → bit j b i = false) (wit : (Tables.inner i.st po k).Wit (wR T bit))
    (lt : po < 2 ^ 14464 ∧ (i.st.p ≠ 1 → po / 2 ^ 1024 % 2 ^ 1024 = 0)) (tie : Tie (fun _ => True) i.st (portsOf po)) (nx : i.st.nx.length = 32) {no} (ln : ∀ j, no j < 2 ^ 32) :
    let b := gs T i.st bit po i.co no; let G := T.gw T.pre i; (∀ j < 7, sl i.st.stub (60 * j) 60 = (H (b.sh i.st j 3)).take 60) → b.Ok i.st T ∧
    Alg T (G.w[·]!) (b.c i.st 0) b.rt (b.ms i.st) ∧ ∀ q < 40, ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) (b.ms i.st 1) (b.ms i.st 6) (b.cs (i.pl T)[q]!) := by
  intro b G d
  obtain ⟨⟨lc, t, nr⟩, ok, pl⟩ := coins_ok g h
  choose tl hm using fun j => frame_app 31 (6 * 2 ^ 40 + (j + 1 + 1)) (i.st.nx ++ b.m (j + 1))
  obtain ⟨C, kp⟩ := grp k i.st po off (by rw [List.length_take, lc, nco]; omega) t nr wit nx (m := b.ms i.st) fun j l => (hm j).trans (congrArg (_ ++ · ++ _) (msg_take i.st i.co l))
  obtain ⟨t1, e1⟩ := frame_app 30 (2 ^ 32) (zero 32 ++ (i.st.nx ++ (le 1696 po ++ H b.rt)))
  obtain ⟨t2, e2⟩ := frame_app 31 (5 * 2 ^ 40) (le 112 (po / 2 ^ 13568) ++ (List.range 64).flatMap (tn 29 (H ∘ b.cs) 10))
  replace e1 : b.c i.st 0 = _ := e1
  replace e2 : b.rt = _ := e2
  have len : 1760 ≤ (b.c i.st 0).length := by rw [e1]; simp only [List.length_append, nx, le_len, zero_len]; omega
  have P : poOf (b.c i.st 0) b.rt = po := by
    have x : ∀ n, 256 ^ n = 2 ^ (8 * n) := fun n => by rw [pow_mul]; rfl
    rw [poOf, sl, sl, e1, ← List.append_assoc, List.append_assoc, List.drop_left' (by simp [nx]), List.append_assoc, List.take_left' (le_len _ _), e2, List.drop_zero, List.append_assoc,
      List.take_left' (le_len _ _), ← x 1696, ← le_add, val_le, x, Nat.mod_eq_of_lt lt.1]
  have w := fun o n u v => P ▸ po_word b.rt len (o := o) (n := n) u v
  refine ⟨⟨⟨by simp [b, gs], fun _ _ => zero_len _, ln⟩, fun p => ⟨by simp [b, gs, col, ubs_len], fun j l o => ?_⟩, fun j l => msg_len _ _ l, fun p => ?_, ?_, d⟩,
    alg k _ i.st (fun j l => (gw_low _ (by have := T.PC_ge; omega)).trans (if_neg (by omega))) N len (P.symm ▸ C), fun q l => ?_⟩
  · show sl (zero 32 ++ ubs _ _) _ _ = _
    rw [← sl_drop, List.drop_left' (zero_len _), ← List.append_nil (ubs _ _), ubs, sl_flat (fun _ => le_len _ _) _ _ l, sum_eq, sum_eq_zero fun I _ => by
      simp [cf16, sum_eq, off j _ _ o], ← phiE_symm, map_zero]
    exact le_zero 2
  · refine val_inj (by rw [sl_len (s := b.po) (le_of_le_of_eq (by omega) (le_len 1696 po).symm), zero_len]) ?_
    show val (sl (le (128 + (128 + 1440)) po) _ _) = _
    rw [le_add, le_add, sl, List.drop_left' (le_len _ _), List.take_left' (le_len _ _), val_le, val_zero]
    exact lt.2 p
  · exact ⟨fun j l => (congrArg _ (w (64 * j) (512 * j) (by omega) (by omega))).mpr (tie.n0 j l), fun p j l => (congrArg _ ((congrArg (sl _ · 64) (by omega)).trans
      (w (128 + 64 * j) (1024 + 512 * j) (by omega) (by omega)))).mpr (tie.n1 p j l), (congrArg _ (w 256 2048 (by omega) rfl)).mpr tie.a, (congrArg _ (w 320 2560 (by omega) rfl)).mpr tie.a'⟩
  · have y : ∀ m, ∑ j ∈ range 7008, sym m (32 + 2 * j) * G.p q j = _ := fun m => (sum_congr rfl fun j u => by
      rw [GW.p, if_pos (mem_range.1 u), show G.y[q]! = wt (i.pl T)[q]! from tab_get _ l]).trans (mz_sum m _)
    obtain ⟨u, e⟩ := frame_app 28 0 (col T bit (i.pl T)[q]!)
    rw [show b.cs _ = _ from e, ColOk, y]
    refine low_of ?_
    generalize hc : tau _ = c0
    obtain ⟨m, hy⟩ := const6 c0
    exact (kp _ (pl q l) u m (keep_of k ok l (by rw [ColOk, y, hy]; exact low_of hc.symm))).symm.trans (hy _)
end ByteValidator.SealProver
