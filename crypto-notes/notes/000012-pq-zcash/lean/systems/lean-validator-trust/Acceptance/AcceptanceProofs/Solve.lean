import Acceptance.Spec
import Authority.AuthorityProofs.CensusRelation
/-! Triangular systems have solutions; from bits back to the equations of the inner argument; rows from cells. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace ByteValidator
/-- The state on the first m bits of y. -/
noncomputable def stOf (y : ℕ → F2) (m : ℕ) : St := bitsE.symm fun n => if ixN n < m then y (ixN n) else 0
theorem bits_stOf (y m) {n} (h : n < 1600) : bits (stOf y m) (nIx n) = if n < m then y n else 0 := by
  rw [stOf, ← bitsE_apply, Equiv.apply_symm_apply, ixN_nIx h]
noncomputable def Fop.ev (ν : Row → ℕ → F2) : Fop → F2
  | .lin l => ByteValidator.ev ν l
  | .and a b => ν a.1 a.2 * ν b.1 b.2
  | .out r n j => bits (perm (stOf (ν r) n)) (nIx j)
  | .inv n z u => tb (inv8 (bv ν (lnB n z))).1 u
variable {ν ν' : Row → ℕ → F2}
theorem ev_congr {l : List Atom} (h : ∀ a ∈ l, ν a.1 a.2 = ν' a.1 a.2) : ev ν l = ev ν' l := congrArg List.sum (List.map_congr_left h)
theorem Fop.congr : ∀ {p : Fop}, (∀ a ∈ p.reads, ν a.1 a.2 = ν' a.1 a.2) → p.ev ν = p.ev ν'
  | .lin _, h => ev_congr h
  | .and a b, h => by rw [ev, ev, h a (.head _), h b (.tail _ (.head _))]
  | .out r n j, h => by
    rw [ev, ev, stOf, stOf, _root_.funext fun i => ite_congr rfl (fun l => h (r, ixN i) (List.mem_map_of_mem (List.mem_range.2 l))) fun _ => rfl]
  | .inv n z u, h => by
    rw [ev, ev, byte_ext (a := bv ν (lnB n z)) (b := bv ν' (lnB n z)) fun u l => by
      rw [tb_bv _ l, tb_bv _ l]; exact ev_congr fun a m => List.mem_singleton.1 m ▸ h _ (List.mem_map_of_mem (List.mem_range.2 l))]
theorem fldB_eq (y : ℕ → F2) (s) : ∀ n, fldB y s n = fld y s n
  | 0 => (fld_zero (n := 0) nofun).symm
  | n + 1 => by rw [fld_succ, ← fldB_eq y s n]; rfl
theorem bitB_eq (a : St) (n) : bitB a n = bits a (nIx n) := by
  rw [bits]; show b2 _ = _; congr 3; simp only [lno, nIx, Fin.val_ofNat]; omega
theorem stOfB_eq (y : ℕ → F2) (m) : stOfB y m = stOf y m := St_ext fun l hl => ubit_ext fun z hz => b2_inj (by
  rw [bits_at (stOf y m) hl hz, bits_stOf _ _ (by omega), show (stOfB y m)[l]! = _ from St_get hl, ubit_ofNat, decide_eq_true hz, Bool.true_and, ← tb]
  exact (congrArg (tb · z) (fldB_eq ..)).trans (tb_fld hz))
theorem evB_eq : ∀ p : Fop, p.evB ν = p.ev ν
  | .lin l => by induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (ν a.1 a.2 + ·) ih
  | .and .. => rfl
  | .out r n j => (bitB_eq ..).trans (congrArg (fun a => bits (perm a) (nIx j)) (stOfB_eq ..))
  | .inv n z u => congrArg (fun b : Byte => tb (inv8 b).1 u) (Fin.ext ((Nat.mod_eq_of_lt (fldB_eq .. ▸ fld_lt ..)).trans
      ((fldB_eq ..).trans (fld_ext fun j _ => by simp [lnB, ev]))))
section
theorem evB_congr {v v' : Row → ℕ → B2} {p : Fop} (h : ∀ a ∈ p.reads, v a.1 a.2 = v' a.1 a.2) : p.evB v = p.evB v' :=
  (evB_eq (ν := v) p).trans ((Fop.congr (ν := v) (ν' := v') h).trans (evB_eq (ν := v') p).symm)
variable (β : Row → ℕ → B2)
def runL (L : List (Atom × Fop)) (a : BRow) : BRow := L.foldl (fun a z => let v := z.2.evB (rdv β a); a.set! (aix z.1) v) a
theorem run_keep {i} : ∀ (L : List (Atom × Fop)) (a : BRow), (∀ z ∈ L, aix z.1 ≠ i) → (runL β L a)[i]! = a[i]!
  | [], _, _ => rfl
  | z :: L, a, h => (run_keep L _ fun y m => h y (.tail _ m)).trans (by simp [getElem!_def, Array.getElem?_setIfInBounds, h z (.head _)])
theorem run_fix {o : ℕ → Option Fop} {m : ℕ → ℕ} {N} : ∀ (L : List (Atom × Fop)) (a : BRow), a.size = N → L.Pairwise (fun y z => m (aix y.1) ≤ m (aix z.1)) →
    (∀ z ∈ L, aix z.1 < N ∧ o (aix z.1) = some z.2 ∧ ∀ b ∈ z.2.reads, m (aix b) < m (aix z.1)) → ∀ z ∈ L, (runL β L a)[aix z.1]! = z.2.evB (rdv β (runL β L a))
  | y :: L, a, n, p, h, z, q => by
    have ih := run_fix L (a.set! (aix y.1) (y.2.evB (rdv β a))) (by simpa using n) p.of_cons fun z q => h z (.tail _ q)
    rcases List.mem_cons.1 q with rfl | q
    swap; · exact ih z q
    by_cases e : ∃ u ∈ L, aix u.1 = aix z.1
    · obtain ⟨u, k, e⟩ := e
      have := (h z q).2.1
      rw [← e, (h u (.tail _ k)).2.1] at this
      rw [← e, ← Option.some.inj this]; exact ih u k
    · refine (run_keep β L _ fun u k x => e ⟨u, k, x⟩).trans (Eq.trans ?_ (evB_congr (v := rdv β a) fun b r => ite_congr rfl (fun _ =>
        (run_keep β (z :: L) a fun u k x => ?_).symm) fun _ => rfl))
      · simp [getElem!_def, Array.getElem?_setIfInBounds, n ▸ (h z q).1]
      · have : m (aix (b.1, b.2)) < _ := (h z q).2.2 b r
        rcases List.mem_cons.1 k with rfl | k
        · rw [x] at this; omega
        · have := List.rel_of_pairwise_cons p k; rw [x] at this; omega
theorem tri_ok {S} (h : tri S = true) : ∀ z ∈ S, isCell z.1.1 = true ∧
    ∀ ν : Row → ℕ → B2, (∀ a, g0 a = true → ν a.1 a.2 = rdv β (runS S β) a.1 a.2) → ν z.1.1 z.1.2 = z.2.evB ν := by
  rw [tri] at h
  rw [runS]
  generalize owns S = o, ranks S = m at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have := run_fix β (o := (o.getD · none)) (m := (m[·]!)) (S.mergeSort fun a b => m[aix a.1]! ≤ m[aix b.1]!) (.replicate 819200 0) Array.size_replicate
    ((List.pairwise_mergeSort (fun a b c => by simp; omega) (fun a b => by simp; omega) S).imp of_decide_eq_true)
    fun z l => have := h z (List.mem_mergeSort.1 l); ⟨this.1.1.2, this.1.2, fun b r => (this.2 b r).2⟩
  refine fun z l => ⟨(h z l).1.1.1.1, fun ν a => ?_⟩
  rw [a _ (h z l).1.1.1.2, evB_congr fun b q => a b ((h z l).2 b q).1, rdv, if_pos (h z l).1.1.1.1]
  exact this z (List.mem_mergeSort.2 l)
end
theorem ev_cons (a l) : ev ν (a :: l) = ν a.1 a.2 + ev ν l := rfl
theorem ev_cancel : ∀ l, ev ν (cancel l) = ev ν l
  | [] => rfl
  | a :: l => by
    rw [ev_cons, ← ev_cancel l, cancel, List.foldr_cons, ← cancel]
    cases cancel l with
    | nil => rfl
    | cons b r =>
      split
      · rename_i e; cases e; rw [ev_cons, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]; rfl
      · rfl
theorem ev_nf (l) : ev ν (nf l) = ev ν l := (ev_cancel _).trans ((List.mergeSort_perm ..).map _).sum_eq
theorem fbits_iff (h1 : ν .one 0 = 1) {L} : (∀ l ∈ fbits L, ev ν l = 0) ↔ ∀ f ∈ L, Holds ν f := by
  simp only [fbits, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, ev_at h1, Holds]
theorem B1_of {β} (h : ∀ b < 128, β b = 0) : B1 β = 0 := (B1_apply β).trans (sum_eq_zero fun b m => by rw [h b (mem_range.1 m), map_zero, mul_zero])
theorem ie_ent {n i} (h : entIx n = some i) : i < 1624 ∧ ie i = n := by
  unfold entIx at h; unfold ie; split_ifs at h <;> rw [Option.some.injEq] at h <;> split_ifs <;> omega
namespace Tables
variable {T : Tables} {x : Stmt} {po : ℕ} {w : Fin T.nw → Fin 64 → F2[X]} {k : T.Ok}
theorem xfull_ok {L : List (List Atom)} (h : T.xfull (.ofList (L.map nf)) = true) (z : ∀ l ∈ L, ev ν l = 0) (a : ∀ a, T.okA' a = true → ν' a.1 a.2 = ν a.1 a.2)
    {e b} (he : e < T.ne) (hb : b < 128) : ev ν' (T.xat T.E[e]! b) = 0 := by
  simp only [xfull, nat_all, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨o, l, m, q⟩ := h e he b hb
  rw [ev_congr fun y m => a y (o y m), ← ev_nf, ← q, ev_nf, z l m]
theorem lfull_ok (h1 : ν .one 0 = 1) {c skip L} (h : T.lfull c skip L = true) (z : ∀ f ∈ L, Holds ν f.2) {t p} (ht : t < 32) (hp : p < 16) (n : (t, p) ∉ skip) :
    (T.lc c t p).T.all (·.flat) = true ∧ ∀ n < 512, ev ν (T.lat (T.lc c t p) n) = 0 := by
  simp only [lfull, nat_all, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_filter] at h
  refine ((h t ht p hp).resolve_left n).imp_right fun q n l => ?_
  rcases q n l with e | ⟨f, m, a, e⟩ <;> rw [e]
  exacts [rfl, (ev_at h1 ..).trans (z f m.1 _ a)]
theorem cross_back {e} (he : e < T.ne) (z : ∀ b < 128, ev (T.nu x po w 0 0) (T.xat T.E[e]! b) = 0) :
    (inner x po k).lhs (.inr ⟨e, he⟩) w = (inner x po k).y (.inr ⟨e, he⟩) := by
  refine CharTwo.add_eq_zero.mp (Eq.trans (Eq.symm ?_) (B1_of z))
  simp only [xat, ev_app, ev_flat, ev_kat (ν := T.nu x po w 0 0) rfl]
  refine (map_add B1 _ _).trans (congrArg₂ _ ?_ ((map_add B1 _ _).trans (congrArg₂ _ ?_ ((map_add B1 _ _).trans (congrArg₂ _ ?_ (img_B1 _).symm)))))
  · show _ = (List.map _ (T.tmX x e)).sum
    rw [B1_list, tmX, List.map_map, filter_sum]
    refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
    simp only [Function.comp_def, ent_row, patX_eq, ev, List.map_map, TE.row, nu]
    split
    · rfl
    · simp only [List.map_const', List.sum_replicate, smul_zero]; exact map_zero B1
  all_goals
    simp only [ev, List.map_map, Function.comp_def, nu, img_B1, ← tb_shift]
    exact B1_list _ _
theorem local_back {h a t p v} (hh : h < T.be) (ha : a < 64) (ht : t < 32) (hp : p < 16) (hv : v < 4) (fl : (T.lc (T.c h a) t p).T.all (·.flat) = true)
    (z : ∀ n < 512, ev (T.nu x po w h a) (T.lat (T.lc (T.c h a) t p) n) = ((T.P[64 * h + a]!.filter fun z : TP => z.to = t ∧ z.pl = p).map fun z =>
      ∑ i ∈ range T.TN, tb (T.tw x z.f i) n * T.bit w (a, z.i, 4 * h + z.s) (64 + i)).sum) :
    (inner x po k).lhs (.inl (⟨h, hh⟩, ⟨a, ha⟩, ⟨t, ht⟩, ⟨p, hp⟩, ⟨v, hv⟩)) w = (inner x po k).y (.inl (⟨h, hh⟩, ⟨a, ha⟩, ⟨t, ht⟩, ⟨p, hp⟩, ⟨v, hv⟩)) := by
  refine CharTwo.add_eq_zero.mp (Eq.trans (Eq.symm ?_) (B1_of fun b l => CharTwo.add_eq_zero.mpr (z (at8 v b) (by unfold at8; omega))))
  show _ = (List.map _ (T.tmL x h a t p v)).sum + gd v (T.lc (T.c h a) t p).C
  simp only [lat, ev_app, ev_flat, ev_kat (ν := T.nu x po w h a) rfl, tmL, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    add_assoc, ent_row]
  refine (map_add B1 _ _).trans (congrArg₂ _ ?_ ((map_add B1 _ _).trans (congrArg₂ _ ?_ ((map_add B1 _ _).trans ((add_comm _ _).trans
    (congrArg₂ _ ?_ (gd_eq _ _).symm)))))) <;> refine (B1_list _ _).trans (congrArg List.sum (List.map_congr_left fun z m => ?_))
  · show _ = _ * Sym kp ze _ (rcw _) _ _
    rw [rcw_eq, sym_eq (List.all_eq_true.mp fl z m) hv]
    refine congrArg B1 (_root_.funext fun b => ?_)
    simp only [TT.at, pl]; split
    · cases plane z.y (at8 v b / 64 - z.sh) <;> simp [ev, nu]
    · rfl
  · rw [patL_eq]; simp only [ev, List.map_map, Function.comp_def, nu, view]
  · have := congrFun (ent_row (x := x) (po := po) (k := k) (w := w) (a, z.i, 4 * h + z.s))
    simp only [this, gd_eq, B1_sum]
theorem gate_back {p n v} (hp : p < 2) (hn : n < 64) (hv : v < 4) (c : T.c 0 n = 1 ∧ T.P[n]! = []) (e : T.gate8 p = true)
    (z : ∀ z < 64, bv (T.nu x po w 0 0) (lnB n (512 + z)) = inv8 (bv (T.nu x po w 0 0) (lnB n z))) :
    (inner x po k).lhs (.inl (⟨0, k.n.1⟩, ⟨n, hn⟩, 0, ⟨2 + p, by omega⟩, ⟨v, hv⟩)) w = (inner x po k).y (.inl (⟨0, k.n.1⟩, ⟨n, hn⟩, 0, ⟨2 + p, by omega⟩, ⟨v, hv⟩)) := by
  simp only [gate8, Bool.and_eq_true, decide_eq_true_eq] at e
  show (List.map (fun t : Tm => t.2 ((grid x po k).ent · ((grid x po k).row w t.1)) (rcw t.1.2.2)) (T.tmL x 0 n 0 (2 + p) v)).sum = gd v (T.lc (T.c 0 n) 0 (2 + p)).C
  rw [tmL, c.1, e.1.1, e.1.2, e.2, show 64 * 0 + n = n by omega, c.2, show gd v 0 = 0 by simp [gd]]
  simp only [List.map_cons, List.map_nil, List.filter_nil, List.append_nil, List.sum_cons, List.sum_nil, add_zero, ent_row]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun j m => mul_eq_zero_of_right _ ?_)
  have q : ∀ s, (sy8 fun u => T.bit w (n, 0, 4 * 0 + 1) (64 * (s + u) + (16 * v + j))) = s8 (bv (T.nu x po w 0 0) (lnB n (64 * s + (16 * v + j)))) := fun s => by
    rw [bv, s8_byt]; simp only [lnB, ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ar, nu_cell, nu_loc]
    exact congrArg _ (_root_.funext fun u => congrArg _ (by omega))
  rw [symz, if_neg (by omega), Nat.add_sub_cancel_left, sy8_sq fun u => T.bit w (n, 0, 4 * 0 + 1) (64 * (8 * p + u) + (16 * v + j))]
  refine (congrArg₂ _ (q _) (congrArg₂ _ (congrArg (· ^ 2) (q _)) (q _))).trans ?_
  have := z (16 * v + j) (by have := mem_range.1 m; omega)
  have g : ∀ a : Byte, s8 a + s8 a ^ 2 * s8 (inv8 a) = 0 ∧ s8 (inv8 a) + s8 (inv8 a) ^ 2 * s8 a = 0 := fun a => by
    by_cases z : a = 0
    · rw [z, show inv8 0 = 0 by rw [inv8_eq_fast]; decide +kernel, s8_zero]; simp
    · rw [pow_two, pow_two, mul_assoc, mul_assoc, mul_comm _ (s8 a), s8_inv a z, mul_one, mul_one]; exact ⟨CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _⟩
  interval_cases p <;> simp only [mul_zero, zero_add, Nat.sub_zero, mul_one, Nat.sub_self, Nat.reduceMul, this, g]
theorem rowsOf_ok (X m j b) : if T.cel j b = none then T.rowsOf X m j b = m j b else (T.rowsOf X m j b).degree < (1624 : ℕ) := by
  unfold rowsOf; cases T.cel j b; exacts [rfl, by rw [if_neg nofun, Option.elim]; exact nov_deg ..]
theorem bit_rows (k : T.Ok) (sl : ∀ n < T.g.size, T.slot[T.g[n]!]! = n) {X m a i s} (ha : a < 64) (hi : i < 32) (has : T.has (32 * s + i) = true)
    (z : ∀ n, entIx n = none → X (a, i, s) n = 0) : T.bit (T.rowsOf X m) (a, i, s) = X (a, i, s) := _root_.funext fun n => by
  simp only [Tables.has, Bool.and_eq_true, decide_eq_true_eq] at has
  have nb := k.n.2.2.2.1
  have u : ∀ j b, T.cel j b = some (a, i, s) ↔ j.1 = 56 + T.slot[32 * s + i]! ∧ b.1 = a := fun j b => by
    unfold cel; split
    · rename_i m
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨fun q => ⟨?_, q.1⟩, fun q => ?_⟩
      · rw [← show T.g[j.1 - 56]! = 32 * s + i by omega, sl _ m.2]; omega
      · rw [show j.1 - 56 = T.slot[32 * s + i]! by omega, has.2]; omega
    · simp only [reduceCtorEq, false_iff]; omega
  have lt : 56 + T.slot[32 * s + i]! < T.nw := by unfold nw; omega
  unfold bit
  cases e : entIx n with
  | none => exact (z n e).symm
  | some t =>
    simp only [Option.elim, u]
    rw [Fintype.sum_eq_single ⟨_, lt⟩ fun j m => sum_eq_zero fun b _ => if_neg fun q => m (Fin.ext q.1),
      Fintype.sum_eq_single ⟨a, ha⟩ fun b m => if_neg fun q => m (Fin.ext q.2), if_pos ⟨rfl, rfl⟩, rowsOf, (u _ _).2 ⟨rfl, rfl⟩, Option.elim, cf_sum,
      if_pos (ie_ent e).1, (ie_ent e).2]
end Tables
end ByteValidator
