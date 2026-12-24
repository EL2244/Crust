import Acceptance.AcceptanceProofs.FramedStrings
import Acceptance.AcceptanceProofs.Made
/-! The strings of an honest approval, laid on calls, make all its rows vanish. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator.LaidStrings
open ReferenceRows ApprovalRefRows
attribute [local irreducible] str
variable (e : AS) (pc : Str) (x : Stmt) (c : ℕ) (pl : ℕ → ℕ) (a : ℕ → St)
structure LaidA : Prop where
  tr : ∀ q < 37, Tree (c + 7 * q) 2 4 e.col (pl q) a
  rt : At (c + 259) 30 31 tRt (pc ++ (List.range 64).flatMap (tn 29 (fun p => H (frame 28 0 (e.col p))) 4)) a
  c1 : At (c + 290) 0 30 (x.g * 2 ^ 36 + 2 ^ 32) (tw (e.key ++ x.m) (H (e.rt pc))) a
  m1 : At (c + 291) 44 31 (tMs 2) (x.m ++ e.m 1) a
  c2 : At (c + 336) 0 30 (2 * 2 ^ 32) (tw (H (e.c pc x 0)) (H (e.ms x 1))) a
  m2 : At (c + 337) 12 31 (tMs 3) (x.m ++ e.m 2) a
  c3 : At (c + 350) 0 30 (3 * 2 ^ 32) (tw (H (e.c pc x 1)) (H (e.ms x 2))) a
variable {e pc x c pl a} (o : e.Ok pc x) (f : x.Fits) (lp : pc.length = 112)
include o f
theorem lensA : e.key.length = 32 ∧ (e.m 1).length = 6016 ∧ (e.m 2).length = 1616 ∧ x.m.length = 32 ∧ (e.key ++ x.m).length = 64 := by
  have u := o.len.1
  have v := f.2.1
  simp only [List.map_cons, List.cons.injEq, List.length_append] at u v ⊢
  omega
include lp
theorem can_laidA (c pl) {S} (z : ∀ u ∈ e.strs pc x pl, Ins S u) : Can S c (c + 351) (LaidA e pc x c pl) := by
  have l := lensA o f
  have h := fun u v => tw_n (H_len u) (H_len v).le
  simp only [AS.strs, List.forall_mem_cons, mem_rng] at z
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := z
  exact (((((((Can.all (c + 7 * ·) 37 fun q m => can_tree (col := e.col) (p := pl q) (n := 2) (c + 7 * q) 4 (by rw [o.len.2.1]) (z7 q m)).and
    (can_at _ _ _ (by rw [List.length_append, show H ∘ e.cs = fun p => H (e.cs p) from rfl, (lane_flat (tn_len _ _) 64).1]; omega) z1) rfl).and
    (can_at _ _ _ (tw_n l.2.2.2.2 (H_len _).le) z2) rfl).and (can_at _ _ _ (by rw [List.length_append]; omega) z3) rfl).and (can_at _ _ _ (h _ _) z4) rfl).and
    (can_at _ _ _ (by rw [List.length_append]; omega) z5) rfl).and (can_at _ _ _ (h _ _) z6) rfl).imp rfl fun a ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩, u7⟩ => ⟨u1, u2, u3, u4, u5, u6, u7⟩
variable (L : LaidA e pc x c pl a)
include L
theorem LaidA.links {g r} (R : At g 30 31 tRt (pc ++ r) a) : Lks a (linksA c g) := by
  have l := lensA o f
  have h := fun u v => tw_le (H_len u) (H_len v)
  have cp : ∀ y, ∀ j < 4, lane (x.m ++ y) j = lane (tw (e.key ++ x.m) (H (e.rt pc))) (4 + j) := fun y j m => by
    rw [← (4 + j).zero_add, tw_l l.2.2.2.2 _ (by omega), lane_right _ l.1, lane_left _ (by omega)]
  refine Lks_app.2 ⟨Lks_rng.2 fun q m => (L.tr q m).lks rfl (by rw [o.len.2.1]; decide), Lks_app.2 ⟨L.rt.fr rfl (by rw [List.length_append, (lane_flat (tn_len _ _) 64).1]; omega),
    Lks_app.2 ⟨L.c1.caps, Lks_app.2 ⟨L.c1.link L.rt.out (by decide) fun j _ => tw_r l.2.2.2.2 j, Lks_app.2 ⟨R.copy L.rt (by decide) fun j m => by
      rw [j.zero_add, lane_left _ (by omega), lane_left _ (by omega)], Lks_rng.2 fun i m => ?_⟩⟩⟩⟩⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact Lks_app.2 ⟨L.m1.fr (k := 756) rfl (by rw [List.length_append]; omega), Lks_app.2 ⟨L.m1.copy L.c1 (by decide) (cp _), Lks_app.2 ⟨L.c2.fr rfl (h _ _),
      Lks_app.2 ⟨L.c2.link L.c1.out (by decide) (tw_l (H_len _)), L.c2.link L.m1.out (by decide) fun j _ => tw_r (H_len _) j⟩⟩⟩⟩
  · exact Lks_app.2 ⟨L.m2.fr (k := 206) rfl (by rw [List.length_append]; omega), Lks_app.2 ⟨L.m2.copy L.c1 (by decide) (cp _), Lks_app.2 ⟨L.c3.fr rfl (h _ _),
      Lks_app.2 ⟨L.c3.link L.c2.out (by decide) (tw_l (H_len _)), L.c3.link L.m2.out (by decide) fun j _ => tw_r (H_len _) j⟩⟩⟩⟩
variable {u W : ℕ → F} {p : ℕ → ℕ → F} (hW : ∀ k, W (4 * k + 2) = u k) (h : ApAlg u p (e.rt pc) (e.ms x 1) (e.ms x 2) fun q => e.cs (pl q))
include hW h
omit o f lp in
theorem LaidA.col {j} (l : j < 185) (w : ∀ k, W (4 * k + 3) = p j k) : (ApprovalRefRows.col c j).ev (xOf a) W + (ApprovalRefRows.msg c).ev (xOf a) W = 0 := by
  have s : ∀ q < 37, e.cs (pl q) = _ := fun q l => (L.tr q l).1.str.symm
  refine Eq.trans (congrArg₂ _ ?_ ?_).symm (h.c (j / 5) (by omega) (j % 5) (by omega))
  · rw [ApprovalRefRows.col, apOwn, s _ (by omega)]
    split
    · exact (ev_pack _ _ (by omega) (by omega)).symm
    · rw [ev_add, ev_mul, ev_a2, hW, ev_pack _ 2 (o := 318) rfl (by omega), ev_pack _ 2 (o := 302) rfl (by omega)]
  · simp only [ApprovalRefRows.msg, ev_add, ev_sum, ev_mul, ev_a5, w, Nat.div_add_mod]
    refine congrArg₂ _ (sum_congr rfl fun q y => sum_congr rfl fun r z => congrArg (· * _) (s q (mem_range.1 y) ▸ (ev_sy4 _ 2 (by have := mem_range.1 z; omega)).symm))
      (sum_congr rfl fun p _ => sum_congr rfl fun r y => congrArg (· * _) ?_)
    have := mem_range.1 y
    rw [apMsg, show e.ms x 1 = _ from L.m1.str.symm, show e.ms x 2 = _ from L.m2.str.symm]
    split_ifs at this ⊢
    exacts [(ev_pack _ _ (by omega) (by omega)).symm, (ev_wd _ _ 12 (by omega)).symm]
omit o f lp in
theorem LaidA.checks : ∀ z ∈ ApprovalRefRows.checks c, z.ev (xOf a) W = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  rw [show e.ms x 1 = _ from L.m1.str.symm] at h1 h2 h3 h4 h5
  rw [show e.ms x 2 = _ from L.m2.str.symm] at h5
  rw [show e.rt pc = _ from L.rt.str.symm] at h3
  have sf : ∀ {o n t}, o + n ≤ 376 → t * n ≤ 16 → 0 < t → (Ex.sum n fun j => ApprovalRefRows.fr c (o + j) (t * j)).ev (xOf a) W =
      ∑ j ∈ range n, kw (str a (c + 291) 44) (o + j) ^ 2 ^ (t * j) := fun x y z => (ev_sum _ _).trans (sum_congr rfl fun j l =>
    ev_fr (by have := mem_range.1 l; omega) ((Nat.mul_lt_mul_of_pos_left (mem_range.1 l) z).trans_le y))
  have s1 := fun o x => @sf o 16 1 x le_rfl one_pos
  simp only [Nat.one_mul] at s1
  simp only [ApprovalRefRows.checks, List.forall_mem_append, List.forall_mem_cons, mem_rng]
  refine ⟨fun s l => ⟨?_, ?_, ?_, nofun⟩, ?_, fun z l => ⟨?_, nofun⟩⟩
  · rw [ev_add, ev_m2 (by omega), sf (by omega) le_rfl (by decide)]; exact h1 s l
  · rw [ev_add, ev_m2 (by omega), s1 _ (by omega)]; exact h2 s l
  · rw [ev_add, ev_add, ev_m2 (by omega), s1 _ (by omega), ev_sum, sum_congr (f := fun i => Ex.ev _ _ _) rfl fun i m => by
      rw [ev_mul, ev_a2, hW, ev_wd _ _ 30 (by have := mem_range.1 m; omega)]]
    exact h3 s l
  · rw [ev_add, ev_add, ev_wd _ _ 12 (by omega), ev_a2, hW, ev_sum, sum_congr rfl fun i m => by rw [ev_mul, ev_a2, hW, ev_m2 (by have := mem_range.1 m; omega)]]
    exact h5
  · rw [ev_add, ev_mul, ev_m2 (by omega), ev_sum, ev_sum, sum_congr rfl fun i m => by rw [ev_mul, ev_cst, ev_m2 (by have := mem_range.1 m; omega)],
      sum_congr (f := fun i => Ex.ev _ _ _) rfl fun i m => by rw [ev_mul, ev_cst, ev_m2 (by have := mem_range.1 m; omega)]]
    exact h4 z l
theorem LaidA.rest (low : ApLow u x.as x.m x.g pl) : ∀ z ∈ ApprovalRefRows.rest c, z.ev (xOf a) W = 0 := by
  have l := lensA o f
  have ww : ∀ k, (a2 k).ev (xOf a) W = u k := hW
  simp only [ApprovalRefRows.rest, ApprovalRefRows.prow, List.forall_mem_append, mem_rng, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun q m => ⟨(L.tr q m).1.cut (by decide) fun b y _ => Nat.testBit_lt_two_pow ((val_lt _).trans_le ?_), fun j y => (L.tr q m).prow y ((ww _).trans ((low.pl q m).2.1 j y))⟩,
    fun q m k y => (L.tr q m).top L.rt lp (by have := (low.pl q m).1; omega) (fun j v => (ww _).trans ((low.pl q m).2.2 j v)) y, ?_, fun k m => ?_, fun i m k y => ?_, ?_, L.checks hW h⟩
  · rw [o.len.2.1, show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  · rw [ev_add, ev_add, ev_view, ev_cst, ww, low.g, add_assoc, pad_g _ (by have := f.1; omega), show X a [il (c + 290) 16] = _ from L.c1.pad, lin_XB, X_nil,
      CharTwo.add_self_eq_zero]
  · rw [ev_add, L.c1.wd _ (by omega), ww, low.m k m, lin_XB, F.word, F.word, ← (2 * (2 + k)).zero_add, Nat.add_assoc, tw_l l.2.2.2.2 _ (by omega), tw_l l.2.2.2.2 _ (by omega),
      Nat.mul_add, Nat.add_assoc, lane_right _ l.1, lane_right _ l.1, CharTwo.add_self_eq_zero]
  · have t : Out a (ApprovalRefRows.cl c i) (H (e.c pc x i)) := by
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      exacts [L.c1.out, L.c2.out, L.c3.out]
    rw [ev_add, t.ev _ y, ww, low.d i m k y, o.d i m, dig_back _ y, CharTwo.add_self_eq_zero]
  · rw [L.m1.wd _ (by decide)]
    refine lin_zero fun b m y => (tab_get _ m).trans (if_neg fun v => ?_)
    rw [bit_word _ _ m, bit_zero (o := 32 + 3588) (k := 12) (by rw [← o.len.2.2, sl, ← List.drop_drop, List.drop_left' l.2.2.2.1, sl]) (by omega) (by omega)] at y
    cases y
end ByteValidator.LaidStrings
