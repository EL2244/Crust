import TowerProofs.NlChecks
import TowerProofs.NlGlueRows
/-! NL: the first check of the gadget (GeneratorTree.H1). -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open CellTableRel NL Cx GlueRows
attribute [local irreducible] instFintypeQ
namespace GadgetFirst
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell}
theorem lv_eq (pw : LV) (n : pw ≠ []) {Z} (z : 0 < Z) (k) : push (range (C.dl pw).length) ((C.dl pw).getD · 0) (fun i => some (if i = 0 then Z - 1 else Z + i)) k = C.D (g (List.replicate (Z - 1) 0 ++ g pw 0 :: 0 :: pw.tail) k) := by
  obtain _ | ⟨p, t⟩ := pw; exact (n rfl).elim
  simp only [push, dl_len, List.length_cons, sum_range_succ', ← D_g, Nat.succ_ne_zero, if_false, if_true, Option.some.injEq, List.tail_cons]
  rcases Nat.lt_or_ge k (Z - 1) with l | l
  · rw [sum_eq_zero fun i _ => if_neg (by omega), if_neg (by omega)]; simp [g, List.getElem?_append_left, l]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show ∀ y : LV, g (List.replicate (Z - 1) 0 ++ y) (Z - 1 + j) = g y j from fun y => by simp [g, List.getElem?_append_right]]
  obtain _ | _ | j := j
  · rw [sum_eq_zero fun i _ => if_neg (by omega), zero_add, if_pos (by omega)]; rfl
  · rw [sum_eq_zero fun i _ => if_neg (by omega), zero_add, if_neg (by omega)]; rfl
  · rw [if_neg (by omega), add_zero, sum_eq_single j (fun i _ u => if_neg (by omega)) fun u => by simp at u; simp [g, u], if_pos (by omega)]; rfl
theorem d16 {A B : Rd} {v l o} (h : C.RRs [4, 4] v l [A, B] o) : A.P.length = 4 ∧ B.P.length = 4 ∧ ∀ F : ℕ → Q, TowerProofs.dot 16 (wt rad.P o.1) (fun j => F (sw j)) = ∑ a ∈ range 4, ∑ b ∈ range 4, C.D (g A.P a) * C.D (g B.P b) * F (b + 4 * a) := by
  obtain ⟨o, _⟩ := o; obtain ⟨e, -, -, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩ := h
  rename_i p q; obtain ⟨_, p⟩ := p; obtain ⟨_, q⟩ := q; cases e
  refine ⟨x.2.1, y.2.1, fun F => ?_⟩
  rw [TowerProofs.dot, show 16 = 4 * 4 from rfl, sum_split, sum_comm]
  refine sum_congr rfl fun a m => sum_congr rfl fun b n => ?_
  have m := mem_range.mp m; have n := mem_range.mp n
  simp only [wt, (x.2.2 a m).2, (y.2.2 b n).2, sw, show (a + 4 * b) % 4 = a by omega, show (a + 4 * b) / 4 = b by omega, Nat.mod_eq_of_lt n, mul_one, show a * 4 + b = b + 4 * a by omega]
theorem D_tw (a b : LV) (j n) (l : a.length = n) : C.D (NL.tw a b j) = ∑ i ∈ range n, C.D (g a i) * C.D (g b i) ^ 2 ^ j := by
  rw [NL.tw, D_ipk _ _ n (by omega)]; exact sum_congr rfl fun i _ => by by_cases u : i < b.length <;> simp [g, u]
theorem dprod (j) {L L0 : List Rd} {o o0} (a : List.Forall₂ C.RL1 L o) (b : List.Forall₂ C.RL1 L0 o0) (e : o.map (·.1) = o0.map (·.1)) :
    TowerProofs.dot (o.map (·.1)).prod (wt rad.P o) (fun y => wt rad.L o0 y ^ 2 ^ j) = (C.dl (List.zipWith (fun p q => NL.tw p.P q.L j) L L0)).prod := by
  induction a generalizing L0 o0 with
  | nil => cases b; simp [TowerProofs.dot, wt, dl]; cases e
  | @cons r x _ _ u _ ih =>
    obtain _ | ⟨v, b⟩ := b; cases e
    rename_i y _ _; obtain ⟨m, x⟩ := x; obtain ⟨_, y⟩ := y; injection e with e1 e2; cases e1
    rw [List.map_cons, List.prod_cons, dot_wt, List.zipWith_cons_cons, dl, List.map_cons, List.prod_cons, ← dl, ← ih b e2, D_tw _ _ _ _ u.2.1, TowerProofs.dot, TowerProofs.dot, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, sum_mul]; refine congrArg _ (sum_congr rfl fun d t => ?_)
    have t : d < m := mem_range.mp t
    rw [(u.2.2 d t).2, (v.2.2 d t).1, wt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt t, zero_add, mul_pow, mul_assoc]
theorem mu_D {s : NL} {v l U o} (r : C.RRs s.MU v l U o) {q : LV} {E : ℕ → Q} (e : ∀ u < 2 ^ s.cb, C.D (g q u) = E u) (e0 : s.cb = 0 → E 0 = 1) (j) (t : Tm) :
    TowerProofs.dot s.MU.prod (wt rad.P o.1) (fun u => C.D t * E u ^ 2 ^ j) = C.D (U.foldl (fun z r => z * NL.tw r.P q j) t) := by
  obtain ⟨o, _⟩ := o; obtain ⟨a, -, -, k⟩ := r
  unfold NL.MU at a ⊢; dsimp only at a k ⊢; split_ifs at a ⊢ with w
  · cases List.map_eq_nil_iff.1 a; cases k; simp [TowerProofs.dot, wt, e0 w]
  · obtain ⟨⟨_, x⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 a; obtain _ | ⟨k, _ | _⟩ := k
    rw [List.foldl_cons, List.foldl_nil, D_mul, D_tw _ _ _ _ k.2.1, mul_sum, List.prod_singleton]
    exact sum_congr rfl fun u m => by have m := mem_range.1 m; simp only [(k.2.2 u m).2, e u m, wt, Nat.mod_eq_of_lt m]; ring
end GadgetFirst
open GadgetFirst GeneratorTree in
attribute [local irreducible] bt tn sm ipk NL.tw in
theorem GeneratorTree.h1 (π : FamilyFormats.Par) {s : NL} (S : s.Sh) (ρ) : GeneratorTree.H1 π s ρ := by
  intro a v y0 m0 c0 L0 o0 v0 L o U oU y m c A B oA h mh ch b0 b1 b2 la ne g0 r0 r1 rU g1 x rA g2 z
  obtain ⟨n1, -⟩ := S.num
  obtain ⟨Z, z0, hZ⟩ : ∃ Z, 0 < Z ∧ s.ZN = 16 * Z := by unfold NL.ZN; split; exacts [⟨3, by omega, rfl⟩, ⟨2, by omega, rfl⟩]
  obtain ⟨n, hn⟩ : ∃ n, s.NI = s.cb + (7 + n) := ⟨s.NI - s.cb - 7, by omega⟩
  have pn : 2 ^ (s.NI - s.cb) = 128 * 2 ^ n := by rw [hn, Nat.add_sub_cancel_left, pow_add]; rfl
  obtain ⟨lA, lB, dd⟩ := d16 rA
  generalize hC : cx π ρ = C at *
  have pw : oU.2.2 = C.dl (a.pw ++ (L0 ++ L ++ U).flatMap (·.w)) := by rw [rU.2.2.1, r1.2.2.1, r0.2.2.1]; simp [dl]
  have hh : ∀ i < s.HH, GeneratorTree.dK mh i = C.D (g ((NL.R s.HH).map (ms h)) i) := fun i l => by rw [NL.R, g_map _ l, ← hC]; exact g2.ms (by omega)
  have bq := fun p q => bt_eq (C := C) (f := a.r.map fun y => [y + 1, y]) (F := eqP (C.dl a.r)) (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun _ _ => by simp [dl, add_comm])))) 7 p q
  rw [show btF (7 + 1) = bt by unfold bt; rfl, List.length_map, la] at bq
  have mu := mu_D rU (q := bt (a.r.map fun y => [y + 1, y]) 0 s.cb) (E := eqT ((C.dl a.r).take s.cb)) (fun u m => by
    have := ten_eq ((C.dl a.r).take s.cb) [] u
    rw [List.append_nil, ten, mul_one, List.length_take_of_le (by rw [dl_len]; omega), Nat.mod_eq_of_lt m, eqP, List.map_take] at this
    rw [(bq 0 s.cb (by omega) (by omega)).2 u m, ← this]; rfl) fun w => by simp [w, eqT]
  have sg : ∀ j < 16, TowerProofs.dot s.MU.prod (wt rad.P oU.1) (fun u => TowerProofs.dot 320 (wt rad.P o.1) (fun y => sgQ π c0 j * wt rad.L o0.1 y ^ 2 ^ j) * eqT ((C.dl a.r).take s.cb) u ^ 2 ^ j) =
      C.D (g ((sgT y0).zipIdx.map fun (x, j) => let f := List.zipWith (fun p q => NL.tw p.P q.L j) L L0; U.foldl (fun z r => z * NL.tw r.P (bt (a.r.map fun y => [y + 1, y]) 0 s.cb) j) (x * g f 0 * (g f 1 * g f 2) * g f 3)) j) := fun j l => by
    have e := dprod j r1.2.2.2 r0.2.2.2 (r1.1.trans r0.1.symm)
    have n : (List.zipWith (fun p q => NL.tw p.P q.L j) L L0).length = 4 := by
      have := congrArg List.length r1.1; have := congrArg List.length r0.1; have := r1.2.2.2.length_eq; have := r0.2.2.2.length_eq; simp at *; omega
    have q : C.D (g (sgT y0) j) = sgQ π c0 j := by
      rw [sgT, NL.R, g_map _ l, D_mul, g_map _ (by omega), g_map _ (by omega), sgQ, ← hC, ← g0.co (by omega), ← g0.co (by omega), Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (show j / 4 < 4 by omega)]
    rw [r1.1] at e
    rw [show ∀ F : Tm × ℕ → Tm, g ((sgT y0).zipIdx.map F) j = F (g (sgT y0) j, j) from fun F => by simp [g, sgT, NL.R, l]]
    refine Eq.trans (congrArg _ (funext fun u => congrArg (· * _) ?_)) (mu j _)
    simp only [TowerProofs.dot, mul_left_comm _ (sgQ π c0 j), ← mul_sum, D_mul, q] at e ⊢
    rw [show ∑ i ∈ range 320, _ = _ from e]
    generalize List.zipWith _ L L0 = f at n
    iterate 4 (obtain _ | ⟨_, f⟩ := f; · cases n)
    cases List.length_eq_zero_iff.mp (by simpa using n : f.length = 0)
    simp [dl, g]; ring
  replace bq := fun p q => bq (s.cb + p) (s.cb + q)
  simp only [Nat.add_sub_add_left, ← List.drop_drop, show (eqP (C.dl a.r)).drop s.cb = eqP ((C.dl a.r).drop s.cb) from List.map_drop.symm] at bq
  have lr : ((C.dl a.r).drop s.cb).length = 7 + n := by rw [List.length_drop, dl_len]; omega
  generalize (C.dl a.r).drop s.cb = r at bq lr ⊢
  have q0 := bq 0 2 (by omega) (by omega); have q1 := bq 2 4 (by omega) (by omega); have q2 := bq 4 7 (by omega) (by omega); have q3 := bq 7 (7 + n) (by omega) (by omega)
  rw [← hn, Nat.add_sub_cancel_left] at q3
  have lE : (eqP r).length = 7 + n := by simp [eqP, lr]
  simp only [c1T, show s.kd / 16 = s.HH from rfl, show s.ZN / 16 = Z by omega, min_eq_right n1.1, q2.1] at z
  generalize bt _ (s.cb + 0) _ = t0, bt _ (s.cb + 2) _ = t1, bt _ (s.cb + 4) _ = t2, bt _ (s.cb + 7) _ = t3 at q0 q1 q2 q3 z
  have eq : ∀ b < 4, ∀ p < 4, ∀ u < 8, ∀ i < 2 ^ n, eqT r (b + 4 * p + 16 * (u + 8 * i)) = C.D (g t0 b) * (C.D (g t1 p) * (C.D (g t2 u) * C.D (g t3 i))) := fun b e1 p e2 u e3 i e4 => by
    have := ten_eq r [] (b + 4 * p + 16 * (u + 8 * i))
    rw [List.append_nil, ten, mul_one, lr, Nat.mod_eq_of_lt (by rw [pow_add]; omega)] at this
    rw [← this, show b + 4 * p + 16 * (u + 8 * i) = b + 2 ^ 2 * (p + 2 ^ 2 * (u + 2 ^ 3 * i)) by omega, ten_add _ _ _ _ (by omega) e1, ten_add _ _ _ _ (by simp [lE]; omega) e2, ten_add _ _ _ _ (by simp [lE]; omega) e3,
      q0.2 b e1, q1.2 p e2, q2.2 u e3, q3.2 i e4, List.drop_drop, List.drop_drop, List.take_of_length_le (i := n) (by simp [lE])]; rfl
  have ls : ∀ F : Tm × ℕ → Tm, ((sgT y0).zipIdx.map F).length = 16 := fun F => by simp [sgT, NL.R]
  dsimp only at sg
  generalize hq : List.map _ (sgT y0).zipIdx = sq at z sg
  replace ls : sq.length = 16 := hq ▸ ls _
  rw [show (fun k => ∑ j ∈ range 16, TowerProofs.dot s.MU.prod (wt rad.P oU.1) (fun u => TowerProofs.dot 320 (wt rad.P o.1) (fun y => sgQ π c0 j * wt rad.L o0.1 y ^ 2 ^ j) * eqT ((C.dl a.r).take s.cb) u ^ 2 ^ j) * eqT r k ^ 2 ^ j) =
    fun k => ∑ j ∈ range 16, C.D (g sq j) * eqT r k ^ 2 ^ j from funext fun k => sum_congr rfl fun j m => by rw [sg j (mem_range.mp m)]]
  simp only [pw, lv_eq _ (List.append_ne_nil_of_left_ne_nil ne _) (show 0 < s.ZN by omega)]
  generalize List.replicate (s.ZN - 1) (0 : Tm) ++ _ = lv at z ⊢
  have lH : ((NL.R s.HH).map (ms h)).length = s.HH := by simp [NL.R]
  rw [sum_congr rfl fun i l => by rw [dd fun k => C.D (g lv (k + 16 * i)) + x * push (range (2 ^ (s.NI - s.cb))) (fun k => ∑ j ∈ range 16, C.D (g sq j) * eqT r k ^ 2 ^ j) (fun k => some (s.ZN + k)) (k + 16 * i), hh i (mem_range.mp l)]]
  generalize (NL.R s.HH).map (ms h) = H at z lH ⊢
  simp only [D_add, D_mul, D_fr, D_sm, List.map_cons, List.sum_cons, List.map_map, List.map_append, List.sum_append, Function.comp_def] at z
  rw [D_ipk _ _ s.HH (by omega), sum_idx fun x j => (t3.zipIdx.map fun y => C.D (ipk (t2.map (fr · j)) (H.drop (y.2 * 2 ^ (7 - 4) + Z))) * C.D y.1 ^ 2 ^ j).sum * (C.D x * C.D (NL.tw B.P t0 j) * C.D (NL.tw A.P t1 j)), ls] at z
  have e1 : ∀ i ∈ range s.HH, C.D (g ((NL.R s.HH).map fun i => ipk (tn A.P B.P) (lv.drop (16 * i))) i) * C.D (g H i) = (∑ p ∈ range 4, ∑ b ∈ range 4, C.D (g A.P p) * C.D (g B.P b) * C.D (g lv (b + 4 * p + 16 * i))) * C.D (g H i) := fun i l => by
    rw [NL.R, g_map _ (mem_range.mp l), D_ipk _ _ (4 * 4) (by rw [tn_len, lA, lB]; omega), sum_split]
    refine congrArg (· * _) (sum_congr rfl fun p _ => sum_congr rfl fun b u => ?_)
    have u := mem_range.mp u
    rw [D_tn _ lB (by omega), show (b + 4 * p) / 4 = p by omega, show (b + 4 * p) % 4 = b by omega]; simp [g, add_comm]
  have e2 : ∑ i ∈ range s.HH, (∑ p ∈ range 4, ∑ b ∈ range 4, C.D (g A.P p) * C.D (g B.P b) * push (range (2 ^ (s.NI - s.cb))) (fun k => ∑ j ∈ range 16, C.D (g sq j) * eqT r k ^ 2 ^ j) (fun k => some (s.ZN + k)) (b + 4 * p + 16 * i)) * C.D (g H i) =
      ∑ j ∈ range 16, (t3.zipIdx.map fun y => C.D (ipk (t2.map (fr · (0 + j))) (H.drop (y.2 * 2 ^ (7 - 4) + Z))) * C.D y.1 ^ 2 ^ (0 + j)).sum * (C.D (g sq j) * C.D (NL.tw B.P t0 (0 + j)) * C.D (NL.tw A.P t1 (0 + j))) := by
    rw [sum_subset (range_mono (show s.HH ≤ Z + 8 * 2 ^ n + s.HH by omega)) fun i _ u => by simp at u; simp [g, lH, u], sum_range_add, sum_eq_zero (s := range s.HH) fun i l => mul_eq_zero_of_left (sum_eq_zero fun p u => sum_eq_zero fun b w =>
      mul_eq_zero_of_right _ (sum_eq_zero fun k m => if_neg (by simp at m ⊢; omega))) _, add_zero, sum_range_add, sum_eq_zero (s := range Z) fun i l => mul_eq_zero_of_left (sum_eq_zero fun p u => sum_eq_zero fun b w =>
      mul_eq_zero_of_right _ (sum_eq_zero fun k _ => if_neg (by simp at *; omega))) _, zero_add, sum_split]
    rw [sum_congr rfl fun i e4 => sum_congr rfl fun u e3 => congrArg (· * _) (sum_congr rfl fun p e2 => sum_congr rfl fun b e1 => congrArg _ (show _ = ∑ j ∈ range 16, C.D (g sq j) * (C.D (g t0 b) * (C.D (g t1 p) * (C.D (g t2 u) * C.D (g t3 i)))) ^ 2 ^ j by
      rw [mem_range] at e1 e2 e3 e4
      rw [← eq b e1 p e2 u e3 i e4, push, sum_eq_single (b + 4 * p + 16 * (u + 8 * i)) (fun k _ n => if_neg (by simp; omega)) (fun n => by simp at n; omega), if_pos (by congr 1; omega)]))]
    have w : ∀ j i, C.D (ipk (t2.map (fr · j)) (H.drop (i * 2 ^ (7 - 4) + Z))) = ∑ u ∈ range 8, C.D (g t2 u) ^ 2 ^ j * C.D (g H (Z + (u + 8 * i))) := fun j i => by
      rw [D_ipk _ _ 8 (by simp [q2.1])]; exact sum_congr rfl fun u l => by
        have l : u < t2.length := q2.1 ▸ mem_range.mp l
        rw [show Z + (u + 8 * i) = i * 2 ^ (7 - 4) + Z + u by omega]; simp [g, l]
    simp only [zero_add, w]
    simp only [fun j => sum_idx (fun y i => (∑ u ∈ range 8, C.D (g t2 u) ^ 2 ^ j * C.D (g H (Z + (u + 8 * i)))) * C.D y ^ 2 ^ j) t3 0]
    simp only [zero_add, D_tw _ _ _ _ lA, D_tw _ _ _ _ lB, q3.1, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := range 16)]
    refine sum_congr rfl fun u _ => ?_
    simp only [mul_sum, sum_mul]
    rw [sum_comm (s := range 16)]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm (s := range 16)]
    exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by simp only [mul_pow]; ring
  rw [sum_congr rfl e1, ← e2] at z
  simp only [mul_add, sum_add_distrib, add_mul, mul_left_comm _ x, ← mul_sum, mul_assoc x]
  rw [rA.2.1, rU.2.1, r1.2.1, g1.ms (i := 0) (by omega), g1.ms (i := 1) (by omega), g1.ms (i := 2) (by omega), hC]
  refine c2 (Eq.trans ?_ z)
  simp only [dl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, x, hC]; ring
#print axioms GeneratorTree.h1
end TowerProofs.ReferenceVerifier
