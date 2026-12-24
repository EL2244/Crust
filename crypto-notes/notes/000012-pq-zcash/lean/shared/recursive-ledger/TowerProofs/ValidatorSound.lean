import TowerProofs.CircuitPrograms
import TowerProofs.LeafLaneSound
/-! Soundness of the validator for circuit-format programs. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace TowerProofs.KeccakPrograms
open TowerProofs.SlotProgramsModel
section sim
variable {V W : Type} [Cst V] [Cst W] {f : V → W} (hf : ∀ c, f (cst c) = cst c)
include hf
theorem gm (l : List V) (i) : g (l.map f) i = f (g l i) := g0 hf l i
theorem fm_sim (ts : List (Nat × V)) (c) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (fm ts c k) (fm (ts.map fun t => (t.1, f t.2)) c k') :=
  .op' (by simp only [Ins.map, List.map_map, Function.comp_def]) fun o => gm hf o 0 ▸ h _
theorem kc_sim (kf a) {k k'} (h : ∀ x y, Sim f (k x y) (k' (x.map f) (y.map f))) : Sim f (kc kf a k) (kc kf (a.map f) k') := .op' rfl fun y => by
  cases kf <;> simp only [gm hf, ← List.map_take]
  · iterate 4 refine fm_sim hf [_] _ fun _ => ?_
    exact h [_, _, _, _] _
  · iterate 4 refine fm_sim hf [_, _] _ fun _ => ?_
    exact h [_, _, _, _] _
theorem fill_sim {k k'} (h : ∀ x y, Sim f (k x y) (k' (x.map f) (y.map f))) : ∀ l a w, Sim f (fill l a w k) (fill l (a.map f) (w.map f) k')
  | [], _, _ => h ..
  | some c :: l, a, w => by have := fill_sim h l (a ++ [cst c]) w; rw [List.map_append, List.map_singleton, hf] at this; exact this
  | none :: l, a, w => .op' rfl fun o => by simpa only [List.map_append, List.map_cons, List.map_nil, gm hf] using fill_sim h l (a ++ [g o 0]) (w ++ [g o 0])
theorem tag_sim (p m) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (tag p m k) (tag (f p) m k') := .op' rfl fun o => by
  rw [gm hf]; refine fm_sim hf [_, _] _ fun _ => ?_; exact .op' rfl fun _ => h _
theorem nonce_sim (u t) {k k'} (h : Sim f k k') : Sim f (nonce u t k) (nonce (f u) t k') := by
  cases t; exact h
  rw [nonce, nonce]; refine fm_sim hf [_] _ fun _ => ?_; exact .op' rfl fun _ => h
theorem pb_sim (c i) {k k'} (h : Sim f k k') : Sim f (pb c i k) (pb (c.map f) i k') := .op' rfl fun x => .op' (by simp only [Ins.map, List.map_cons, List.map_nil, Prod.map, hf, gm hf]) fun _ => h
theorem chain_sim (kf tl t) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ n j w d, Sim f (chain kf tl t n j w d k) (chain kf tl (f t) n j (w.map f) (d.map f) k')
  | 0, _, _, _ => h _
  | n + 1, j, w, d => by
    rw [chain, chain]; refine fm_sim hf [_] _ fun u => ?_
    rw [← hf, ← List.map_replicate (f := f), ← List.map_append, ← List.map_append, ← List.map_take, List.length_map, ← List.map_drop, ← List.map_singleton (f := f), ← List.map_append]
    exact kc_sim hf _ _ fun x _ => chain_sim kf tl t h n _ _ x
theorem mx_sim (c o) {k k'} (h : ∀ x y, Sim f (k x y) (k' (f x) (f y))) : Sim f (mx c o k) (mx (c.map f) o k') := by
  simp only [mx, gm hf]; refine fm_sim hf [_, _, _, _] _ fun s => ?_; exact fm_sim hf [_, _] _ (h s)
theorem sel4_sim (a b c d e) {k k'} (h : Sim f k k') : Sim f (sel4 a b c d e k) (sel4 (f a) (f b) (c.map f) (d.map f) e k') := by
  refine mx_sim hf _ _ fun _ _ => .op' rfl fun y => ?_
  refine mx_sim hf _ _ fun _ _ => .op' rfl fun z => ?_
  simp only [gm hf]
  refine fm_sim hf [_, _] _ fun _ => .op' rfl fun s => ?_
  rw [gm hf]; refine fm_sim hf [_, _, _] _ fun _ => ?_; exact .op' rfl fun _ => h
theorem climb_sim (kf tl p) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ l d, Sim f (climb kf tl p l d k) (climb kf tl (f p) l (d.map f) k')
  | [], _ => h _
  | s :: l, d => inps_sim (fun c => by
    refine tag_sim hf _ _ fun t => ?_
    iterate 2 refine fm_sim hf [_] _ fun _ => ?_
    refine sel4_sim hf _ _ _ _ _ (sel4_sim hf _ _ _ _ _ ?_)
    rw [← hf, ← List.map_replicate (f := f), ← List.map_append, ← List.map_take, ← List.map_singleton (f := f), ← List.map_append]
    exact kc_sim hf _ _ fun x _ => climb_sim kf tl p h l x) _ []
theorem sel2_sim (b c d e) {k k'} (h : Sim f k k') : Sim f (sel2 b c d e k) (sel2 (f b) (c.map f) (d.map f) e k') := by
  refine mx_sim hf _ _ fun _ _ => ?_
  simp only [gm hf]; refine fm_sim hf [_, _, _] _ fun _ => ?_; exact .op' rfl fun _ => h
theorem top_sim (p b c d) {k k'} (h : Sim f k k') : Sim f (top p b c d k) (top (f p) b (c.map f) (d.map f) k') := by
  cases b
  · rw [top, top, ← List.map_drop, ← List.map_drop]; exact eq2_sim hf (eq2_sim hf h _ _) _ _
  · rw [top, top]; refine fm_sim hf [_] _ fun _ => ?_; exact sel2_sim hf _ _ _ _ (sel2_sim hf _ _ _ _ h)
theorem interp_sim (kf tl) : ∀ p (e : Array V) s, Sim f (interp kf tl p e s) (interp kf tl p (e.map f) ⟨s.st.map f, s.s0.map f, s.cap.map f⟩) := by
  have u : ∀ (e : Array V) r, (e.map f).getD r (cst 0) = f (e.getD r (cst 0)) := fun e r => by simp [Array.getD_eq_getD_getElem?, ← hf]
  have ap : ∀ (e : Array V) (o : List V), (e ++ o).map f = e.map f ++ o.map f := fun e o => by apply Array.ext'; simp
  intro p; induction p with
  | nil => intro e s; simpa only [interp, Array.toList_map] using Sim.ret (f := f) e.toList
  | cons i p ih =>
    intro e s
    cases i <;> rw [interp, interp]
    · exact .op' (by simp only [Ins.map_map, u]) fun o => ap e o ▸ ih _ s
    · exact fill_sim hf (fun a w => kc_sim hf _ _ fun d _ => by simpa only [List.map_append] using ih e ⟨d, d, s.cap ++ w⟩) _ _ []
    · simp only [gm hf]
      exact .op' rfl fun a => .op' rfl fun b => .op' rfl fun c => .op' rfl fun d => pb_sim hf _ _ <| pb_sim hf _ _ <| pb_sim hf _ _ <| pb_sim hf _ _ <| by simpa only [List.map_append, ap, List.map_take] using ih (e ++ s.cap.take _) ⟨a ++ b ++ c ++ d, a ++ b ++ c ++ d, s.cap⟩
    · exact fill_sim hf (fun a w => gm hf a tl ▸ nonce_sim hf _ _ <| kc_sim hf _ _ fun d y => by simpa only [ap] using ih (e ++ w ++ y) ⟨d, s.s0, s.cap⟩) _ _ []
    · exact .op' (by simp only [Ins.map, List.map_append, List.map_map, Function.comp_def, hf]) fun y => by simpa only [ap, List.map_take] using ih (e ++ y.take 25) s
    · rw [u, ← List.map_drop]
      refine inps_sim (fun w => ?_) _ []
      refine tag_sim hf _ _ fun t => ?_
      exact chain_sim hf _ _ _ (fun d => climb_sim hf _ _ _ (fun d => top_sim hf _ _ _ _ (ap e w ▸ ih _ s)) _ d) _ _ _ []
theorem start_sim (kf tl cid p) : Sim f (start kf tl cid p) (start kf tl cid p) := by
  simpa only [Array.map_empty, start, List.map_nil, List.map_map, Function.comp_def, hf] using interp_sim hf kf tl p #[] ⟨cid.map cst, [], []⟩
end sim
theorem apl_hi (m) (b : K) : Q.apl (fun i => if i < 64 then m (64 + i) else 0) (q2 b 0) 128 = Q.apl m (q2 0 b) 128 := by
  refine (apl_sum _ _ (64 + 64)).trans (Eq.trans ?_ (apl_sum _ _ (64 + 64)).symm)
  rw [Finset.sum_range_add, Finset.sum_range_add, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i m => ?_) (Finset.sum_congr rfl fun i m => ?_) <;> simp [bit_q2, Finset.mem_range.1 m]
theorem apl_lo (m) (b : K) : Q.apl (fun i => if i < 64 then m i else 0) (q2 b 0) 128 = Q.apl m (q2 b 0) 128 := by
  refine (apl_sum _ _ 128).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (apl_sum _ _ 128).symm)
  by_cases c : i < 64 <;> simp [bit_q2, c]
theorem ap_add (VT m x y) : ap VT m (x + y) = ap VT m x + ap VT m y := Q.apl_add ..
variable {P : Prog} {ln pub : Nat → K} {val : Nat → Q}
local notation "ww" => atom P.VT (place ln pub val)
theorem im_VT (m h i) (hh : h < 2) : (P.VT.getD (2 * m + h) #[]).getD i 0 = if i < 64 then (P.mp.getD m #[]).getD (64 * h + i) 0 else 0 := by
  simp only [Prog.VT, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]; split
  · simp only [Option.getD_some, Array.getElem?_extract, show (2 * m + h) / 2 = m by omega, show (2 * m + h) % 2 = h by omega]
    split <;> split <;> first | rfl | omega | (rw [Array.getElem?_eq_none (by omega)])
  · rw [Array.getElem?_eq_none (show P.mp.size ≤ m by omega)]; simp
section
variable (h0 : ∀ x, ap P.mp 0 x = x)
include h0
theorem lv_ok (m h) (hm : m < 2048) (hh : h < 2) : ∀ l, ev ww (lv (2 * m + h) l) = ap P.mp m (if h = 0 then q2 (xs ln l) 0 else q2 0 (xs ln l))
  | [] => by rw [xs, ite_self]; exact (Q.apl_zero ..).symm
  | x :: l => by
    have : ww (4096 * (4096 * x) + (2 * m + h) + 1) = ap P.mp m (if h = 0 then q2 (ln x) 0 else q2 0 (ln x)) := by
      rw [atom, if_neg (by omega), show (4096 * (4096 * x) + (2 * m + h) + 1 - 1) % 4096 = 2 * m + h by omega, place, if_pos (by omega), show (4096 * (4096 * x) + (2 * m + h) + 1 - 1) / 4096 / 4096 = x by omega, vw]
      obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
      · split
        · next c => rw [show m = 0 by omega, h0]; rfl
        · exact (Q.apl_congr (m' := fun i => if i < 64 then (P.mp.getD m #[]).getD i 0 else 0) _ _ fun i c => (im_VT m 0 i hh).trans (by simp)).trans (apl_lo (fun i => (P.mp.getD m #[]).getD i 0) _)
      · rw [if_neg (by omega), if_neg (by omega)]
        exact (Q.apl_congr (m' := fun i => if i < 64 then (P.mp.getD m #[]).getD (64 + i) 0 else 0) _ _ fun i c => im_VT m 1 i hh).trans (apl_hi (fun i => (P.mp.getD m #[]).getD i 0) _)
    rw [lv, List.map_cons, ev, ← lv, lv_ok m h hm hh l, this, one_mul, xs]
    rw [← ap_add]; split <;> rw [q2_add, BitVec.xor_self] <;> rfl
theorem lv0 (l) : ev ww (lv 0 l) = q2 (xs ln l) 0 := (lv_ok h0 0 0 (by omega) (by omega) l).trans (h0 _)
theorem lv1 (l) : ev ww (lv 1 l) = q2 0 (xs ln l) := (lv_ok h0 0 1 (by omega) (by omega) l).trans (h0 _)
theorem lane (c) : ev ww (lv 0 [c]) = q2 (ln c) 0 := by rw [lv0 h0]; simp [xs]
theorem half_ok : ∀ l : Fm, (∀ e ∈ l, e.1 = 0 ∨ e.2 = 1 ∧ (e.1 - 1) % 16777216 < 2) → ∃ a b, ev ww l = q2 a b ∧ ev ww (half 0 l) = q2 a 0 ∧ ev ww (half 1 l) = q2 b 0
  | [], _ => ⟨0, 0, rfl, rfl, rfl⟩
  | (n, c) :: l, h => by
    obtain ⟨a, b, x, y, z⟩ := half_ok l fun e m => h e (.tail _ m)
    by_cases e : n = 0
    · subst e; refine ⟨lo c ^^^ a, hi c ^^^ b, ?_⟩
      simp only [half, if_true, ev, x, y, z, atom, mul_one, one_ne_zero, if_false, q2_add, BitVec.xor_self]
      exact ⟨by rw [← q2_add]; exact congrArg (· + _) (Q.jn_hl c).symm, rfl, rfl⟩
    · obtain ⟨rfl, d⟩ := (h _ (.head _)).resolve_left e
      have u := lane (ln := ln) (pub := pub) (val := val) h0 ((n - 1) / 16777216); have v := lv1 (ln := ln) (pub := pub) (val := val) h0 [(n - 1) / 16777216]
      simp only [lv, List.map_cons, List.map_nil, ev, add_zero, xs, one_mul] at u v d
      by_cases t : n % 4096 = 1
      · rw [show 4096 * (4096 * ((n - 1) / 16777216)) + 1 = n by omega] at u
        exact ⟨ln ((n - 1) / 16777216) ^^^ a, b, by simp [ev, x, u, q2_add], by simp [half, e, t, ev, y, u, q2_add], by simp [half, e, t, z]⟩
      · rw [show 4096 * (4096 * ((n - 1) / 16777216)) + 1 = n - 1 by omega] at u; rw [show 4096 * (4096 * ((n - 1) / 16777216)) + 1 + 1 = n by omega] at v
        exact ⟨a, ln ((n - 1) / 16777216) ^^^ b, by simp [ev, x, v, q2_add], by simp [half, e, t, y], by simp [half, e, show n % 4096 = 2 by omega, ev, z, u, q2_add]⟩
variable (s : P.Sat ln pub val)
include s
theorem fw_ok (i) : ev ww (P.fw i) = val i := by
  have d : ev ww (pl (4096 * i + 1)) = val i := by rw [ev_pl, place, if_neg (by omega), if_pos (by omega)]; congr 1; omega
  unfold Prog.fw; split
  · next m a b e =>
    split
    · next c => rw [s.1 i _ e, ev_append, lv_ok h0 m 1 c (by omega), ← Nat.add_zero (2 * m), lv_ok h0 m 0 c (by omega), ← ap_add]; simp [q2_add, wv]
    · exact d
  · next k e =>
    split
    · rw [s.1 i _ e, ev_pl, place, if_neg (by omega), if_neg (by omega), if_neg (by omega), show (53 + k) % 4096 - 53 = k by omega]; rfl
    · exact d
  · exact d
theorem row_ok (i) : (P.row i).v ww = val i := by
  unfold Prog.row; split
  · next c ls ps e =>
    rw [s.1 i _ e, wv, Row.v, List.map_map]; clear e; congr 1
    · induction ls with
      | nil => simp [ev, atom, dotV]
      | cons t l ih => simp only [List.flatMap_cons, List.map_cons, ev, ev_append, ev_scale, fw_ok h0 s, dotV] at ih ⊢; rw [← ih]; ring
    · simp [Function.comp_def, Prod.map, fw_ok h0 s]
  · exact fw_ok h0 s i
theorem lrow_ok {o i} (h : ev ww o = val i) : ∀ r ∈ P.lrow o i, r.v ww = 0 := by
  have a : ∀ t : Nat × Nat, t.2 < 2 ^ 20 → ev ww (pa t) = ev ww (P.fw t.1) * ev ww (P.fw t.2) := fun t c => by
    rw [pa, ev_pl, place, if_neg (by omega), if_neg (by omega), if_pos (by omega), fw_ok h0 s, fw_ok h0 s]; congr 2 <;> omega
  unfold Prog.lrow; split
  · next c ls ps e =>
    split
    · next b =>
      simp only [List.all_eq_true, decide_eq_true_eq] at b
      refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun t m => by rw [nrm_val rfl]; exact CharTwo.add_eq_zero.2 (a t (b t m)).symm⟩
      rw [nrm_val rfl]; show ev _ (_ ++ _) = 0
      rw [ev_append, h, ← row_ok h0 s i, CharTwo.add_eq_zero, ev_append, Row.v]
      have : (P.row i).ps = ps.map (Prod.map P.fw P.fw) := by rw [Prog.row, e]
      rw [this]; generalize ev _ (P.row i).c = y; clear this e
      induction ps with
      | nil => exact (add_zero _).symm
      | cons t l ih => rw [List.flatMap_cons, ev_append, a t (b t (.head _)), add_left_comm, ← ih fun t m => b t (.tail _ m)]; rfl
    · nofun
  · nofun
theorem tb_ok : Ok (fun _ => True) P.tb (fun _ _ => 0) (fun i => q2 (pub (i - 1)) 0) (place ln pub val) := by
  refine ⟨fun r m => ?_, nofun, fun c i a b => ?_, nofun⟩
  · simp only [Prog.tb, List.mem_toArray, List.mem_append, List.mem_map, List.mem_flatMap] at m ⊢
    rcases m with (⟨i, -, rfl⟩ | ⟨q, m, n⟩) | ⟨i, -, m⟩ | ⟨i, n, m⟩
    rotate_left 2; exact lrow_ok h0 s (fw_ok h0 s i) _ m; exact lrow_ok (o := []) h0 s (s.2.1 i n).symm _ m
    · rw [nrm_val rfl, Row.v, ev_append, dotV_add, fw_ok h0 s]; exact CharTwo.add_eq_zero.2 (row_ok h0 s i).symm
    · have z : q.v ww = 0 := by
        rcases m with ⟨i, m, rfl⟩ | ⟨x, m, rfl⟩ <;> rw [nrm_val rfl]
        · exact (row_ok h0 s i).trans (s.2.1 i m)
        · simp only [Row.v, List.map_nil, dotV, ev, ev_append, lv0 h0, lv1 h0, q2_add, ← s.2.2 x m, atom, if_true, mul_one]; simp; rfl
      unfold split at n; split at n
      · next c =>
        obtain ⟨a, b, x, y, u⟩ := half_ok (ln := ln) (pub := pub) (val := val) h0 q.c (by simpa using c.2)
        have t : q2 a b = q2 0 0 := by rw [Row.v, c.1] at z; exact x.symm.trans z
        have ta := congrArg lo t; have tb := congrArg hi t
        simp only [lo, hi, lo_q2, hi_q2] at ta tb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at n
        rcases n with rfl | rfl | rfl
        exacts [z, (nrm_val rfl _ _).trans (y.trans (by rw [ta]; rfl)), (nrm_val rfl _ _).trans (u.trans (by rw [tb]; rfl))]
      · cases List.mem_singleton.1 n; exact z
  · rw [place, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 2; omega
theorem symK_ok {B e c} (hB : ∀ c < P.ncall, B (gate ln c)) (i : Ins Fm) (t : (symK P.ncall P.tb e c i).2.2 = true) (r : ∀ r ∈ (symK P.ncall P.tb e c i).2.1, r.v ww = 0) {k p a}
    (n : OP.Runs B (nat ⟨P.VT, fun _ _ => 0, fun i => q2 (pub (i - 1)) 0⟩ (k ((symK P.ncall P.tb e c i).1.map (ev ww))) p) a) :
    OP.Runs B (nat ⟨P.VT, fun _ _ => 0, fun i => q2 (pub (i - 1)) 0⟩ (.op (i.map (ev ww)) k) (rdK ln c i ++ p)) a := by
  cases i
  case inp => simp only [symK, List.map_cons, List.map_nil, lane h0] at n; exact n
  case mux x _ _ =>
    simp only [symK, List.map_cons, List.map_nil, lane h0, List.forall_mem_singleton, Row.v, dotV, ev_append, lv1 h0, q2_add, CharTwo.add_eq_zero] at n r
    simp only [Ins.map, nat, r, lo, hi, lo_q2, hi_q2, xs, rdK]; simpa using n
  case call x =>
    simp only [symK, List.map_append, List.map_map, List.map_ofFn, Function.comp_def, lane h0, List.forall_mem_map, Row.v, List.map_nil, dotV, ev_append, CharTwo.add_eq_zero, List.mem_range, decide_eq_true_eq] at n r t
    have : mkS (x.map (ev ww)) = (gate ln c).1 := funext fun j => by
      have : (x.map (ev ww)).getD j 0 = ev ww (x.getD j []) := by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases x[j.1]? <;> rfl
      rw [mkS, this, r _ j.2]; exact lo_q2 ..
    simp only [Ins.map, nat, this]
    exact .ask (y := (gate ln c).2) (hB c t) n
  all_goals
    have := symI_ok (tb_ok h0 s) _ t r (k := .ret) (p := []) .ret
    simp only [Ins.map, rdW, List.nil_append, SlotProgramsModel.nat, nat, rdK, show P.tb.VT = P.VT from rfl] at this ⊢
    generalize arith _ _ = o at this ⊢
    cases o with
    | none => cases this
    | some o => cases this; exact n
theorem sym_ok {σ B} {A : Adv σ} (hB : ∀ c < P.ncall, B (gate ln c)) {p q} (S : Sim (ev ww) p q) :
    ∀ t a t', sym P.ncall P.tb A p t = some (a, t') → OP.Runs B (nat ⟨P.VT, fun _ _ => 0, fun i => q2 (pub (i - 1)) 0⟩ q (tapes P.ncall P.tb A ln p t)) (some (a.map (ev ww))) := by
  induction S with
  | ret a => intro s a s' h; cases h; exact .ret
  | op i k k' _ ih =>
    intro t a s' h
    rw [sym] at h; rw [tapes]
    cases e : stepS P.ncall P.tb A t i with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      have n := ih _ _ _ _ h
      simp only [stepS] at e; split at e
      · next c =>
        simp only [Bool.and_eq_true, List.all_eq_true, List.forall_mem_map, decide_eq_true_eq] at c
        cases e
        exact symK_ok h0 s hB i c.1 (fun r m => (nrm_val rfl _ _).symm.trans ((tb_ok h0 s).R _ (Array.mem_of_getElem? (c.2 r m)))) n
      · cases e
end
/-- circuit => check for circuit-format programs, over any log that holds the pairs of the call slots. -/
theorem check_sound {σ} {A : Adv σ} {t kf tl cid v} (h : check P A t (start kf tl cid v) = true) (s : P.Sat ln pub val) (B : KeccakPerm.S × KeccakPerm.S → Prop) (hB : ∀ c < P.ncall, B (gate ln c)) :
    ∃ a, OP.Runs B (nat ⟨P.VT, fun _ _ => 0, fun i => q2 (pub (i - 1)) 0⟩ (start kf tl cid v) (tapes P.ncall P.tb A ln (start kf tl cid v) t)) (some a) := by
  simp only [check, Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨wf, a, e⟩ := h
  exact ⟨_, sym_ok (fun x => (Q.apl_congr x _ wf).trans (Q.apl_id x)) s hB (start_sim (fun c => by simp [cst, ev, atom]) ..) t a.1 a.2 e⟩
#print axioms check_sound
end TowerProofs.KeccakPrograms
