import TowerProofs.SlotPrograms
import TowerProofs.ProgramField
import TowerProofs.Blake3GateRows
/-! Soundness of the validator for slot-form programs. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace TowerProofs.SlotProgramsModel
open TowerProofs.Rows
section sim
variable {V W : Type} [Cst V] [Cst W] (f : V → W)
inductive Sim : PG V → PG W → Prop
  | ret (a) : Sim (.ret a) (.ret (a.map f))
  | op (i k k') : (∀ o, Sim (k o) (k' (o.map f))) → Sim (.op i k) (.op (i.map f) k')
variable {f}
theorem Sim.op' {i j k k'} (e : i.map f = j) (h : ∀ o, Sim f (k o) (k' (o.map f))) : Sim f (.op i k) (.op j k') := e ▸ .op i k k' h
theorem inps_sim {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ n acc, Sim f (inps n acc k) (inps n (acc.map f) k')
  | 0, _ => h _
  | n + 1, acc => .op' rfl fun o => List.map_append ▸ inps_sim h n (acc ++ o)
theorem gd (l : List (List V)) (i) : (l.map (List.map f)).getD i [] = (l.getD i []).map f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
theorem Ins.map_map {U} (g : U → V) (i : Ins U) : (i.map g).map f = i.map fun x => f (g x) := by
  cases i <;> simp [Ins.map, Function.comp_def, Prod.map]
variable (hf : ∀ c, f (cst c) = cst c)
include hf
theorem g0 (l : List V) (i) : (l.map f).getD i (cst 0) = f (l.getD i (cst 0)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, ← hf, Option.getD_map]
theorem chain_sim (t) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ n i l cv, Sim f (chain t n i l cv k) (chain t n i (l.map f) (cv.map f) k')
  | 0, _, _, _ => h _
  | n + 1, i, l, cv => .op' (by simp only [Ins.map, List.map_cons, List.map_take, g0 hf]) fun o => by
    simpa only [List.map_take, List.map_drop] using chain_sim t h n (i + 1) (l.drop 4) (o.take 2)
theorem keyed_sim (t fd c m) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : Sim f (keyed t fd c m k) (keyed t (f fd.1, f fd.2) c (m.map f) k') :=
  .op' rfl fun o => .op' (by simp only [Ins.map, List.map_cons, g0 hf]) h
theorem squeeze_sim (t fd st) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ l acc, Sim f (squeeze t fd st l acc k) (squeeze t (f fd.1, f fd.2) (st.map f) l (acc.map f) k')
  | [], _ => h _
  | q :: l, acc => keyed_sim hf _ _ _ _ fun o => List.map_append ▸ squeeze_sim t fd st h l (acc ++ o)
theorem climb_sim (t) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ l cur, Sim f (climb t l cur k) (climb t (l.map fun s => (f s.1, f s.2.1, f s.2.2)) (cur.map f) k')
  | [], _ => h _
  | s :: l, cur => .op' (by simp only [Ins.map, g0 hf]) fun m => .op' rfl fun o => List.map_take ▸ climb_sim t h l (o.take 2)
theorem cols_sim (r nb) {k k'} (h : ∀ x y, Sim f (k x y) (k' (x.map f) (y.map (List.map f)))) : ∀ l acc es,
    Sim f (cols r nb l acc es k) (cols r nb (l.map (.map f)) (acc.map f) (es.map (List.map f)) k')
  | [], _, _ => h ..
  | q :: l, acc, es => inps_sim (fun w => chain_sim hf _ (fun d => climb_sim hf _ (fun d => by
      simpa only [List.map_append, List.map_cons, List.map_nil] using cols_sim r nb h l (acc ++ w) (es ++ [d])) _ _) _ _ _ [q.k0, q.k1]) _ []
theorem layer_sim (t fd) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map (List.map f)))) : ∀ l v acc, Sim f (layer t fd l v acc k) (layer t (f fd.1, f fd.2) l (v.map (List.map f)) (acc.map (List.map f)) k')
  | [], _, _ => h _
  | q :: l, v, acc => by
    simp only [layer, gd, g0 hf]
    refine keyed_sim hf _ _ _ [_, _, _, _] fun o => ?_
    simpa only [List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_drop] using layer_sim t fd h l (v.drop 2) (acc ++ [o.take 2])
theorem top_sim (t fd) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map (List.map (List.map f))))) : ∀ l ls, Sim f (top t fd l ls k) (top t (f fd.1, f fd.2) l (ls.map (List.map (List.map f))) k')
  | [], _ => h _
  | q :: l, ls => by
    rw [top, top, show (ls.map (List.map (List.map f))).headD [] = (ls.headD []).map (List.map f) by cases ls <;> rfl]
    exact layer_sim hf t fd (fun v => top_sim t fd h l (v :: ls)) _ _ []
theorem eq2_sim {k k'} (h : Sim f k k') (a b) : Sim f (eq2 a b k) (eq2 (a.map f) (b.map f) k') :=
  .op' (by simp only [Ins.map, List.map_cons, List.map_nil, Prod.map, hf, g0 hf]) fun _ => .op' (by simp only [Ins.map, List.map_cons, List.map_nil, Prod.map, hf, g0 hf]) fun _ => h
theorem ties_sim (ls) {k k'} (h : Sim f k k') : ∀ l es, Sim f (ties ls l es k) (ties (ls.map (List.map (List.map f))) l (es.map (List.map f)) k')
  | [], _ => h
  | _ :: _, [] => h
  | q :: l, d :: es => by
    have : (ls.map (List.map (List.map f))).getD q.1 [] = (ls.getD q.1 []).map (List.map f) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ls[q.1]? <;> rfl
    rw [List.map_cons, ties, ties, this, gd]; exact eq2_sim hf (ties_sim ls h l es) _ _
def Tr.map (f : V → W) (s : Tr V) : Tr W := ⟨s.rank, s.first, (f s.fd.1, f s.fd.2), s.out.map f, s.S.map f, s.D.map f, s.st.map f, s.pe.map f, s.roots.map (List.map f)⟩
theorem dig_sim (r w) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : Sim f (dig r w k) (dig r (w.map f) k') := by
  rw [dig, dig, List.length_map, ← hf, ← hf, ← hf]; exact .op' rfl fun _ => chain_sim hf _ h _ _ _ [_, _]
theorem interp_sim {κ κ'} (hκ : ∀ e, Sim f (κ e) (κ' (e.map f))) : ∀ p (e : Array V) s, Sim f (interp κ p e s) (interp κ' p (e.map f) (s.map f)) := by
  have g : ∀ (e : Array V) r, (e.map f).getD r (cst 0) = f (e.getD r (cst 0)) := fun e r => by simp [Array.getD_eq_getD_getElem?, ← hf]
  have ap : ∀ (e : Array V) (o : List V), (e ++ o).map f = e.map f ++ o.map f := fun e o => by apply Array.ext'; simp
  intro p; induction p with
  | nil => exact fun e _ => hκ e
  | cons i p ih =>
    intro e s
    have r : ∀ l : List Nat, (l.map fun r => (e.map f).getD r (cst 0)) = (l.map (e.getD · (cst 0))).map f := fun l => by simp only [g, List.map_map, Function.comp_def]
    cases i <;> rw [interp, interp]
    · exact .op' (by simp only [Ins.map_map, g]) fun o => ap e o ▸ ih _ s
    · rw [r]; exact dig_sim hf _ _ fun d => ap e d ▸ ih _ s
    · next n fd par ws =>
      simp only [r]; simp only [g]
      exact dig_sim hf _ _ fun d => by
        simpa only [List.map_cons, List.map_nil, Tr.map, ap, List.map_toArray] using ih (par.map (e.getD · (cst 0))).toArray ⟨n, true, (e.getD fd.1 (cst 0), e.getD fd.2 (cst 0)), e ++ d, ws.map (e.getD · (cst 0)), d, [e.getD fd.1 (cst 0), e.getD fd.2 (cst 0)], [], []⟩
    · exact ap s.out s.st ▸ ih _ s
    · exact .op' rfl fun o => by simpa only [Tr.map, ap, List.map_append] using ih (e ++ o) { s with pe := s.pe ++ o }
    · exact inps_sim (fun o => by simpa only [Tr.map, List.map_append, List.map_cons, List.map_nil] using ih e { s with pe := s.pe ++ o, roots := s.roots ++ [o] }) _ []
    · next n => simpa only [Tr.map, List.map_append, List.map_map, Function.comp_def, hf] using ih e { s with pe := s.pe ++ n.map cst }
    · simpa only [Tr.map, ap, List.map_append, List.map_cons, List.map_nil] using ih (e ++ s.S) { s with pe := s.pe ++ s.D, roots := s.roots ++ [s.D] }
    · simp only [show (s.map f).pe.length = s.pe.length from List.length_map _]
      refine chain_sim hf _ (fun st => .op' (by simp only [Ins.map, List.map_drop, List.map_cons, g0 hf]; rfl) fun o => ?_) _ _ _ _
      rw [← List.map_take, ← List.map_drop]
      exact squeeze_sim hf _ _ _ (fun c => by simpa only [Tr.map, ap, List.map_nil] using ih (e ++ c) { s with first := false, st := o.take 2, pe := [] }) _ _
    · next l nb qs tk =>
      rw [show qs.map (Qy.map fun r => (e.map f).getD r (cst 0)) = (qs.map (Qy.map (e.getD · (cst 0)))).map (.map f) by simp only [g, List.map_map, Function.comp_def, Qy.map]; rfl,
        show (s.map f).roots = s.roots.map (List.map f) from rfl, gd]
      refine cols_sim hf _ _ (fun w es => ?_) _ [] []
      rw [← List.map_take]
      exact top_sim hf _ _ (fun ls => ties_sim hf ls (ap e w ▸ ih _ s) _ (_ :: es)) _ [_]
theorem start_sim (p) : Sim f (start p) (start p) := by simpa only [Array.map_empty, start, Tr.map, List.map_nil, hf] using interp_sim hf (κ' := fun e => .ret e.toList) (fun e => by simpa only [Array.toList_map] using Sim.ret (f := f) e.toList) p #[] ⟨0, false, (cst 0, cst 0), #[], [], [], [], [], []⟩
end sim
variable {w : Nat → Q}
theorem ev_append : ∀ a b, ev w (a ++ b) = ev w a + ev w b
  | [], b => (zero_add _).symm
  | e :: a, b => by rw [List.cons_append, ev, ev, ev_append a b, add_assoc]
theorem ev_scale (k) : ∀ a, ev w (scale k a) = k * ev w a
  | [] => (mul_zero _).symm
  | e :: a => by rw [scale, List.map_cons, ev, ev, ← scale, ev_scale k a]; ring
theorem ev_one (n) : ev w [(n, 1)] = w n := by simp [ev]
theorem ev_perm {a b} (h : a.Perm b) : ev w a = ev w b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [ev, ev, ih]
  | swap => simp only [ev]; ring
  | trans _ _ a b => exact a.trans b
theorem ev_merge : ∀ l e, ev w (merge e l) = ev w (e :: l)
  | [], e => by unfold merge; split <;> simp_all [ev]
  | f :: l, e => by
    unfold merge; split
    · next h => rw [ev_merge l]; simp only [ev, h]; ring
    · split
      · next h => rw [ev_merge l, ev.eq_2 w e, h]; simp
      · rw [ev, ev_merge l, ← ev]
theorem ev_nf (l) : ev w (nf l) = ev w l := by
  rw [← ev_perm (List.mergeSort_perm l fun a b => a.1 ≤ b.1)]; unfold nf; split
  · next h => rw [h]
  · next h => rw [h, ev_merge]
def Row.v (w : Nat → Q) (r : Row) : Q := dotV (ev w r.c) (r.ps.map (Prod.map (ev w) (ev w)))
theorem dotV_add (a c) : ∀ ps, dotV (a + c) ps = a + dotV c ps
  | [] => rfl
  | p :: ps => by rw [dotV, dotV, dotV_add a c ps]; ring
theorem nrm_val (h1 : w 0 = 1) : ∀ ps c, (nrm ps c).v w = Row.v w ⟨ps, c⟩
  | [], c => ev_nf c
  | p :: ps, c => by
    have k : ∀ k, ev w [(0, k)] = k := fun k => by simp [ev, h1]
    show _ = ev w p.1 * ev w p.2 + Row.v w ⟨ps, c⟩
    rw [nrm, ← ev_nf p.1, ← ev_nf p.2]; split
    · next a => rw [a, nrm_val h1 ps]; simp [ev]
    · next a _ => rw [a, nrm_val h1 ps]; simp [ev]
    · next a _ => rw [a, nrm_val h1 ps, k, Row.v, ev_append, ev_scale, dotV_add]; rfl
    · next a _ _ => rw [a, nrm_val h1 ps, k, Row.v, ev_append, ev_scale, dotV_add, mul_comm]; rfl
    · rw [← nrm_val h1 ps]; split
      · rfl
      · rw [mul_comm]; rfl
variable {VT : Array (Array Q)}
theorem vw_add (v x y) : vw VT v (x + y) = vw VT v x + vw VT v y := by unfold vw; split; rfl; exact Q.apl_add ..
theorem vw_zero (v) : vw VT v 0 = 0 := by unfold vw; split; rfl; exact Q.apl_zero ..
theorem ev_pl (n) : ev (atom VT w) (pl n) = w n := by
  rw [pl, ev_one, atom, if_neg (by omega), vw, if_pos (by omega)]; congr 1; omega
theorem view_ok (c v) : ∀ l : Fm, v = 0 ∨ v < 4096 ∧ plain l = true → ev (atom VT w) (l.map fun e => (e.1 + v, c * e.2)) = c * vw VT v (ev (atom VT w) l)
  | [], _ => by rw [ev, vw_zero, mul_zero]; rfl
  | e :: l, h => by
    simp only [plain, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, ev, ev, vw_add, view_ok c v l (h.imp_right fun h => ⟨h.1, h.2.2⟩), mul_add, mul_assoc]; congr 2
    rcases h with rfl | h
    · rfl
    · rw [h.2.1.2, one_mul, one_mul, atom, atom, if_neg (by omega), if_neg (by omega), show (e.1 - 1) % 4096 = 0 by omega]; congr 1
      · simp only; omega
      · show w _ = w _; congr 1; simp only; omega
theorem form_ok (k) : ∀ ts : List (Q × Nat × Fm), (∀ t ∈ ts, t.2.1 = 0 ∨ t.2.1 < 4096 ∧ plain t.2.2 = true) → ev (atom VT w) (formL k ts) = formV VT k (ts.map fun t => (t.1, t.2.1, ev (atom VT w) t.2.2))
  | [], _ => by simp [formL, formV, ev, atom]
  | t :: l, h => by rw [formL, ev_append, view_ok _ _ _ (h t (by simp)), form_ok k l fun t m => h t (List.mem_cons_of_mem _ m)]; rfl
theorem ev_zero {c} (z : w c = 0) : ∀ l : Fm, (∀ t ∈ l, t.1 ≠ 0 ∧ (t.1 - 1) / 4096 = c) → ev (atom VT w) l = 0
  | [], _ => rfl
  | t :: l, h => by
    have := h t (by simp)
    rw [ev, ev_zero z l fun t m => h t (List.mem_cons_of_mem _ m), atom, if_neg this.1, this.2, z, vw_zero, mul_zero, add_zero]
theorem bit_ok {b} (h : isBit VT b = true) : ev (atom VT w) b = 0 ∨ ev (atom VT w) b = 1 := by
  simp only [isBit, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  rw [h.1.1.1, ev_one, atom, if_neg h.1.1.2, vw, if_neg h.1.2]
  refine Q.apl_bool _ _ fun i _ => ?_
  rw [Array.getD_eq_getD_getElem?]; cases e : (VT.getD ((hd b - 1) % 4096) #[])[i]? with
  | none => exact .inl rfl
  | some x => exact h.2 x (Array.mem_of_getElem? e)
structure Ok (B : In × Out → Prop) (τ : Tb) (tv : Nat → List (List Q) → Q) (x w : Nat → Q) : Prop where
  R : ∀ r ∈ τ.R, r.v (atom τ.VT w) = 0
  C : ∀ c ∈ τ.C, ev (atom τ.VT w) c.2.2 = tv c.1 (c.2.1.map (List.map (ev (atom τ.VT w))))
  X : ∀ c i, 0 < i → i < 4000 → w (c * 4096 + 52 + i) = x i
  L : ∀ c d, τ.ct[ctq τ.inb c]? = some d → let g := fun j => w (c / 2 * 4096 + 2 * j + c % 2); let z : In := ⟨d2 (g 0) (g 1), d, d2 (g 2) (g 3), d2 (g 4) (g 5)⟩
    ∃ y, B (z, y) ∧ out4 z y = [g 6 + g 8, g 7 + g 9, g 8 + g 0, g 9 + g 1]
theorem symI_ok {B τ tv x e c} (O : Ok B τ tv x w) (i : Ins Fm) (s : (symI τ e c i).2.2 = true) (r : ∀ r ∈ (symI τ e c i).2.1, r.v (atom τ.VT w) = 0) {k p a}
    (n : OP.Runs B (nat ⟨τ.VT, tv, x⟩ (k ((symI τ e c i).1.map (ev (atom τ.VT w)))) p) a) :
    OP.Runs B (nat ⟨τ.VT, tv, x⟩ (.op (i.map (ev (atom τ.VT w))) k) (rdW (atom τ.VT w) e i ++ p)) a := by
  have h1 : ev (atom τ.VT w) [(0, 1)] = 1 := ev_one _
  cases i <;> simp only [symI, List.forall_mem_cons, Row.v, ev_append, dotV, dotV_add, Prod.map, List.map_cons, List.map_nil, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at s r n <;>
    simp only [Ins.map, rdW, nat, arith, List.nil_append]
  · rw [ev_nf, form_ok _ _ s] at n; exact n
  · rw [CharTwo.add_eq_zero.1 r.1] at n; exact n
  · rw [if_pos r.1]; exact n
  · next a b =>
    have q := CharTwo.add_eq_zero.1 r.1
    have : ev (atom τ.VT w) b ≠ 0 := fun z => by
      rw [z, mul_zero] at q
      by_cases u : a = [(0, 1)]
      · rw [u, h1] at q; exact zero_ne_one q
      · have s := s.resolve_left u
        have := r.2 _ (by rw [if_neg u]; exact List.mem_singleton.2 rfl)
        rw [s.1, ev_pl] at q
        simp only [List.map_cons, List.map_nil, dotV, Prod.map, ev_zero q.symm _ s.2, h1, mul_zero, zero_add] at this
        exact one_ne_zero this
    rw [if_neg this, ← q, mul_inv_cancel_right₀ this]; exact n
  · split at s
    · next y m =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at s
      have := O.C y (Array.mem_of_getElem? m)
      rw [s.1.1, s.1.2, s.2] at this; rw [← this]; exact n
    · cases s
  · rw [ev_pl, O.X _ _ s.1 s.2] at n; exact n
  · exact n
  · next b u v =>
    have hb : ev (atom τ.VT w) b = 0 ∨ ev (atom τ.VT w) b = 1 := by
      by_cases q : isBit τ.VT b = true
      · exact bit_ok q
      · have := r.2.2 _ (by rw [if_neg q]; exact List.mem_singleton.2 rfl)
        simp only [List.map_cons, List.map_nil, dotV, Prod.map] at this; grind
    have r1 := r.1; have r2 := r.2.1
    rcases hb with hb | hb <;> rw [hb] at r1 r2 ⊢
    · rw [show ev (atom τ.VT w) u = ev (atom τ.VT w) (e 0) by grind, show ev (atom τ.VT w) v = ev (atom τ.VT w) (e 1) by grind]; exact n
    · rw [show ev (atom τ.VT w) u = ev (atom τ.VT w) (e 2) by grind, show ev (atom τ.VT w) v = ev (atom τ.VT w) (e 3) by grind]; exact n
  · next t lf u =>
    obtain ⟨y, m, o⟩ := O.L c _ s
    have g : ∀ j, (u.map (ev (atom τ.VT w))).getD j 0 = ev (atom τ.VT w) (u.getD j []) := fun j => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases u[j]? <;> rfl
    simp only [cw, ev_pl, CharTwo.add_eq_zero] at r n
    simp only [mkIn, g, r]
    exact .ask m (o ▸ n)
theorem sym_ok {σ B τ tv x} {A : Adv σ} (O : Ok B τ tv x w) {p q} (S : Sim (ev (atom τ.VT w)) p q) :
    ∀ s a s', sym τ A p s = some (a, s') → OP.Runs B (nat ⟨τ.VT, tv, x⟩ q (tapes τ A (atom τ.VT w) p s)) (some (a.map (ev (atom τ.VT w)))) := by
  induction S with
  | ret a => intro s a s' h; cases h; exact .ret
  | op i k k' _ ih =>
    intro s a s' h
    rw [sym] at h; rw [tapes]
    cases e : stepS τ A s i with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      have n := ih _ _ _ _ h
      simp only [stepS] at e; split at e
      · next c =>
        simp only [Bool.and_eq_true, List.all_eq_true, List.forall_mem_map, decide_eq_true_eq] at c
        cases e
        exact symI_ok O i c.1 (fun r m => (nrm_val rfl _ _).symm.trans (O.R _ (Array.mem_of_getElem? (c.2 r m)))) n
      · cases e
theorem tr_ok (h0 : ∀ x, ap VT 0 x = x) (h1 : ∀ n, n % 4096 = 52 → w n = 1) : ∀ l, (∀ t ∈ l, t.2.1 < 4096) → ev (atom VT w) (tr l) = tsum VT w l
  | [], _ => rfl
  | t :: l, h => by
    have := h t (by simp)
    rw [tr, List.map_cons, ev, ← tr, tr_ok h0 h1 l fun t m => h t (List.mem_cons_of_mem _ m), tsum]; congr 2; simp only; split
    · next c => rw [c.2, h0, h1 _ c.1]; rfl
    · rw [atom, if_neg (by omega), show (4096 * t.1 + t.2.1 + 1 - 1) % 4096 = t.2.1 by omega, show (4096 * t.1 + t.2.1 + 1 - 1) / 4096 = t.1 by omega, vw]
      split
      · next c => rw [c, h0]
      · rfl
theorem fl_ok {P : Prog} (h : P.wf = true) (h1 : ∀ n, n % 4096 = 52 → w n = 1) (s p) : ev (atom P.view w) (P.fl s p) = P.fv w s p := by
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, List.mem_range] at h
  refine tr_ok (fun x => (Q.apl_congr x _ h.1).trans (Q.apl_id x)) h1 _ ?_
  rw [Array.getD_eq_getD_getElem?]; cases e : P.form[s.getD p 0]? with
  | none => simp
  | some x => exact h.2 x (Array.mem_of_getElem? e)
theorem lo_q2 (a b : TowerField.K) : BitVec.extractLsb' 0 64 (q2 a b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i h; show (BitVec.extractLsb' 0 64 (b ++ a : BitVec (64 + 64))).getLsbD i = _; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [h]
theorem hi_q2 (a b : TowerField.K) : BitVec.extractLsb' 64 64 (q2 a b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i h; show (BitVec.extractLsb' 64 64 (b ++ a : BitVec (64 + 64))).getLsbD i = _; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [h]
theorem tb_rows {P : Prog} (h : P.wf = true) (W : Client) (pub) (s : P.Sat (wd W pub)) : ∀ r ∈ P.tb.R, r.v (atom P.view (wd W pub)) = 0 := by
  have f := fl_ok (w := wd W pub) h fun n e => by simp [wd, e]
  intro r m
  · simp only [Prog.tb, List.mem_toArray, List.mem_cons, List.mem_map] at m
    rcases m with rfl | ⟨r, m, rfl⟩
    · rfl
    · rw [nrm_val rfl, ← s r m]; clear m
      induction r with
      | nil => rfl
      | cons p l ih => rw [Prog.rowv, ← ih]; simp only [Row.v, List.map_cons, List.flatMap_cons, ev_append, dotV, dotV_add, Prod.map, Prog.tb, f]; ring
theorem tb_ok {P : Prog} {B tv} (h : P.wf = true) (W : Client) (pub) (s : P.Sat (wd W pub)) (t : P.Tru tv (wd W pub))
    (hB : ∀ c d, P.ct[ctq P.inb c]? = some d → B (gate (W.cal c) d)) : Ok B P.tb tv pub (wd W pub) := by
  have f := fl_ok (w := wd W pub) h fun n e => by simp [wd, e]
  refine ⟨tb_rows h W pub s, fun c m => ?_, fun c i a b => ?_, fun c d e => ⟨(gate (W.cal c) d).2, ?_⟩⟩
  · simp only [Prog.tb, List.mem_toArray, List.mem_map] at m
    obtain ⟨c, m, rfl⟩ := m
    simp only [Prog.tb, f, t c m, List.map_map]; congr 2; funext o
    cases o <;> simp [ev_nf, f, ev, atom]
  · simp only [wd, show (c * 4096 + 52 + i) % 4096 = 52 + i by omega]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · have g : ∀ j < 10, wd W pub (c / 2 * 4096 + 2 * j + c % 2) = q2 (word (W.cal c) (2 * j)) (word (W.cal c) (2 * j + 1)) := fun j _ => by
      simp only [wd]; rw [if_pos (by omega)]; congr 2 <;> first | omega | (congr 1; omega)
    simp only [g, Nat.reduceLT, d2, lo_q2, hi_q2]
    exact ⟨hB c d e, rfl⟩
variable {σ : Type} {P : Prog} {A : Adv σ} {s : σ} {tv}
/-- one verifier term at both value types -/
structure Term where
  l : PG Fm
  n : PG Q
  sim : ∀ f : Fm → Q, (∀ c, f (cst c) = cst c) → Sim f l n
def Term.of (v : List HI) : Term := ⟨start v, start v, fun _ h => start_sim h v⟩
def tape (P : Prog) (A : Adv σ) (s : σ) (v : Term) (W : Client) (pub : Nat → Q) : List Q := tapes P.tb A (atom P.view (wd W pub)) v.l s
/-- Circuit => check for slot-form programs, over any log that holds the pairs in the call places. -/
theorem check_sound {v : Term} (h : check P A s v.l = true) (W : Client) (pub : Nat → Q) (r : P.Sat (wd W pub)) (t : P.Tru tv (wd W pub))
    (B : In × Out → Prop) (hB : ∀ c d, P.ct[ctq P.inb c]? = some d → B (gate (W.cal c) d)) :
    ∃ a, OP.Runs B (nat ⟨P.view, tv, pub⟩ v.n (tape P A s v W pub)) (some a) := by
  simp only [check, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨wf, a, e⟩ := h
  exact ⟨_, sym_ok (tb_ok wf W pub r t hB) (v.sim _ fun c => by simp [cst, ev, atom]) s a.1 a.2 e⟩
theorem rows_native {v : Term} (h : check P A s v.l = true) (W : Client) (pub : Nat → Q) (r : P.Rows tv pub W) :
    ∃ a, OP.Runs (fun e => e.2 = E e.1) (nat ⟨P.view, tv, pub⟩ v.n (tape P A s v W pub)) (some a) :=
  check_sound h W pub r.2.1 r.2.2 _ fun c d e => n4_sound _ _ (r.1 c d e)
#print axioms check_sound
#print axioms rows_native
end TowerProofs.SlotProgramsModel
