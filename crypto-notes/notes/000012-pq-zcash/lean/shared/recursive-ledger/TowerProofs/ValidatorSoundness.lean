import TowerProofs.SymbolicNativeProgram
import TowerProofs.ProgramValuation
import TowerProofs.Blake3GateRows
import CircuitAlgebra.RowAlgebra
/-! Soundness of the validator. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace TowerProofs.Rows
open TowerField RowChecker
theorem kT_inj {a b} (h : kT a = kT b) : a = b := congrArg T.c0 h
theorem kT_mul (a b) : fmul (kT a) (kT b) = kT (kmul a b) := by simp [kT, fmul]
theorem kT_add (a b) : fadd (kT a) (kT b) = kT (a ^^^ b) := by simp [kT, fadd]
theorem fmul_comm (a b) : fmul a b = fmul b a := by tf; ring
variable {w : Nat → K}
theorem lincT_dot (c) : ∀ ps : List (Lc × Lc), lincT (ps.map (Prod.map (lcv w) (lcv w))) c = fadd (dotv w ps) c
  | [] => (zero_fadd c).symm
  | p :: ps => by rw [List.map_cons, lincT, lincT_dot c ps, dotv]; tf; simp only [Prod.map]; ring
theorem isK_val : ∀ {l : Lc}, isK l = true → lcv w l = kT (lcv w l).c0
  | [], _ => rfl
  | e :: l, h => by
    simp only [isK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [lcv_cons, isK_val (l := l) h.2]; simp [kT, fadd, fmul, h.1]
section one
variable (h1 : w 0 = 1#64)
include h1
theorem lcv_cst (c) : lcv w [(0, c)] = c := by simp [lcv_cons, h1, ← one.eq_1]
theorem lcv_linc (ts c) : lcv w (linc ts c) = linc (ts.map fun t => (t.1, lcv w t.2)) c := by
  show lcv w (RowChecker.norm _) = lincT _ _
  rw [lcv_norm]; induction ts with
  | nil => exact lcv_cst h1 c
  | cons t ts ih => rw [lincL, lcv_append, lcv_scale, ih]; rfl
theorem nrm_val : ∀ ps c, fadd (dotv w (nrm ps c).ps) (lcv w (nrm ps c).c) = fadd (dotv w ps) (lcv w c)
  | [], c => by rw [nrm, lcv_norm]
  | p :: ps, c => by
    rw [nrm, dotv, ← lcv_norm w p.1, ← lcv_norm w p.2]; split
    · next a => rw [a, nrm_val ps]; simp
    · next a _ => rw [a, nrm_val ps]; simp
    · next a _ => rw [a, nrm_val ps, lcv_append, lcv_scale, lcv_cst h1]; tf; ring
    · next a _ _ => rw [a, nrm_val ps, lcv_append, lcv_scale, lcv_cst h1]; tf; ring
    · have := congrArg iF (nrm_val ps c); simp only [iF_add] at this
      simp only [dotv]; split <;> tf <;> linear_combination this
theorem holds_nrm (r : Row) : (nrm r.ps r.c).Holds w ↔ r.Holds w := by
  unfold Row.Holds; rw [← fadd_eq, nrm_val h1, fadd_eq]
end one
theorem det_ne {z : T} (h : z.c2 ≠ 0#64) : fadd (fmul (kT z.c1) (kT (fmul z z).c2)) (fmul (kT z.c2) (kT (fmul z z).c1)) ≠ T.zero := by
  have : fadd (fmul (kT z.c1) (kT (fmul z z).c2)) (fmul (kT z.c2) (kT (fmul z z).c1)) = fmul ⟨z.c1, z.c2, 0#64⟩ (fmul ⟨z.c1, 0#64, z.c2⟩ ⟨z.c1, z.c2, z.c2⟩) := by
    ext1 <;> apply iK_inj <;> simp only [fadd, fmul, kT, iK_xor, iK_mul, iK_zero] <;> grind
  rw [this, Ne, fmul_eq_zero, fmul_eq_zero]
  rintro (e | e | e)
  exacts [h (congrArg T.c1 e), h (congrArg T.c2 e), h (congrArg T.c2 e)]
theorem coord_ok {y z : T} {a b c : K} (h : z.c2 ≠ 0#64) (e : fadd y (fadd (fmul (kT b) z) (fmul (kT c) (fmul z z))) = kT a) : coordT y z (fmul z z) = [kT a, kT b, kT c] := by
  have d := det_ne h
  generalize fmul z z = q at *
  have e0 := congrArg (fun t => iK t.c0) e; have e1 := congrArg (fun t => iK t.c1) e; have e2 := congrArg (fun t => iK t.c2) e
  simp only [fadd, fmul, kT, iK_xor, iK_mul, iK_zero] at e0 e1 e2
  simp only [coordT]
  rw [div_eq (q := kT b) _ d, div_eq (q := kT c) _ d]
  · congr 1; simp only [kT_mul, kT_add]; congr 1; apply iK_inj; simp only [iK_xor, iK_mul]; grind
  all_goals simp only [kT_mul, kT_add]; congr 1; apply iK_inj; simp only [iK_xor, iK_mul]; grind
theorem dec_enc {ty a b} (h : ty < 8) (g : b < 16) : dec (Loc.enc ⟨ty, 0, a, b⟩) = ⟨ty, 0, a, b⟩ := by simp only [dec, Loc.enc, Loc.mk.injEq]; omega
variable {val : Nat → K} {f : Nat → Nat → Nat → K}
theorem atom_enc (q : Loc) : atom val f q.enc = rd f (dec q.enc) := by
  rw [atom, if_neg (by simp [Loc.enc]), if_neg (by simp only [Loc.enc]; omega)]
theorem atom_pl {ty a b} (h : ty < 8) (g : b < 16) : atom val f (Loc.enc ⟨ty, 0, a, b⟩) = f ty a b := by rw [atom_enc, dec_enc h g]; rfl
theorem pl_val {l b} (h : isPl l b = true) : lcv (atom val f) l = kT (rd f (dec (hd l))) ∧ hd l % 2 = 0 ∧ hd l ≠ 0 ∧ (((dec (hd l)).bit = 0) ↔ b = true) := by
  simp only [isPl, Bool.and_eq_true, decide_eq_true_eq, eq_iff_iff] at h
  refine ⟨?_, h.1.1.2, h.1.2, h.2⟩
  rw [h.1.1.1, lcv_var, ← h.1.1.1, atom, if_neg h.1.2, if_neg (by omega)]
theorem bit_val {l} (h : isPl l true = true) {j} (hj : j < 64) : lcv (atom val f) (bitL l j) = kT (bitK ((lcv (atom val f) l).c0.getLsbD j)) := by
  obtain ⟨a, b, c, d⟩ := pl_val (val := val) (f := f) h
  have d := d.2 rfl
  have e : dec (hd l + 16 * (j + 1)) = ⟨(dec (hd l)).ty, j + 1, (dec (hd l)).a, (dec (hd l)).b⟩ := by simp only [dec, Loc.mk.injEq] at d ⊢; omega
  rw [a, bitL, lcv_var, atom, if_neg (by omega), if_neg (by omega), e]; simp [rd, d, kT]
theorem fill_ok (c) (p : List K) : ∀ (ins : List (Option Lc)) i, (∀ r ∈ wire c ins i, r.Holds w) → let g := fun i => w (Loc.enc ⟨0, 0, c, i⟩)
    fillT (ins.map (Option.map (lcv w))) (freeW g ins i ++ p) = (fillL c ins i).map (lcv w) ∧ (fillL c ins i).map (lcv w) = (List.range' i ins.length).map (fun i => kT (g i)) ∧
    (freeW g ins i).length = (ins.map (Option.map (lcv w))).countP (·.isNone)
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | none :: l, i, h => by have := fill_ok c p l (i + 1) h; simp only [] at this; simp [fillT, freeW, fillL, pl, lcv_var, List.range'_succ, this, List.countP_cons, -List.map_map, -List.countP_map]
  | some v :: l, i, h => by
    simp only [wire, List.forall_mem_cons, holds_eq, pl, lcv_var] at h
    have := fill_ok c p l (i + 1) h.2; simp only [] at this; simp [fillT, freeW, fillL, List.range'_succ, this, h.1, -List.map_map, -List.countP_map]
theorem fillL_some (c) : ∀ (l : List Lc) i, fillL c (l.map some) i = l
  | [], _ => rfl
  | _ :: l, i => by rw [List.map_cons, fillL, fillL_some c l]
/-- the log holds the pair of every call slot -/
def Logged (B : In × Out → Prop) (ct : Array D) (f : Nat → Nat → Nat → K) : Prop := ∀ c d, ct[c]? = some d → ∃ y, let z : In := ⟨.of (f 0 c) 0, d, .of (f 0 c) 8, .of (f 0 c) 12⟩
  B (z, y) ∧ out8 z y = [f 1 c 0, f 1 c 1, f 1 c 2, f 1 c 3, f 2 c 0, f 2 c 1, f 2 c 2, f 2 c 3]
theorem call_ok {B ct c t lf} {cv : List Lc} (L : Logged B ct f) (a : ctOk ct c t lf = true) (n : cv.length = 4) (r : ∀ r ∈ wire c (cv.map some) 0, r.Holds (atom val f)) :
    ∃ y, let z := mkIn (c0s (cv.map (lcv (atom val f)))) t lf ((List.range' 8 8).map (f 0 c)); B (z, y) ∧ (out8 z y).map kT = (outL c).map (lcv (atom val f)) := by
  obtain ⟨y, b, o⟩ := L c _ (of_decide_eq_true a)
  have := (fill_ok c [] _ 0 r).2.1
  rw [fillL_some, List.length_map, n] at this
  have e : mkIn (c0s (cv.map (lcv (atom val f)))) t lf ((List.range' 8 8).map (f 0 c)) = ⟨.of (f 0 c) 0, ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, lf⟩, .of (f 0 c) 8, .of (f 0 c) 12⟩ := by
    rw [this]; simp [mkIn, c0s, D.of, List.range', kT, atom_pl]
  refine ⟨y, e ▸ b, ?_⟩; rw [e, o]; simp [outL, pl, lcv_var, atom_pl]
theorem symI_ok {B ct e c} (L : Logged B ct f) (i : Ins Lc) (s : (symI ct e c i).2.2 = true) (r : ∀ r ∈ (symI ct e c i).2.1, r.Holds (atom val f)) {k p h a}
    (n : OP.Runs B (nat (f 4 · 0) (k ((symI ct e c i).1.map (lcv (atom val f)))) p h) a) :
    OP.Runs B (nat (f 4 · 0) (.op (i.map (lcv (atom val f))) k) ((rdW (atom val f) e c i).1 ++ p) ((rdW (atom val f) e c i).2 ++ h)) a := by
  have h1 : lcv (atom val f) (var 0) = one := lcv_var _ _
  have n1 : one ≠ T.zero := by decide
  cases i <;> simp only [symI, List.forall_mem_cons, List.forall_mem_append, holds_mul, List.map_cons, List.map_nil, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at s r n <;>
    simp only [Ins.map, rdW, nat, arith, List.nil_append]
  · rw [lincT_dot, fadd_mv (r.1.trans (lcv_append ..))]; exact n
  · rw [lincT_dot, show dotv _ _ = _ from r.1, fadd_self, if_pos rfl]; exact n
  · next a b =>
    have : lcv (atom val f) b ≠ T.zero := fun z => by
      have q := r.1; rw [z, fmul_zero] at q
      rcases s with s | s <;> have := congrArg (lcv (atom val f)) s <;> simp only [lcv_norm, lcv_append, h1, z, ← q, fadd_zero] at this <;> exact n1 this.symm
    rw [if_neg this, div_eq r.1 this]; exact n
  · next u v z z2 =>
    have a : (lcv (atom val f) z).c2 ≠ 0#64 := fun q => by
      have := r.2.2.1; rw [(comps _ z).2.2, q, h1] at this; exact n1 (this.symm.trans (zero_fmul _))
    have q := r.1; simp only [Row.Holds, dotv, fadd_zero] at q
    rw [isK_val s.1.1, isK_val s.1.2, isK_val s.2] at q n
    rw [if_pos ⟨a, r.2.1⟩, ← r.2.1, coord_ok a (r.2.1 ▸ q)]; exact n
  · next a lo =>
    rw [if_pos]
    · rw [List.map_map, List.map_congr_left (l := List.range' lo (64 - lo)) (f := lcv (atom val f) ∘ bitL a) (g := fun j => kT (bitK ((lcv (atom val f) a).c0.getLsbD j))) fun j m => bit_val s.1 (by simp at m; omega)] at n; exact n
    · rw [List.all_eq_true]; intro j m
      have := r _ (List.mem_map_of_mem m)
      simp only [Row.Holds, dotv, bit_val s.1 (show j < 64 by simp at m; omega)] at this
      revert this; cases (lcv (atom val f) a).c0.getLsbD j <;> decide
  · rw [isK_val s] at n; exact n
  · rw [pl, lcv_var, atom_pl (by omega) (by omega)] at n; exact n
  · next cv t lf ins =>
    obtain ⟨y, b, o⟩ := call_ok L s.1.1 s.1.2 r.1
    obtain ⟨a1, a2, a3⟩ := fill_ok c p ins 8 r.2
    have e : c0s ((fillL c ins 8).map (lcv (atom val f))) = (List.range' 8 8).map (f 0 c) := by rw [a2, s.2]; simp [c0s, List.range', kT, atom_pl]
    rw [← a3, if_neg (by simp), a1, e, List.drop_left]
    exact .ask b (by rw [o, ← List.map_append]; exact n)
  · next cv t lf cur b =>
    obtain ⟨y, m, o⟩ := call_ok L s.1.1.1 s.1.1.2 r.1
    obtain ⟨v, -, -, q⟩ := pl_val (val := val) (f := f) s.2
    have hb : lcv (atom val f) b = one ∨ lcv (atom val f) b = T.zero := by
      rw [v, rd, if_neg (by simpa using q)]; cases BitVec.getLsbD _ _ <;> decide
    obtain ⟨c0, c1, c2, c3, rfl⟩ : ∃ a b c d, cur = [a, b, c, d] := by
      match cur, s.1.2 with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    have r := r.2
    simp only [lcv_append, pl, lcv_var, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd] at r
    have x : ∀ a b c : T, fadd a b = fadd a c → c = b := fun a b c h => by have := congrArg iF h; simp only [iF_add] at this; apply iF_inj; linear_combination -this
    rcases hb with hb | hb
    · simp only [hb, one_fmul] at r
      rw [if_pos hb, if_pos hb, if_neg (by simp)]
      simp only [List.map_cons, List.map_nil, x _ _ _ r.1, x _ _ _ r.2.1, x _ _ _ r.2.2.1, x _ _ _ r.2.2.2.1]
      refine .ask (y := y) ?_ ?_
      · simpa [c0s, List.range', kT, atom_pl] using m
      · rw [← o] at n; simpa [c0s, List.range', kT, atom_pl] using n
    · simp only [hb, zero_fmul, fadd_eq] at r
      have nb : lcv (atom val f) b ≠ one := hb ▸ n1.symm
      rw [if_neg nb, if_neg nb, if_neg (by simp)]
      simp only [List.map_cons, List.map_nil, ← r.1, ← r.2.1, ← r.2.2.1, ← r.2.2.2.1]
      refine .ask (y := y) ?_ ?_
      · simpa [c0s, List.range', kT, atom_pl] using m
      · rw [← o] at n; simpa [c0s, List.range', kT, atom_pl] using n
theorem sym_ok {σ B ct} {R : Array Row} {A : Adv σ} (L : Logged B ct f) (hR : ∀ r ∈ R, r.Holds (atom val f)) {p q} (S : Sim (lcv (atom val f)) p q) :
    ∀ s a s', sym ct R A p s = some (a, s') → OP.Runs B (nat (f 4 · 0) q (tapes ct R A (atom val f) p s).1 (tapes ct R A (atom val f) p s).2) (some (a.map (lcv (atom val f)))) := by
  induction S with
  | ret a => intro s a s' h; cases h; exact .ret
  | op i k k' _ ih =>
    intro s a s' h
    rw [sym] at h; rw [tapes]
    cases e : stepS ct R A s i with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      have n := ih _ _ _ _ h
      simp only [stepS] at e; split at e
      · next c =>
        simp only [Bool.and_eq_true, List.all_eq_true, List.forall_mem_map, decide_eq_true_eq] at c
        cases e
        exact symI_ok L i c.1 (fun r m => (holds_nrm rfl r).1 (hR _ (Array.mem_of_getElem? (c.2 r m)))) n
      · cases e
/-! the table -/
theorem gx_set {X : Array Lc} (h : ∀ v, lcv w (gx X v) = kT (val v)) {x l} (e : lcv w l = kT (val x)) : ∀ v, lcv w (gx (X.setIfInBounds x l) v) = kT (val v) := fun v => by
  have := h v
  simp only [gx, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at this ⊢
  split
  · next q => subst q; split
              · exact e
              · next n => rwa [Array.getElem?_eq_none (by omega)] at this
  · exact this
theorem incr_pw : ∀ l m, incr l m = true → (m :: l).Pairwise (· < ·)
  | [], _, _ => by simp
  | x :: l, m, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    have := incr_pw l x h.2
    exact List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨h.1, fun y q => Nat.lt_trans h.1 ((List.pairwise_cons.1 this).1 y q)⟩, this⟩
theorem foldl_inv {α β} (p : α → Prop) (g : α → β → α) : ∀ (l : List β) a, p a → (∀ a, ∀ b ∈ l, p a → p (g a b)) → p (l.foldl g a)
  | [], _, h, _ => h
  | b :: l, a, h, s => foldl_inv p g l _ (s a b (by simp) h) fun a b m => s a b (List.mem_cons_of_mem _ m)
theorem wf_spec {P : Prog} {com} (h : wf P com = true) (one f) : (P.val one f 0 = 0 ∧ (∀ e ∈ P.loc, P.val one f e.1 = rd f e.2) ∧ ∀ op ∈ P.ops, ∀ e ∈ defs one (P.val one f) op, P.val one f e.1 = e.2) ∧
    ∀ e ∈ P.loc, dec e.2.enc = e.2 := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨val_spec one f h.1.1 (incr_pw _ _ h.1.2) fun e m => (h.2 e m).1, fun e m => (h.2 e m).2⟩
theorem expand_ok {P : Prog} {com} (h : wf P com = true) : ∀ v, lcv (atom (P.val 1 f) f) (gx (expand P) v) = kT (P.val 1 f v) := by
  obtain ⟨⟨z, l, d⟩, c⟩ := wf_spec h 1 f
  refine foldl_inv (fun X => ∀ v, lcv (atom (P.val 1 f) f) (gx X v) = kT (P.val 1 f v)) _ _ _ (foldl_inv (fun X => ∀ v, lcv (atom (P.val 1 f) f) (gx X v) = kT (P.val 1 f v)) _ _ _ (gx_set (fun v => ?_) (by rw [z]; rfl))
    fun X e m q => gx_set q (by rw [lcv_var, atom_enc, c e m, l e m])) fun X op m q => ?_
  · have : gx (Array.ofFn (n := P.nv) fun v => var (2 * v + 1)) v = var (2 * v + 1) := by
      simp only [gx, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]; split <;> rfl
    rw [this, lcv_var, atom, if_neg (by omega), if_pos (by omega), show (2 * v + 1) / 2 = v by omega]
  · split
    · next x k ts =>
      refine gx_set q ?_
      rw [d _ m (x, linv 1 (P.val 1 f) k ts) (by simp [defs]), lcv_linc rfl]; clear m
      induction ts with
      | nil => show kT k = _; simp [linv]
      | cons t ts ih => show fadd (fmul (kT t.2) (lcv _ (gx X t.1))) (linc _ _) = _; rw [ih, q, kT_mul, kT_add]; rfl
    · exact q
section
variable {X : Array Lc} (q : ∀ v, lcv w (gx X v) = kT (val v))
include q
theorem e3_val (a) : lcv w (e3 X a) = el val a := by
  simp only [e3, lcv_append, lcv_scale, q]; simp [el, kT, yT, y2T, fadd, fmul]
theorem terms_val (c) : ∀ ts : List (Bool × V3 × V3), fadd (dotv w (ts.map fun t => (e3 X t.2.1, e3 X (if t.1 then t.2.1 else t.2.2)))) (el val c) = terms val c ts
  | [] => zero_fadd _
  | t :: ts => by rw [List.map_cons, dotv, terms, ← terms_val c ts, e3_val q, e3_val q]; tf; ring
end
theorem el_k (z : val 0 = 0) {a : V3} (h : a.k = true) : el val a = kT (val a.x) := by
  simp only [V3.k, decide_eq_true_eq] at h; simp [el, kT, h, z]
theorem terms_k (z : val 0 = 0) {c : V3} (h : c.k = true) : ∀ ts : List (Bool × V3 × V3), (∀ t ∈ ts, t.2.1.k = true ∧ t.2.2.k = true) → terms val c ts = kT (terms val c ts).c0
  | [], _ => by rw [terms, el_k z h]; rfl
  | t :: ts, a => by
    have b := a t (by simp)
    rw [terms, terms_k z h ts fun t m => a t (List.mem_cons_of_mem _ m), apply_ite (el val), el_k z b.1, el_k z b.2, ← apply_ite kT, kT_mul, kT_add]; rfl
theorem link_ok {X : Array Lc} (q : ∀ v, lcv (atom val f) (gx X v) = kT (val v)) (c mask) : ∀ l i r, (∀ x ∈ links val (f 0 c) mask l i r, x.2 = 0) → ∀ x ∈ linkR X c mask l i, x.Holds (atom val f)
  | [], _, _, _ => fun _ h => nomatch h
  | v :: l, i, r, h => by
    rw [links] at h; rw [linkR]; split
    · next a =>
      rw [if_pos a.1, if_neg a.2.1, List.forall_mem_cons] at h
      exact List.forall_mem_cons.2 ⟨by rw [holds_eq, q, pl, lcv_var, atom_pl (by omega) a.2.2, BitVec.xor_eq_zero_iff.1 h.1], link_ok q c mask l _ _ h.2⟩
    · split at h
      · split at h
        exacts [link_ok q c mask l _ _ h, link_ok q c mask l _ _ (List.forall_mem_cons.1 h).2]
      · exact link_ok q c mask l _ _ h
theorem table_ok {P : Prog} {com} (h : wf P com = true) (g : Glue1 P 1 f) : ∀ r ∈ table P (expand P), r.Holds (atom (P.val 1 f) f) := by
  obtain ⟨⟨z, -, d⟩, -⟩ := wf_spec h 1 f
  have q := expand_ok (f := f) h
  intro r m
  simp only [table, List.mem_toArray, List.mem_map, List.mem_flatMap] at m
  obtain ⟨r, ⟨op, mo, m⟩, rfl⟩ := m
  rw [holds_nrm rfl]
  have d := d op mo; have g := g op mo
  cases op with
  | call => exact link_ok q _ _ _ _ _ g r m
  | gate k n row id o c ts =>
    simp only [rowsL] at m; split at m
    · next s =>
      cases List.mem_singleton.1 m
      have : fadd (if k < 2 then el (P.val 1 f) o else T.zero) (terms (P.val 1 f) c ts) = T.zero := by
        rcases s with rfl | ⟨rfl, a, b, s⟩
        · match k with
          | 0 => simp [defs, V3.l, BatchRelation.l] at d; ext1 <;> simp [fadd, el, d, T.zero]
          | 1 => simp [rows, BatchRelation.l] at g; ext1 <;> simp [g, T.zero]
          | k + 2 => simp [rows, BatchRelation.l] at g; ext1 <;> simp [g, fadd, T.zero]
        · rw [terms_k z b ts (by simpa using s), el_k z a]
          match k with
          | 0 => simp [defs, V3.l, BatchRelation.l] at d; simp [fadd, kT, d, T.zero]
          | 1 => simp [rows, BatchRelation.l, fadd, el] at g; simp [fadd, kT, g, T.zero]
          | k + 2 => simp [rows, BatchRelation.l] at g; simp [g, kT, fadd, T.zero]
      have := congrArg iF this
      rw [← terms_val q] at this
      rw [Row.Holds, lcv_append, e3_val q, apply_ite (lcv _), e3_val q, lcv_nil, ← fadd_eq]
      simp only [iF_add, iF_zero] at this; tf; linear_combination -this
    · cases m
  | _ => cases m
theorem gate_rdw (W : Client) (pub c d) : gate (W.cal c) d =
    (⟨.of (rdw W pub 0 c) 0, d, .of (rdw W pub 0 c) 8, .of (rdw W pub 0 c) 12⟩, ⟨.of (word (W.cal c)) 12, .of (word (W.cal c)) 16⟩) := by
  simp -implicitDefEqProofs only [gate, D.of, rdw, slot, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, if_true, if_false]
theorem logged {B} {P : Prog} (W : Client) (pub) (hB : ∀ c d, P.ct[c]? = some d → B (gate (W.cal c) d)) : Logged B P.ct.toArray (rdw W pub) :=
  fun c d h => ⟨_, gate_rdw W pub c d ▸ hB c d (by simpa using h), rfl⟩
variable {σ : Type} {P : Prog} {com} {A : Adv σ} {s : σ} {cls} {v : Bool × List HI × List Nat}
/-- the child's proof and deferred values, an explicit function of the slot's bits -/
def tape (P : Prog) (A : Adv σ) (s : σ) (cls : Nat → List K) (v : Bool × List HI × List Nat) (W : Client) (pub : Nat → K) : List K × List K :=
  tapes P.ct.toArray (table P (expand P)) A (atom (P.val 1 (rdw W pub)) (rdw W pub)) (start cls v) s
/-- Circuit => check. If the validator passes and the program rows hold, then over any log that holds the pairs in the slot's
call places the verifier v accepts the tape and returns the program's exports. Nothing is assumed of the pairs. -/
theorem check_sound (h : check P com A s (start cls v) = true) (W : Client) (pub : Nat → K) (g : Glue1 P 1 (rdw W pub))
    (B : In × Out → Prop) (hB : ∀ c d, P.ct[c]? = some d → B (gate (W.cal c) d)) :
    OP.Runs B (nat pub (start cls v) (tape P A s cls v W pub).1 (tape P A s cls v W pub).2) (some (P.exports 1 (rdw W pub))) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨wf, h⟩ := h
  split at h
  · next a s' e =>
    have := sym_ok (logged W pub hB) (table_ok wf g) (start_sim (lcv_linc rfl) cls v) s a s' e
    have x := congrArg (List.map (lcv (atom (P.val 1 (rdw W pub)) (rdw W pub)))) (of_decide_eq_true h)
    simp only [List.map_map, Function.comp_def, lcv_norm, e3_val (expand_ok wf)] at x
    rw [x] at this; exact this
  · cases h
theorem runs_eq {I O α} {h : I → O} {p : OP I O α} {a} (r : OP.Runs (fun e => e.2 = h e.1) p a) : p.run h = a := by
  induction r with
  | ret => rfl
  | ask m _ ih => simp only at m; subst m; exact ih
/-- With the gate rows: the rows of a live slot make the verifier accept under BLAKE3 itself (the slot hypothesis of the batch proof, less the matrix values). -/
theorem rows_native (h : check P com A s (start cls v) = true) (W : Client) (pub : Nat → K) (r : Rows P true pub W) :
    (nat pub (start cls v) (tape P A s cls v W pub).1 (tape P A s cls v W pub).2).run E = some (P.exports 1 (rdw W pub)) :=
  runs_eq (check_sound h W pub (r.2 rfl) _ fun c d e => by
    have l : c < P.ct.length := (List.getElem?_eq_some_iff.1 e).1
    have := r.1 c (by omega)
    rw [List.getD_eq_getElem?_getD, e] at this
    exact n4_sound _ _ this)
#print axioms check_sound
#print axioms rows_native
end TowerProofs.Rows
