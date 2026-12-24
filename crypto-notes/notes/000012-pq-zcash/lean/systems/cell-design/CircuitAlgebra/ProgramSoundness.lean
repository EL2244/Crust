import CircuitAlgebra.WitnessTapes
import CircuitAlgebra.NodePrograms
set_option linter.unusedSimpArgs false
namespace RowChecker
open TowerField
variable {w : Nat → K} {o zb cap : Nat}
theorem sym_ok (h1 : w o = 1#64) (hb : ∀ b, zb ≤ b → b < cap → Block.Sat (blk w b)) (L : Reg → Lc) (c : Nat → Nat) (i : Instr)
    (g : (sym o zb cap L c i).2.2.1 = true) (h : ∀ r ∈ (sym o zb cap L c i).2.1, r.Holds w) :
    ∃ r : List K, r = rdW w (fun r => lcv w (L r)) c i ∧ r.length = (need (fun r => lcv w (L r)) i).1 + (need (fun r => lcv w (L r)) i).2.1 + (need (fun r => lcv w (L r)) i).2.2 ∧
      eval (fun j => w (o + j)) (fun r => lcv w (L r)) r i = ((sym o zb cap L c i).1.map (lcv w), true) := by
  have o1 : lcv w (var o) = one := by rw [lcv_var, h1]; rfl
  have n1 : one ≠ T.zero := by decide
  cases i <;> simp only [sym, curR, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, holds_eq, holds_mul,
    Bool.and_eq_true, decide_eq_true_eq] at g h
  case lin => exact ⟨[], rfl, rfl, by simp [eval, sym, lin_ok h1]⟩
  case inp t => exact ⟨[w (c 0)], rfl, by cases t <;> rfl, by simp [eval, sym, lcv_var]⟩
  case dot => rw [Row.Holds, dot_ok, lcv_append] at h; exact ⟨[], rfl, rfl, by simp [eval, sym, fadd_mv h]⟩
  case mulk => exact ⟨[], rfl, rfl, by simp [eval, sym, h]⟩
  case div a d k e =>
    have nz : lcv w (L d) ≠ T.zero := by
      intro z; obtain ⟨p, q⟩ := h; rw [z, fmul_zero] at p
      split at q
      · rw [holds_eq, o1, ← p] at q; exact n1 q.symm
      · split at q
        · rw [holds_eq, o1, lcv_append, ← p, z, fadd_zero] at q; exact n1 q.symm
        · rw [holds_mul, o1, ← p, fmul_zero] at q; exact n1 q.symm
    exact ⟨[], rfl, rfl, by simp [eval, sym, div_eq h.1 nz, nz]⟩
  case enf => rw [Row.Holds, dot_ok] at h; exact ⟨[], rfl, rfl, by simp [eval, sym, h]⟩
  case bits a lo n =>
    have hb : ∀ j ∈ List.range' lo n, w (c (j - lo)) = 0#64 ∨ w (c (j - lo)) = 1#64 := fun j m => bool_var (h.2 _ (List.mem_map_of_mem m))
    have k := bits_ok (fun j => c (j - lo)) n lo g hb
    rw [h.1] at k
    refine ⟨[], rfl, rfl, Prod.ext ?_ ?_⟩
    · simp only [eval, sym, List.map_map, List.map_inj_left]
      intro j m; have m' := List.mem_range'_1.1 m
      rw [k, Function.comp, lcv_var, decide_eq_true m']; rcases hb j m with e | e <;> rw [e] <;> rfl
    · simp only [eval, List.all_eq_true]
      intro j _; rw [k]; by_cases x : lo ≤ j <;> by_cases y : j < lo + n <;> simp [x, y]
  case hash t ins =>
    obtain ⟨p, z, a, e⟩ := fill_ok _ ins 0 h.2.2
    obtain ⟨ht, hl, -⟩ := h
    rw [lcv_var] at ht hl; rw [lcv_cons, h1, kT_mul, kmul_one, lcv_nil, fadd_zero] at hl
    have k := (blkH _ (hb _ g.1.1 g.1.2) (kT_inj hl) (by decide)).1
    refine ⟨p, z, a, ?_⟩
    simp only [eval, call, sym, e, g.2, ← ht, List.map_append, List.map_map]
    rw [← k]; congr 2; apply List.map_congr_left; intro u _; exact (lcv_var ..).symm
  case nodeZero t c0 c1 c2 c3 b0 b1 b2 p q up =>
    simp only [boolR, holds_mul, lcv_var, lcv_cons, lcv_append, lcv_scale, h1, apply_ite (lcv w)] at h
    obtain ⟨x0, x1, x2, hp, hq, hl, ht, y0, y1, y2, y3⟩ := h
    obtain ⟨l, k⟩ := ctl3 _ _ _ (idem x0) (idem x1) (idem x2) up
    rw [← hq, ← hp, k] at hl
    obtain ⟨r, z, a, -, f, e⟩ := node_ok _ l (hb _ g.1 g.2) (kT_inj hl)
    refine ⟨r, z, by rw [a, need]; split <;> rfl, ?_⟩
    simp only [eval, call, sym, ← ht, ← y0, ← y1, ← y2, ← y3, isOne, List.map_append, List.map_map]
    rw [← e]; congr 2; refine (congrArg (List.map kT) f).trans ?_
    rw [List.map_map]; apply List.map_congr_left; intro u _; exact (lcv_var ..).symm
  case nodePub t c0 c1 c2 c3 d =>
    simp only [boolR, holds_mul, lcv_var, lcv_cons, lcv_scale, h1, lcv_nil] at h
    obtain ⟨x, hl, z0, z1, z2, z3, ht, y0, y1, y2, y3⟩ := h
    rw [ctl2 _ (idem x)] at hl
    obtain ⟨r, z, a, s, -, e⟩ := node_ok _ (by cases decide (lcv w (L d) = one) <;> decide) (hb _ g.1 g.2) (kT_inj hl)
    have s := s (by omega)
    rw [kT_inj (b := 0#64) z0, kT_inj (b := 0#64) z1, kT_inj (b := 0#64) z2, kT_inj (b := 0#64) z3] at s
    refine ⟨r.drop 4, congrArg (List.drop 4) z, by simp [a, need], ?_⟩
    rw [← List.take_append_drop 4 r, s] at e
    simp only [eval, call, sym, ← ht, ← y0, ← y1, ← y2, ← y3, isOne]; rw [← e]
    cases decide (lcv w (L d) = one) <;> rfl
  case less a d =>
    simp only [boolR, holds_mul, lcv_var, lcv_cons, h1, lcv_nil, one_fmul, fadd_zero, kT_mul, kmul_one, kT_add] at h
    obtain ⟨x, y, z⟩ := h
    have := less_ok (Block.alu_sound _ (hb _ g.1 g.2)) (lcv w (L d)).c0 (congrArg T.c0 y) ((kmul_idem _).1 (kT_inj z))
    refine ⟨[], rfl, rfl, ?_⟩
    simp only [eval, sym, ← x, List.map_cons, List.map_nil, lcv_cons, h1, lcv_nil, one_fmul, fadd_zero, kT_mul, kmul_one, kT_add]
    exact congrArg (fun y => ([kT y], true)) this
  case pub => rw [lcv_var] at h; exact ⟨[], rfl, rfl, by simp [eval, sym, h]⟩
theorem ok_mono {R cols find} (prog : List Instr) : ∀ σ, (prog.foldl (stepS o zb cap R cols find) σ).ok = true → σ.ok = true := by
  induction prog with
  | nil => exact fun _ h => h
  | cons i l ih => intro σ h; have := ih _ h; simp only [stepS, Bool.and_eq_true] at this; exact this.1.1
theorem run_ok {g cols find} (hv : Valid o zb cap g w) (prog : List Instr) : ∀ σ, (prog.foldl (stepS o zb cap (table g) cols find) σ).ok = true →
    prog.foldl (stepN fun j => w (o + j)) (.of (σ.lcs.map (lcv w)) (tapes w o zb cap (table g) cols find prog σ)) = ⟨(prog.foldl (stepS o zb cap (table g) cols find) σ).lcs.map (lcv w), true, [], [], []⟩ := by
  induction prog with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro σ hk
    have e := ih _ hk
    have k := ok_mono l _ hk
    simp only [stepS, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at k
    obtain ⟨r, z, a, ev⟩ := sym_ok hv.1 hv.2.1 _ _ i k.1.2 fun r m => (holds_norm w r).1 (table_holds w hv.2.2 _ (Array.mem_of_getElem? (k.2 r m)))
    have hv' : (fun r => (σ.lcs.map (lcv w)).getD r T.zero) = fun r => lcv w (σ.lcs.getD r []) := by
      funext r; by_cases x : r < σ.lcs.size <;> simp [x]
    rw [List.foldl_cons, List.foldl_cons, ← e]; congr 1
    simp only [tapes, St.of, ← z]
    generalize tapes w o zb cap (table g) cols find l _ = t
    generalize hn : need (fun r => lcv w (σ.lcs.getD r [])) i = n at a
    have l1 : (r.take n.1).length = n.1 := by simp; omega
    have l2 : ((r.drop n.1).take n.2.1).length = n.2.1 := by simp; omega
    have l3 : ((r.drop n.1).drop n.2.1).length = n.2.2 := by simp; omega
    simp only [stepN, hv', hn, List.take_left' l1, List.take_left' l2, List.take_left' l3, List.drop_left' l1, List.drop_left' l2, List.drop_left' l3,
      List.append_assoc, List.take_append_drop, ev, a, stepS]
    simp [Function.comp_def, lcv_norm, ← Array.toList_inj]
/-- the values that w gives to the registers of prog -/
def regs (w : Nat → K) (o zb cap : Nat) (g : Glue) (cols : Array Nat) (find : Row → Nat) (prog : List Instr) : Array T := (prog.foldl (stepS o zb cap (table g) cols find) ⟨#[], 0, true⟩).lcs.map (lcv w)
def Runs (w : Nat → K) (o zb cap : Nat) (g : Glue) (cols : Array Nat) (find : Row → Nat) (prog : List Instr) : Prop :=
  prog.foldl (stepN fun j => w (o + j)) (.of #[] (tapes w o zb cap (table g) cols find prog ⟨#[], 0, true⟩)) = ⟨regs w o zb cap g cols find prog, true, [], [], []⟩
/-- If the checker accepts (program, matrices), then for every valid witness w the native program accepts on the tapes read off w,
consumes them exactly, has the circuit's public words as its own, and ends with the registers that w assigns. -/
theorem check_sound {g : Glue} {cols find prog} (hc : check o zb cap (table g) cols find prog = true) (hv : Valid o zb cap g w) :
    Runs w o zb cap g cols find prog := by
  simpa only [Runs, regs, Array.map_empty] using run_ok hv prog _ hc
theorem Runs.accepts {g cols find prog} (h : Runs w o zb cap g cols find prog) : let t := tapes w o zb cap (table g) cols find prog ⟨#[], 0, true⟩
    Accepts (fun j => w (o + j)) prog t.1 t.2.1 t.2.2 = true := by
  simp only [Runs, St.of] at h; simp [Accepts, h]
end RowChecker
#print axioms RowChecker.check_sound
#print axioms RowChecker.fmul_fast
#print axioms RowChecker.Runs.accepts
