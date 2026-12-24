import Lean
import Isa.ReachLemmas
import Isa.FnTerm
/-! # Applying extracted segments in proofs of `Reach` -/
namespace Isa
open Core X86 Sym

/-- What is used of a contract, computed once. -/
structure View where
  entry : Nat
  regions : List Region
  aligns : List (Nat × Nat × Nat)
  ins : List Place
  fixed : List (Place × Val)
  outs : List Place
  kept : List (Place × Val)
  clobbered : List Loc
  writable : List Region
  exit : Val
  tidy : Bool

def Contract.view (c : Contract) (nD n : Nat) : View :=
  ⟨c.entry, c.regions, c.aligns, c.inPlaces, c.fixed, c.outPlaces n, c.kept, c.clobbered, c.writable, c.exit, c.tidy nD n⟩

def AllAt (env : Env) (nD : Nat) (μ : BaseMap) (β : Nat → W) (x : List W) (s : State) : List (Place × Val) → Prop
  | [] => True
  | e :: l => e.2.At env nD μ β x [] (placeVal nD μ β s e.1) ∧ AllAt env nD μ β x s l

theorem allAt_iff {env nD μ β x s} : ∀ {l}, AllAt env nD μ β x s l ↔ ∀ e ∈ l, e.2.At env nD μ β x [] (placeVal nD μ β s e.1)
  | [] => by simp [AllAt]
  | e :: l => by simp [AllAt, allAt_iff (l := l)]

/-- The facts after a segment that computes `y` from `x`. -/
structure Did (env : Env) (p : Program) (c0 : Contract) (β : Nat → W) (s s' : State) (rip : Prop) (outs : Prop)
    (kept : Prop) (clobbered : List Loc) (ws : List Region) : Prop where
  rip : rip
  outs : outs
  kept : kept
  data : DataIn p β s'.mem
  regs : ∀ l, l ∉ clobbered → s'.reg l = s.reg l
  mem : Mods β ws s.mem s'.mem
  inside : Inside ws c0.writable

def Val.noOut : Val → Bool
  | .out _ => false
  | _ => true

theorem Val.At.drop {env nD μ β x y v w} (h : Val.At env nD μ β x y v w) (hv : v.noOut = true) : Val.At env nD μ β x [] v w := by
  cases v <;> first | exact h | cases hv

theorem Reach.segR {env p c0 c β s nD rs al P R} (O : Outer env p c0 β nD rs al) (V : ValidR env p c P R) (n : Nat)
    (len : ∀ x y, R x y → y.length = n) {v : View} (hv : c.view nD n = v) (μ : BaseMap)
    (tidy : (v.tidy && v.exit.noOut) = true) (hf : fits nD rs al v.regions v.aligns μ = true)
    (rip : s.rip = env.sym (.code v.entry)) (data : DataIn p β s.mem)
    (fixed : AllAt env nD μ β (v.ins.map (placeVal nD μ β s)) s v.fixed)
    (hP : P (v.ins.map (placeVal nD μ β s))) :
    Reach env p c0 β s fun s' => Did env p c0 β s s'
      (v.exit.At env nD μ β (v.ins.map (placeVal nD μ β s)) [] s'.rip)
      (R (v.ins.map (placeVal nD μ β s)) (v.outs.map (placeVal nD μ β s')))
      (AllAt env nD μ β (v.ins.map (placeVal nD μ β s)) s' v.kept)
      v.clobbered (v.writable.filterMap (μ.region nD)) := by
  subst hv
  simp only [Bool.and_eq_true] at tidy
  refine (Reach.apply O V n μ tidy.1 hf rip data (allAt_iff.1 fixed) hP).mono ?_
  rintro s' ⟨d, i, y, r, A⟩
  refine ⟨A.rip.drop tidy.2, ?_, allAt_iff.2 fun e he => (A.kept e he).drop ?_, d, A.regs, A.mem, i⟩
  · have : (List.range n).map (y.getD · 0) = y := by
      rw [← len _ _ r]
      apply List.ext_getElem <;> simp
      intro i h; simp [h]
    have e := A.outs
    rw [this] at e
    show R _ ((c.outPlaces n).map _)
    rw [e]; exact r
  · have := (List.mem_filter.1 he).2
    obtain ⟨pl, w⟩ := e
    cases w <;> first | rfl | cases this

/-- The same where the number of results is not known. -/
theorem Reach.segE {env p c0 c β s nD rs al P R} (O : Outer env p c0 β nD rs al) (V : ValidR env p c P R) (n : Nat)
    {v : View} (hv : c.view nD n = v) (μ : BaseMap)
    (tidy : (v.tidy && v.exit.noOut) = true) (hf : fits nD rs al v.regions v.aligns μ = true)
    (rip : s.rip = env.sym (.code v.entry)) (data : DataIn p β s.mem)
    (fixed : AllAt env nD μ β (v.ins.map (placeVal nD μ β s)) s v.fixed)
    (hP : P (v.ins.map (placeVal nD μ β s))) :
    Reach env p c0 β s fun s' => Did env p c0 β s s'
      (v.exit.At env nD μ β (v.ins.map (placeVal nD μ β s)) [] s'.rip)
      (∃ y, R (v.ins.map (placeVal nD μ β s)) y ∧ (List.range n).map (y.getD · 0) = v.outs.map (placeVal nD μ β s'))
      (AllAt env nD μ β (v.ins.map (placeVal nD μ β s)) s' v.kept)
      v.clobbered (v.writable.filterMap (μ.region nD)) := by
  subst hv
  simp only [Bool.and_eq_true] at tidy
  refine (Reach.apply O V n μ tidy.1 hf rip data (allAt_iff.1 fixed) hP).mono ?_
  rintro s' ⟨d, i, y, r, A⟩
  refine ⟨A.rip.drop tidy.2, ⟨y, r, A.outs.symm⟩, allAt_iff.2 fun e he => (A.kept e he).drop ?_, d, A.regs, A.mem, i⟩
  have := (List.mem_filter.1 he).2
  obtain ⟨pl, w⟩ := e
  cases w <;> first | rfl | cases this

/-- For a segment that computes the word function `fn`. -/
theorem Reach.seg {env p c0 c β s nD rs al F} {fn : Fn} (O : Outer env p c0 β nD rs al)
    (V : Valid env p c (fn.eval F) (fn.Pre F)) {v : View} (hv : c.view nD fn.outs.length = v) (μ : BaseMap)
    (tidy : (v.tidy && v.exit.noOut) = true) (hf : fits nD rs al v.regions v.aligns μ = true)
    (rip : s.rip = env.sym (.code v.entry)) (data : DataIn p β s.mem)
    (fixed : AllAt env nD μ β (v.ins.map (placeVal nD μ β s)) s v.fixed)
    (hP : fn.Pre F (v.ins.map (placeVal nD μ β s))) :
    Reach env p c0 β s fun s' => Did env p c0 β s s'
      (v.exit.At env nD μ β (v.ins.map (placeVal nD μ β s)) [] s'.rip)
      (v.outs.map (placeVal nD μ β s') = fn.eval F (v.ins.map (placeVal nD μ β s)))
      (AllAt env nD μ β (v.ins.map (placeVal nD μ β s)) s' v.kept)
      v.clobbered (v.writable.filterMap (μ.region nD)) :=
  Reach.segR O V.toR _ (fun _ _ h => by rw [h]; simp [Fn.eval]) hv μ tidy hf rip data fixed hP

theorem Did.wd {env p c0 β nD rs al s s' a b c cl ws} (h : Did env p c0 β s s' a b c cl ws) (O : Outer env p c0 β nD rs al)
    (x o : Nat) (k : Covered rs x o (o + 8) ∧ Clear ws x o (o + 8)) : wd β s'.mem x o = wd β s.mem x o :=
  O.wd_frame h.mem h.inside k.1 k.2

theorem Did.wds {env p c0 β nD rs al s s' a b c cl ws} (h : Did env p c0 β s s' a b c cl ws) (O : Outer env p c0 β nD rs al)
    (x o n : Nat) (k : Covered rs x o (o + 8 * n) ∧ Clear ws x o (o + 8 * n)) : wds β s'.mem x o n = wds β s.mem x o n :=
  O.wds_frame h.mem h.inside k.1 k.2

theorem Mods.cons {β ws ws' m1 m2 m3} (h1 : Mods β ws m1 m2) (h2 : Mods β ws' m2 m3) (i : Inside ws' ws) : Mods β ws m1 m3 :=
  h1.trans (h2.mono i)

theorem wds_add (β : Nat → W) (m : Mem) (b o n k : Nat) : wds β m b o (n + k) = wds β m b o n ++ wds β m b (o + 8 * n) k := by
  simp only [wds, List.range_add, List.map_append, List.map_map]
  refine congrArg _ (List.map_inj_left.2 fun j _ => ?_)
  exact congrArg (wd β m b) (by simp only; omega)

theorem wds_drop (β : Nat → W) (m : Mem) (b o n k : Nat) : (wds β m b o n).drop k = wds β m b (o + 8 * k) (n - k) := by
  apply List.ext_getElem
  · simp [wds]
  intro i _ _
  simp only [wds, List.getElem_drop, List.getElem_map, List.getElem_range]
  exact congrArg (wd β m b) (by omega)

theorem wds_take (β : Nat → W) (m : Mem) (b o n k : Nat) (h : k ≤ n) : (wds β m b o n).take k = wds β m b o k := by
  apply List.ext_getElem <;> simp [wds, h]

theorem wds6 (β : Nat → W) (m : Mem) (b o : Nat) : wds β m b o 6 =
    [wd β m b o, wd β m b (o + 8), wd β m b (o + 16), wd β m b (o + 24), wd β m b (o + 32), wd β m b (o + 40)] := rfl

theorem Inside.trans {a b c : List Region} (h : Inside a b) (k : Inside b c) : Inside a c := fun x hx => by
  obtain ⟨z, hz, e⟩ := h x hx
  obtain ⟨y, hy, e'⟩ := k z hz
  exact ⟨y, hy, by omega, by omega, by omega⟩

theorem beq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem addr_eq {β : Nat → W} {b x y : Nat} (h : x = y) : addr β b x = addr β b y := by rw [h]

theorem addr_congr {β : Nat → W} {b x y : Nat} (h : x % 2 ^ 64 = y % 2 ^ 64) : addr β b x = addr β b y := by
  unfold addr
  congr 1
  apply BitVec.eq_of_toNat_eq
  simpa using h

theorem addr_add_lit (β : Nat → W) (b o : Nat) (w : W) : addr β b o + w = addr β b (o + w.toNat) := by
  rw [← addr_add]; simp

theorem addr_sub_lit (β : Nat → W) (b o : Nat) (w : W) (h : w.toNat ≤ o) : addr β b o - w = addr β b (o - w.toNat) := by
  have : addr β b o = addr β b (o - w.toNat) + w := by rw [addr_add_lit]; congr 1; omega
  rw [this, BitVec.add_sub_cancel]

open Lean Elab Term Meta

deriving instance ToExpr for Region
deriving instance ToExpr for Place
deriving instance ToExpr for Val
deriving instance ToExpr for View

/-- `view% t : t = literal` for a closed term of type `View`. -/
elab "view% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``View))
  let v ← unsafe evalExpr View (mkConst ``View) e
  mkExpectedTypeHint (← mkEqRefl e) (← mkEq e (toExpr v))

dsimproc_decl reduceBaseGet (BaseMap.get _ _ _) := fun e => do
  let r ← withDefault <| whnf e
  if r.isAppOf ``Option.some || r.isAppOf ``Option.none then
    if r.isAppOfArity ``Option.some 2 then
      return .visit (mkApp r.appFn! (← withDefault <| whnf r.appArg!))
    return .done r
  return .continue

/-- `omega` on offsets: facts about words, quotients and remainders are left aside. -/
elab "off_omega" : tactic => Lean.Elab.Tactic.withMainContext do
  let mut drop := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if (t.find? fun e => e.isConstOf ``BitVec.toNat || e.isConstOf ``HMod.hMod || e.isConstOf ``HDiv.hDiv ||
        e.isConstOf ``State.reg || e.isConstOf ``State.mem).isSome then drop := drop.push d.fvarId
  Lean.Elab.Tactic.replaceMainGoal [← (← Lean.Elab.Tactic.getMainGoal).tryClearMany drop]
  Lean.Elab.Tactic.evalTactic (← `(tactic| omega))

/-- Closes `a = b` by `rfl`, which only the kernel checks. -/
elab "kernel_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "an equation is expected"
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) t)

/-- Unfolds the statement of an applied segment. -/
macro "seg_simp " loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, placeVal, reduceBaseGet, AllAt, Val.At, Val.Is, BaseMap.region,
    List.filterMap_cons, List.filterMap_nil, List.getD_cons_zero, List.getD_cons_succ, BitVec.reduceToNat,
    Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, Nat.add_assoc, and_true, true_and] $[$loc]?)

/-- Proves that the regions of a segment fit. -/
macro "seg_fits" : tactic =>
  `(tactic| (simp [fits, regionIn, regionsApart, pairsAll, alignIn, accOk, Region.covers, Region.apart, BaseMap.region,
    reduceBaseGet, beq_false_iff] <;> off_omega))

/-- Proves `Covered` and `Clear` for lists of regions. -/
macro "seg_apart" : tactic => `(tactic| (simp [Covered, Clear, Inside] <;> off_omega))

/-- `seg h := O V N μ`: the segment `N`, valid by `V`, with bases at `μ`; `h` has the remaining hypotheses. -/
macro "seg " h:ident " := " O:term:max V:term:max N:ident nD:num s:term:max μ:term:max : tactic => do
  let c := mkIdent (N.getId ++ `c)
  let fn := mkIdent (N.getId ++ `fn)
  `(tactic| (have $h := Reach.seg (s := $s) $O $V (view% (Contract.view $c $nD (Fn.outs $fn).length)) $μ rfl (by seg_fits); seg_simp at $h:ident))

/-- The same, with a tactic that prepares the proof that the regions fit. -/
macro "seg " h:ident " := " O:term:max V:term:max N:ident nD:num s:term:max μ:term:max " after " t:tactic : tactic => do
  let c := mkIdent (N.getId ++ `c)
  let fn := mkIdent (N.getId ++ `fn)
  `(tactic| (have $h := Reach.seg (s := $s) $O $V (view% (Contract.view $c $nD (Fn.outs $fn).length)) $μ rfl (by $t:tactic <;> seg_fits); seg_simp at $h:ident))

/-- Rewrites what the segment `h` has left as it was. -/
macro "back " h:term:max O:term:max loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := first | decide | seg_apart | fail) only [Did.regs $h, Did.wd $h $O, Did.wds $h $O] $[$loc]?)

/-- The assumptions of a small function. -/
macro "fn_pre" : tactic =>
  `(tactic| (refine Fn.pre_of _ _ _ rfl ?_; simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]; try word_nat))

end Isa
