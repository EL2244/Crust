import Recursion.Merge
/-! The checker for programs that merge_sound contains, on a toy: one sumcheck round of the verifier, whose challenge is a BLAKE3 call. -/
namespace Recursion.Round
open TowerField RowChecker Leaf Cell
/-! The merge sort of norm, by a recursion on lengths that the kernel evaluates. -/
def mergeL : Lc → Lc → Lc
  | [], y => y
  | x, [] => x
  | a :: x, b :: y => if a.1 ≤ b.1 then a :: mergeL x (b :: y) else b :: mergeL (a :: x) y
termination_by x y => x.length + y.length
def sortL : Lc → Lc
  | [] => []
  | [a] => [a]
  | a :: b :: l => mergeL (sortL ((a :: b :: l).take ((l.length + 3) / 2))) (sortL ((a :: b :: l).drop ((l.length + 3) / 2)))
termination_by l => l.length
decreasing_by all_goals simp; omega
def normL (l : Lc) : Lc := match sortL l with
  | [] => []
  | e :: l => merge e l
theorem mergeL_eq (x y : Lc) : mergeL x y = x.merge y fun a b => a.1 ≤ b.1 := by fun_induction mergeL x y <;> simp_all [List.merge]
theorem norm_eq : norm = normL := funext fun l => by
  have : ∀ l : Lc, sortL l = l.mergeSort fun a b => a.1 ≤ b.1 := fun l => by
    fun_induction sortL l <;> simp_all [List.mergeSort, mergeL_eq, List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
  rw [norm, normL, this]; rfl
open Lean Meta Elab in
/-- For a definition c, defines c.gen N h: c with N for norm and h for lcv_norm, and likewise for all that c uses. -/
elab "over_norm " i:ident : command => Command.liftTermElabM do
  let top ← realizeGlobalConstNoOverload i
  let uses (c : ConstantInfo) (all : Bool) := c.type.getUsedConstants ++ if all || !c.isTheorem then (c.value? true).elim #[] (·.getUsedConstants) else #[]
  let mut seen : Array ConstantInfo := #[]; let mut todo := [top]; let mut known : NameSet := {}
  while !todo.isEmpty do
    let c := todo.head!; todo := todo.tail!
    if known.contains c || c == ``norm || c == ``lcv_norm || !List.contains [`Recursion, `RowChecker, `Leaf, `Cell, `ClearedLeafRows] ((privateToUserName c).getRoot) then continue
    let d ← getConstInfo c; known := known.insert c; seen := seen.push d; todo := (uses d true).toList ++ todo
  let mut dep : NameSet := NameSet.empty.insert ``norm
  for _ in seen do for d in seen do if (uses d false).any dep.contains then dep := dep.insert d.name
  let mut left := seen.filter (dep.contains ·.name)
  let ty := (← getConstInfo ``norm).type; let spec := (← getConstInfo ``lcv_norm).type
  while !left.isEmpty do
    let some d := left.find? fun d => !(uses d true).any fun c => left.any (·.name == c) | throwError "cycle"
    left := left.filter (·.name != d.name)
    withLocalDeclD `N ty fun N => withLocalDeclD `h (spec.replace fun e => if e.isConstOf ``norm then some N else none) fun h => do
      let f (e : Expr) := e.replace fun
        | .const c us => if c == ``norm then some N else if c == ``lcv_norm then some h else if dep.contains c then some (mkApp2 (.const (top ++ `gen ++ privateToUserName c) us) N h) else none
        | _ => none
      let name := top ++ `gen ++ privateToUserName d.name; let type ← mkForallFVars #[N, h] (f d.type); let value ← mkLambdaFVars #[N, h] (f (d.value! true))
      addDecl <| if d.isTheorem then .thmDecl { name, type, value, levelParams := d.levelParams } else .defnDecl { name, type, value, levelParams := d.levelParams, hints := d.hints, safety := .safe }
open Lean Meta Elab Tactic in
/-- reflexivity, left to the kernel -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)
/-- Registers: 0, 1, the transcript's state, the claim, and the claim after the round. -/
def program : List Op := (((do
  let t ← Prog.pack (rng 6 3); let (_, u) ← (Prog.round t).run' (← Prog.derive .tweaks 1 3 (rng 2 4) 0); Prog.eq u (← Prog.pack (rng 9 3)) : Prog.B Unit).run true).run (#[], 12)).2.1.toList
def inputs : List Kv := ck 0 :: ck 1 :: (List.range' 1 10).map vr
def tweak : K := 0x01400c0000000000
def control : K := 0x0100001b00000040
def ext (c : Nat) : Lc := [(c, one), (c + 1, yT), (c + 2, y2T)]
/-- Word 0 is the constant, words 1 to 10 are public, block 1 is the call, and words 512 to 517 hold the two products. -/
def glue : Glue := ⟨[], [[(422, one), (0, kT tweak)], [(423, one), (0, kT control)], var 430, var 431, ext 515 ++ ext 8] ++ (List.range 4).map fun u => var (432 + u) ++ var (1 + u),
  [([(ext 440, ext 427)], ext 512 ++ ext 5 ++ ext 427), ([(ext 440, ext 512)], ext 515 ++ ext 424)]⟩
def circuit (g : Glue) : Input := ⟨0, 1, 2, g, .range' 506 12, (tableB g).toList.idxOf, fun _ => (0, 0, 0), 1, 0, 0⟩
def check (i : Input) := let X := i.any (tableB i.g) true; let _ : HX true := ⟨fun _ h => h⟩; i.run (tableB i.g) (programG true i.marks program inputs)
theorem check_sound {i r s w} (a : check i = .ok (r, s)) (hw : i.ValidAny true w) : Accepts true program (ev w inputs) (values r w) := Input.run_ok a w hw.v
/-- the call on the state 11, 12, 13, 14 and the message 1, .., 6 -/
def call : List K := Wide.fill ((List.replicate 166 0 ++ [tweak, control, 1, 2, 3, 4, 5, 6, 0, 0, 11, 12, 13, 14]).getD · 0)
def challenge : T := ⟨call.getD 184 0, call.getD 185 0, call.getD 186 0⟩
def inner : T := fadd (fmul challenge ⟨4, 5, 6⟩) (fadd ⟨7, 8, 9⟩ ⟨4, 5, 6⟩)
def result : T := fadd (fmul challenge inner) ⟨1, 2, 3⟩
def assignment (out : T) (j : Nat) : K := if j < 256 then [1, 11, 12, 13, 14, 7, 8, 9, out.c0, out.c1, out.c2].getD j 0 else if j < 512 then call.getD (j - 256) 0
  else [inner.c0, inner.c1, inner.c2, result.c0, result.c1, result.c2].getD (j - 512) 0
def accepts (g : Glue) : Bool := (check (circuit g)).isOk
over_norm accepts
theorem accepts_eq : accepts = accepts.gen.Recursion.Round.accepts normL (norm_eq ▸ lcv_norm) := by
  have : ∀ N h, norm = N → accepts = accepts.gen.Recursion.Round.accepts N h := fun N h e => by subst e; kernel_rfl
  exact this _ _ norm_eq
theorem valid : (circuit glue).ValidAny true (assignment result) := ⟨rfl, fun b (p : 1 ≤ b) (q : b < 2) => by
  obtain rfl : b = 1 := by omega
  decide +kernel, (by decide +kernel : glue.Sat (assignment result))⟩
/-- The checker accepts the toy circuit and an assignment satisfies it, so the program accepts. The checker refuses the circuit without its first product,
and the assignment with another last claim does not satisfy the circuit. The control word is that of a 64-byte block, and the challenge is read off the compression's output. -/
theorem round_instance : (∃ r s, check (circuit glue) = .ok (r, s) ∧ (circuit glue).ValidAny true (assignment result) ∧
      Accepts true program (ev (assignment result) inputs) (values r (assignment result))) ∧
    accepts { glue with dot := glue.dot.tail } = false ∧ ¬ (circuit glue).ValidAny true (assignment (fadd result one)) ∧
    okf 64 27 control ∧ [challenge.c0, challenge.c1, challenge.c2] = (Leaf.cmp tweak 64 27 ⟨11, 12, 13, 14⟩ [1, 2, 3, 4, 5, 6, 0, 0]).l.take 3 := by
  refine ⟨?_, by rw [accepts_eq]; decide +kernel, fun h => absurd h.2.2 (by decide +kernel : ¬ glue.Sat _), by decide +kernel, by decide +kernel⟩
  have a : accepts glue := by rw [accepts_eq]; decide +kernel
  unfold accepts at a; cases e : check (circuit glue) with
  | error => rw [e] at a; cases a
  | ok x => exact ⟨x.1, x.2, rfl, valid, check_sound e valid⟩
end Recursion.Round
#print axioms Recursion.Round.round_instance
