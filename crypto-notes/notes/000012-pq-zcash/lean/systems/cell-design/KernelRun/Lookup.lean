import Recursion.Input
import CellSpec.SignatureGadget
/-! What the kernel needs to run the checkers on real circuits: circuits written as numbers, and equal forms of the checkers' sort and lookups that it evaluates quickly. -/
namespace KernelRun
open TowerField RowChecker Leaf Recursion

/-! ## Lookups in long lists, by steps of 32 -/
noncomputable def tails {α} (l : List α) (k : Nat) : List α := Nat.rec l (fun _ r => r.tail) k
noncomputable def skip {α} (l : List α) (k : Nat) : List α := Nat.rec l (fun _ r => tails r 32) k
noncomputable def nth {α} (l : List α) (j : Nat) : Option α := (tails (skip l (j.div 32)) (j.mod 32)).head?
theorem nth_eq {α} (l : List α) (j) : nth l j = l[j]? := by
  have t : ∀ (l : List α) k, tails l k = l.drop k := fun l k => by
    induction k with
    | zero => rfl
    | succ k h => rw [show tails l (k + 1) = (tails l k).tail from rfl, h, List.tail_drop]
  have : ∀ k, skip l k = l.drop (32 * k) := fun k => by
    induction k with
    | zero => rfl
    | succ k h => rw [show skip l (k + 1) = tails (skip l k) 32 from rfl, h, t, List.drop_drop]; rfl
  rw [nth, t, this, List.drop_drop, List.head?_drop]; exact congrArg _ (Nat.div_add_mod j 32)
def elem {α} (l : List α) (j : Nat) : Option α := l[j]?
@[csimp] theorem nth_elem : @nth = @elem := by funext _ l j; exact nth_eq l j
/-- k n, with n evaluated first -/
noncomputable def force {α} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k m.succ) n
theorem force_eq {α} (n) (k : Nat → α) : force n k = k n := by cases n <;> rfl

/-! ## Circuits as numbers -/
/-- Three words, the lowest first. -/
def coef (n : Nat) : T := ⟨.ofNat 64 n, .ofNat 64 (n >>> 64), .ofNat 64 (n >>> 128)⟩
/-- n fields of 40 bits, the lowest first, each a column (28 bits) and the place of its coefficient in C. -/
def fields (C : List T) : Nat → Nat → Lc
  | 0, _ => []
  | n + 1, x => (x % 0x10000000, (nth C (x >>> 28 % 0x1000)).getD T.zero) :: fields C n (x >>> 40)
/-- A linear form: its fields under a leading 1. -/
def form (C : List T) (x : Nat) : Lc := fields C (x.log2 / 40) x
def pairs : List Lc → List (Lc × Lc) × Lc
  | a :: b :: l => let r := pairs l; ((a, b) :: r.1, r.2)
  | l => ([], l.headD [])
/-- Products a · b = c, linear rows, and sums of products with their value last. -/
def glue (coefs : List Nat) (mul : List (Nat × Nat × Nat)) (lin : List Nat) (dot : List (List Nat)) : Glue := let f := form (coefs.map coef)
  ⟨mul.map fun r => (f r.1, f r.2.1, f r.2.2), lin.map f, dot.map fun r => pairs (r.map f)⟩
/-- Lists of runs (first, length) of columns, each list with a shift. -/
def columns (l : List (Nat × List (Nat × Nat))) : Array Nat := (l.flatMap fun p => p.2.flatMap fun r => List.range' (p.1 + r.1) r.2).toArray
/-- Advice: the place of a row in the table, by a perfect hash with n buckets, m slots and fields of 20 bits. -/
noncomputable def find (n m D I : Nat) (r : RowChecker.Row) : Nat :=
  let f (l : Lc) (s : Nat) : Nat := List.rec s (fun e _ s => force s fun s =>
    (((s.mul 1000003).add e.1).add (((e.2.c0.toNat.add (e.2.c1.toNat.mul 3)).add (e.2.c2.toNat.mul 7)).mul 1048576)).mod 2305843009213693951) l
  force (List.rec (f r.c 1) (fun p _ s => f p.1 (f p.2 s).succ) r.ps) fun h =>
  (I.shiftRight ((((h.div n).add (((D.shiftRight ((h.mod n).mul 20)).mod 1048576).mul (h.div 2147483648).succ)).mod m).mul 20)).mod 1048576

/-! ## normR with an insertion sort, and equality of rows, on numbers -/
def eqT (a b : T) : Bool := a.c0.toNat.beq b.c0.toNat && (a.c1.toNat.beq b.c1.toNat && a.c2.toNat.beq b.c2.toNat)
theorem eqT_iff {a b} : eqT a b = true ↔ a = b := by simp [eqT, BitVec.toNat_inj, T.ext_iff]
noncomputable def eqL (l : Lc) : Lc → Bool := List.rec (·.isEmpty) (fun a _ ih m => match m with | [] => false | b :: m => a.1.beq b.1 && (eqT a.2 b.2 && ih m)) l
theorem eqL_iff : ∀ {l m}, eqL l m = true ↔ l = m
  | [], m => by cases m <;> simp [eqL]
  | _ :: _, [] => by simp [eqL]
  | a :: l, b :: m => by
    rw [show eqL (a :: l) (b :: m) = (a.1.beq b.1 && (eqT a.2 b.2 && eqL l m)) from rfl]; simp [eqT_iff, eqL_iff, Prod.ext_iff, and_assoc]
noncomputable def eqP (l : List (Lc × Lc)) : List (Lc × Lc) → Bool := List.rec (·.isEmpty) (fun a _ ih m => match m with | [] => false | b :: m => eqL a.1 b.1 && (eqL a.2 b.2 && ih m)) l
theorem eqP_iff : ∀ {l m}, eqP l m = true ↔ l = m
  | [], m => by cases m <;> simp [eqP]
  | _ :: _, [] => by simp [eqP]
  | a :: l, b :: m => by
    rw [show eqP (a :: l) (b :: m) = (eqL a.1 b.1 && (eqL a.2 b.2 && eqP l m)) from rfl]; simp [eqL_iff, eqP_iff, Prod.ext_iff, and_assoc]
noncomputable def same (x : Option RowChecker.Row) (r : RowChecker.Row) : Decidable (x = some r) :=
  decidable_of_iff (x.any fun s => eqP s.ps r.ps && eqL s.c r.c) (by cases x; simp; cases r; rename_i s _ _; cases s; simp [eqP_iff, eqL_iff])
noncomputable def ins (a : Nat × T) (l : Lc) : Lc := List.rec [a] (fun b l ih => cond (a.1.ble b.1) (a :: b :: l) (b :: ih)) l
theorem ins_cons (a b l) : ins a (b :: l) = if a.1 ≤ b.1 then a :: b :: l else b :: ins a l := by
  rw [show ins a (b :: l) = cond (a.1.ble b.1) (a :: b :: l) (b :: ins a l) from rfl, Bool.cond_eq_ite]; simp only [Nat.ble_eq]
noncomputable def mergeI (l : Lc) : Nat × T → Lc := List.rec (fun e => cond (eqT e.2 T.zero) [] [e])
  (fun f _ ih e => cond (e.1.beq f.1) (ih (e.1, fadd e.2 f.2)) (cond (eqT e.2 T.zero) (ih f) (e :: ih f))) l
theorem mergeI_eq : ∀ l e, mergeI l e = merge e l
  | [], e => by simp [mergeI, merge, eqT_iff]
  | f :: l, e => by
    rw [show mergeI (f :: l) e = cond (e.1.beq f.1) (mergeI l (e.1, fadd e.2 f.2)) (cond (eqT e.2 T.zero) (mergeI l f) (e :: mergeI l f)) from rfl]
    simp [merge, mergeI_eq l, eqT_iff]
theorem sort_eq : ∀ l : Lc, l.mergeSort (fun a b => a.1 ≤ b.1) = l.foldr ins []
  | [] => by simp
  | a :: l => by
    have t : ∀ a b c : Nat × T, decide (a.1 ≤ b.1) → decide (b.1 ≤ c.1) → decide (a.1 ≤ c.1) := by simp; omega
    have u : ∀ a b : Nat × T, (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) := by simp; omega
    obtain ⟨p, q, e, f, h⟩ := List.mergeSort_cons t u a l
    have s := List.pairwise_mergeSort t u (a :: l); rw [e] at s
    replace s := (List.pairwise_cons.1 (List.pairwise_append.1 s).2.1).1
    rw [e, List.foldr_cons, ← sort_eq l, f]; clear e f
    induction p with
    | nil => cases q with
      | nil => rfl
      | cons b q => simp [ins_cons, of_decide_eq_true (s b (by simp))]
    | cons b p ih => rw [List.cons_append, List.cons_append, ins_cons, if_neg (by simpa using h b (by simp)), ← ih fun c m => h c (by simp [m])]
noncomputable def normI (l : Lc) : Lc := match (List.rec [] (fun a _ ih => ins a ih) l : Lc) with
  | [] => []
  | e :: l => mergeI l e
noncomputable def normRI (r : RowChecker.Row) : RowChecker.Row := ⟨(r.ps.map fun p => (normI p.1, normI p.2)).filter fun p => !p.1.isEmpty && !p.2.isEmpty, normI r.c⟩
theorem normRI_eq : normRI = normR := by
  have f : ∀ l : Lc, (List.rec [] (fun a _ ih => ins a ih) l : Lc) = l.foldr ins [] := fun l => by induction l <;> simp_all
  have : normI = norm := funext fun l => by rw [normI, norm, sort_eq, f]; split <;> simp_all [mergeI_eq]
  funext r; rw [normRI, this, normR]; congr; funext p; cases p.1 <;> cases p.2 <;> rfl
noncomputable def splitI (r : RowChecker.Row) : List RowChecker.Row :=
  cond (r.ps.all fun p => eqL (cp T.c0 p.1) p.1) ([T.c0, T.c1, T.c2].map fun f => ⟨r.ps.map fun p => (p.1, cp f p.2), cp f r.c⟩) [r]
theorem splitI_eq : splitI = split := by
  funext r; rw [splitI, split, Bool.cond_eq_ite]; congr; funext p; rw [Bool.eq_iff_iff]; simp [eqL_iff]
noncomputable def rowsK (g : Glue) : List RowChecker.Row := ((raw g).flatMap splitI).map normRI
noncomputable def rowsB (g : Glue) : List RowChecker.Row := rowsK g ++
  ((g.mul.map (fun r => mulR r.1 r.2.1 r.2.2) ++ g.dot.map fun r => RowChecker.Row.mk r.1 r.2).filter fun r => (split r).length = 3).map normRI
theorem tableK_eq (g) : tableK g = (rowsK g).toArray := by simp [tableK, rowsK, normRI_eq, splitI_eq]
theorem tableB_eq (g) : tableB g = (rowsB g).toArray := by simp [tableB, tableK, rowsB, rowsK, normRI_eq, splitI_eq]

/-! ## The steps that sort or look up -/
noncomputable def column [X : Ctx] : M Nat := fun s => force s.i fun i => force s.nh fun nh => force s.na fun na => force ((nth X.cols.toList i).getD 0) fun c => pure (c, ⟨i + 1, nh, na, s.used⟩)
theorem nc_eq : @Cell.nc = @column := by
  funext X s; simp only [column, force_eq, nth_eq, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]; rfl
theorem nw_eq : @nw = fun X => vr <$> @column X := by rw [← nc_eq]; rfl
/-- req, with N for normR, L for the lookup in the table and D for the comparison -/
def reqN (N : RowChecker.Row → RowChecker.Row) (L : Array RowChecker.Row → Nat → Option RowChecker.Row) (D : ∀ x r, Decidable (x = some (r : RowChecker.Row))) (e : N = normR ∧ L = (·[·]?))
    [X : Ctx] (ps : List (Kv × Kv)) (c : Kv) : C fun w => Leaf.dot w ps = c.e w :=
  let r := N ⟨ps.map fun p => (toL p.1, toL p.2), toL c⟩
  let j := X.find r
  @dite _ (L X.R j = some r) (D ..) (fun h => do
    modify fun s => { s with used := s.used.setIfInBounds j true }
    pure ⟨by obtain ⟨rfl, rfl⟩ := e; exact req._proof_1 ps c h⟩)
    fun _ => do let s ← get; throw s!"row missing at word {s.i} hash {s.nh} alu {s.na}"
theorem fast : normRI = normR ∧ (fun (R : Array RowChecker.Row) j => nth R.toList j) = (·[·]?) := ⟨normRI_eq, by funext R j; simp [nth_eq]⟩
theorem req_eq : @req = @reqN _ _ same fast := by
  have : ∀ N L D e, @req = @reqN N L D e := fun N L D ⟨a, b⟩ => by
    subst a b; funext X ps c; unfold req reqN; dsimp only; congr
  exact this ..

/-- km, quick on 0 and 1 -/
def kmI (a b : K) : K := cond (a.toNat.beq 0) 0 (cond (a.toNat.beq 1) b (km a b))
theorem kmI_eq : kmI = km := by
  funext a b; unfold kmI
  cases h : a.toNat.beq 0
  · cases k : a.toNat.beq 1
    · rfl
    · obtain rfl : a = 1 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true k); rfl
  · obtain rfl : a = 0 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h); rw [Leaf.km_eq]; apply iK_inj; rw [iK_mul]; exact iK_zero.trans (by rw [show iK (0 : K) = 0 from iK_zero, zero_mul])

open Lean Meta Elab in
/-- `abstract_steps c over a b ..` copies c, and the definitions and lemmas under it that reach one of the steps a, b, .., with the parts of a variable s for the steps,
under the hypothesis that s is (a, b, .., ()). The copy of d is c.over.d, and c.over_eq equates c with its copy at any such s.
With `free g at X Y`, where c, X and Y take an argument a, the definitions that reach g are copied with X a and Y a for their arguments of those types, and with a variable for g (X a) (Y a).
Any value of the variable will do, since its type says what it proves. -/
elab "abstract_steps " c:ident " over " steps:ident* free:(group(" free " ident " at " ident ident))? : command => Command.liftTermElabM do
  let c ← realizeGlobalConstNoOverload c; let steps ← steps.mapM fun i => realizeGlobalConstNoOverload i
  let free ← (free.map fun f => #[f.raw[1], f.raw[3], f.raw[4]]).getD #[] |>.mapM (realizeGlobalConstNoOverload ·)
  let env ← getEnv; let copy := fun n => c ++ `over ++ n
  let uses : ConstantInfo → List Name
    | .defnInfo d => (d.type.getUsedConstants ++ d.value.getUsedConstants).toList
    | .thmInfo d => d.type.getUsedConstants.toList
    | _ => []
  let mut order := #[]; let mut seen : NameMap Bool := (steps ++ free.take 1).foldl (·.insert · true) {}; let mut todo := [(c, false)]
  let mut fixed : NameSet := (free.take 1).foldl (·.insert ·) {}
  repeat
    let (n, back) :: rest := todo | break
    todo := rest
    let some d := env.find? n | throwError "no {n}"
    if back then
      let r := (uses d).any (seen.getD · false); seen := seen.insert n r; if r then order := order.push d
      if (uses d).any fixed.contains then fixed := fixed.insert n
    else if !seen.contains n then
      seen := seen.insert n false; todo := ((uses d).filter (!seen.contains ·)).map (·, false) ++ (n, true) :: todo
  let s₀ ← steps.foldrM (fun a r => mkAppM ``Prod.mk #[mkConst a, r]) (mkConst ``Unit.unit)
  withLocalDeclD `s (← inferType s₀) fun s => do withLocalDeclD `e (← mkEq s₀ s) fun e => do
    let part := fun i => Expr.proj ``Prod 0 (i.repeat (Expr.proj ``Prod 1) s)
    let A ← if free.isEmpty then pure (mkConst ``Unit) else pure (← getConstInfo c).type.bindingDomain!
    withLocalDeclD `a A fun a => do
    let values := (free.extract 1).map fun n => mkApp (mkConst n) a; let types ← values.mapM (inferType ·)
    withLocalDeclD `g (← if free.isEmpty then pure A else inferType (mkAppN (mkConst free[0]!) values)) fun g => do
    let value? := fun (t : Expr) => (types.idxOf? t).map (values[·]!)
    let rec keep (v : Expr → Option Expr) : Expr → List Expr → List Expr
      | .forallE _ t b _, x :: l => (if (v t).isSome then [] else [x]) ++ keep v b l
      | _, l => l
    let rec fix (v : Expr → Option Expr) (n : Nat) (x : Expr) : Expr := match n, x with
      | n + 1, .forallE m t b i => if let some y := v t then fix v n (b.instantiate1 y) else .forallE m t (fix v n b) i
      | n + 1, .lam m t b i => if let some y := v t then fix v n (b.instantiate1 y) else .lam m t (fix v n b) i
      | _, x => x
    let plain := fun (x : Expr) => x.replace fun
      | .const n us => if fixed.contains n then none else if let some i := steps.idxOf? n then some (part i) else if seen.getD n false then some (mkApp2 (.const (copy n) us) s e) else none
      | _ => none
    -- each pass rewrites the outermost calls of the definitions that reach g
    let pass := fun (x : Expr) => x.replace fun y => match y.getAppFn with
      | .const n us => if fixed.contains n then some (mkAppN (if n == free[0]! then g else mkAppN (.const (copy n) us) #[s, e, a, g]) (keep value? (env.find? n).get!.type y.getAppArgs.toList).toArray) else none
      | _ => none
    let over := fun (x : Expr) => (9).repeat pass (plain x)
    let carry := fun name levelParams type proof => do
      let value ← mkLambdaFVars #[s, e] (← mkEqRec (← mkLambdaFVars #[s, e] type) proof e)
      addDecl (.thmDecl { name, levelParams, type := ← mkForallFVars #[s, e] type, value })
    for d in order do
      if let .defnInfo d := d then
        let (xs, type, value) := if d.name == c ∧ !free.isEmpty then (#[s, e, a, g], d.type.bindingBody!.instantiate1 a, d.value.bindingBody!.instantiate1 a)
          else if fixed.contains d.name then (#[s, e, a, g], fix value? 99 d.type, fix value? 99 d.value) else (#[s, e], d.type, d.value)
        addDecl (.defnDecl { d with name := copy d.name, all := [], type := ← mkForallFVars xs (over type), value := ← mkLambdaFVars xs (over value) })
      else carry (copy d.name) d.levelParams (over d.type) (.const d.name (d.levelParams.map .param))
    if free.isEmpty then carry (c ++ `over_eq) [] (← mkEq (mkConst c) (over (mkConst c))) (← mkEqRefl (mkConst c))
/-- A claim holds for all values if it holds for a counterexample, should there be one. The kernel evaluates closed terms faster than terms with a variable. -/
theorem forall_of_worst {α} [Nonempty α] {p : α → Prop} (h : p (Classical.epsilon fun x => ¬ p x)) (x) : p x :=
  Classical.byContradiction fun n => Classical.epsilon_spec (p := fun x => ¬ p x) ⟨x, n⟩ h
end KernelRun
