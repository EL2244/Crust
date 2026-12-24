import MappingClasses.Definitions

/-!
# Checking a picture

Where a topologist would draw a few points on a circle and look, we write `by_picture [h₁, …, hₖ]`. This tactic proves a
statement about the order of a few points from the given hypotheses, by trying every way in which the points can lie.
The search is proved correct in `holds_of_check` and is run by the kernel, so the tactic adds nothing that must be
trusted, and this file can be skipped.

The search places the points one at a time, in the order in which they first appear. It records their order by giving
each a natural number, its *rank*. It tests each hypothesis when its last point is placed, and stops as soon as the
claim is settled. A statement about the cyclic order alone is tested only with its first point *pinned* as the least.
-/

noncomputable section

namespace MappingClasses

/-- A statement about the order of numbered points. -/
inductive Picture
  | lt (i j : ℕ) | le (i j : ℕ) | eq (i j : ℕ) | ccw (i j k : ℕ) | false
  | and (p q : Picture) | or (p q : Picture) | imp (p q : Picture) | iff (p q : Picture)

namespace Picture

variable {α : Type*} [LinearOrder α]

/-- The statement is true of the points `v 0, v 1, …`. -/
def Holds (v : ℕ → α) : Picture → Prop
  | lt i j => v i < v j
  | le i j => v i ≤ v j
  | eq i j => v i = v j
  | ccw i j k => Ccw (v i) (v j) (v k)
  | false => False
  | and p q => p.Holds v ∧ q.Holds v
  | or p q => p.Holds v ∨ q.Holds v
  | imp p q => p.Holds v → q.Holds v
  | iff p q => p.Holds v ↔ q.Holds v

/-- If `b` then `x` else `y`. Here and below we use recursors directly, since the kernel evaluates them fastest. -/
def pick (b x y : Bool) : Bool := b.rec y x

/-- The truth value of the statement for points with the ranks `r`. -/
def value (r : ℕ → ℕ) (p : Picture) : Bool :=
  p.rec
    (lt := fun i j => pick ((r j).ble (r i)) .false true) (le := fun i j => (r i).ble (r j))
    (eq := fun i j => (r i).beq (r j))
    (ccw := fun i j k => ((r j).ble (r i)).rec (((r k).ble (r j)).rec true ((r k).succ.ble (r i)))
      (((r k).ble (r j)).rec ((r k).succ.ble (r i)) .false))
    (false := .false) (and := fun _ _ p q => p.rec .false q) (or := fun _ _ p q => p.rec q true)
    (imp := fun _ _ p q => p.rec true q) (iff := fun _ _ p q => p.rec (q.rec true .false) q)

/-- The largest number of a point in the statement. -/
def last (p : Picture) : ℕ :=
  p.rec max max max (fun i j k => max i (max j k)) 0 (fun _ _ => max) (fun _ _ => max) (fun _ _ => max) fun _ _ => max

/-- The statement speaks only of the cyclic order. -/
def cyclic (p : Picture) : Bool :=
  let both (_ _ : Picture) (p q : Bool) := pick p q .false
  p.rec (fun _ _ => .false) (fun _ _ => .false) (fun _ _ => true) (fun _ _ _ => true) true both both both both

/-- Adds to `rest` the alternative that `p` has the truth value `b`, if `m` is the last point that `p` mentions. -/
def offer (m : ℕ) (p : Picture) (b : Bool) (rest : Picture) : Picture :=
  (p.last.beq m).rec rest (.or (b.rec (p.imp .false) p) rest)

/-- Splits the statement that `p` has a given truth value into as many alternatives as possible, and offers each. -/
def stage (m : ℕ) (p : Picture) : Bool → Picture → Picture :=
  p.rec
    (lt := fun i j => offer m (lt i j)) (le := fun i j => offer m (le i j)) (eq := fun i j => offer m (eq i j))
    (ccw := fun i j k => offer m (ccw i j k)) (false := offer m false)
    (and := fun p q P Q b rest => b.rec (P .false (Q .false rest)) (offer m (p.and q) true rest))
    (or := fun p q P Q b rest => b.rec (offer m (p.or q) .false rest) (P true (Q true rest)))
    (imp := fun p q P Q b rest => b.rec (offer m (p.imp q) .false rest) (P .false (Q true rest)))
    (iff := fun p q _ _ => offer m (p.iff q))

/-- Spread out the ranks, and give the new point `m` the rank `t`. -/
def place (m : ℕ) (r : ℕ → ℕ) (t i : ℕ) : ℕ := (m.ble i).rec (Nat.mul 2 (r i)).succ t

/-- The test `f` holds for all numbers below `m`. -/
def allBelow (m : ℕ) (f : ℕ → Bool) : Bool := m.rec true fun i rest => (f i).rec .false rest

/-- The test `f` holds if the new point lies on an earlier point or just after it, and unless `pinned` also if it lies
before them all. Of several coinciding points only the first is tried. -/
def allPlaces (pinned : Bool) (m : ℕ) (r : ℕ → ℕ) (f : ℕ → Bool) : Bool :=
  pick (pick (pick (m.beq 0) .false pinned) true (f 0)) (allBelow m fun j =>
    pick (allBelow j fun i => ((r i).beq (r j)).rec true .false)
      (pick (f (Nat.mul 2 (r j)).succ) (f (Nat.mul 2 (r j)).succ.succ) .false) true) .false

/-- The statement is settled however the next `k` points are placed. -/
def check (p : Picture) (pinned : Bool) (k : ℕ) : ℕ → (ℕ → ℕ) → Bool :=
  k.rec (fun _ _ => .false) fun _ next m r => allPlaces pinned m r fun t =>
    ((p.stage m true false).value (place m r t)).rec (next m.succ (place m r t)) true

/-- The ranks are ordered as the first `m` points are. -/
def Ranks (v : ℕ → α) (m : ℕ) (r : ℕ → ℕ) : Prop := ∀ i < m, ∀ j < m, v i < v j ↔ r i < r j

variable {v : ℕ → α} {m : ℕ} {r : ℕ → ℕ}

theorem rec_eq {β : Type} (b : Bool) (x y : β) : b.rec (motive := fun _ => β) y x = if b then x else y := by
  cases b <;> rfl

theorem allBelow_iff {f : ℕ → Bool} : allBelow m f = true ↔ ∀ i < m, f i = true := by
  induction m with
  | zero => simp [allBelow]
  | succ m ih =>
    rw [Nat.forall_lt_succ_right, ← ih, show allBelow (m + 1) f = pick (f m) (allBelow m f) .false from rfl]
    cases f m <;> simp [pick]

theorem place_eq (t i : ℕ) : place m r t i = if m ≤ i then t else 2 * r i + 1 := by
  simp only [place, ← Nat.ble_eq]
  cases m.ble i <;> rfl

theorem Ranks.value_iff (h : Ranks v m r) (p : Picture) (placed : p.last < m) : p.value r = true ↔ p.Holds v := by
  have le (x y : α) : x ≤ y ↔ ¬ y < x := not_lt.symm
  have eq (x y : α) : x = y ↔ ¬ y < x ∧ ¬ x < y := by rw [le_antisymm_iff, le, le]
  induction p with
  | lt i j | le i j | eq i j =>
    obtain ⟨hi, hj⟩ : i < m ∧ j < m := max_lt_iff.1 placed
    simp only [Holds, le, eq, h i hi j hj, h j hj i hi]
    simp [value, pick, rec_eq] <;> omega
  | ccw i j k =>
    obtain ⟨hi, hj, hk⟩ : i < m ∧ j < m ∧ k < m := (max_lt_iff.1 placed).imp_right max_lt_iff.1
    simp only [Holds, ccw_def, h i hi j hj, h j hj k hk, h k hk i hi, value, rec_eq, Nat.ble_eq]
    split_ifs <;> simp <;> omega
  | false => simp [value, Holds]
  | and p q hp hq | or p q hp hq | imp p q hp hq | iff p q hp hq =>
    obtain ⟨lp, lq⟩ : p.last < m ∧ q.last < m := max_lt_iff.1 placed
    simp only [Holds, ← hp lp, ← hq lq]
    unfold value
    simp only []
    generalize rec (motive := fun _ => Bool) _ _ _ _ _ _ _ _ _ p = a
    generalize rec (motive := fun _ => Bool) _ _ _ _ _ _ _ _ _ q = b
    cases a <;> cases b <;> simp

/-- An alternative that is found to be true settles the statement. -/
theorem Ranks.of_stage (h : Ranks v (m + 1) r) (p : Picture) (b : Bool) (rest : Picture)
    (ok : (p.stage m b rest).value r = true) : (p.Holds v ↔ b = true) ∨ rest.value r = true := by
  have offered {p : Picture} {b : Bool} {rest : Picture} (ok : (offer m p b rest).value r = true) :
      (p.Holds v ↔ b = true) ∨ rest.value r = true := by
    rw [offer, rec_eq] at ok
    split_ifs at ok with last
    · rw [← h.value_iff p (by simp_all)]
      replace ok : pick (pick b (p.value r) (pick (p.value r) .false true)) true (rest.value r) = true := by
        cases b <;> exact ok
      revert ok
      cases b <;> cases p.value r <;> simp [pick]
    · exact .inr ok
  induction p generalizing b rest with
  | lt | le | eq | ccw | false | iff => exact offered ok
  | and p q hp hq =>
    cases b
    · exact (hp _ _ ok).elim (fun k => .inl (by simp [Holds, k])) fun ok => (hq _ _ ok).imp_left fun k => by
        simp [Holds, k]
    · exact offered ok
  | or p q hp hq | imp p q hp hq =>
    cases b
    · exact offered ok
    · exact (hp _ _ ok).elim (fun k => .inl (by simp [Holds, k])) fun ok => (hq _ _ ok).imp_left fun k => by
        simp [Holds, k]

/-- One of the places that are tried for the next point is its true place. -/
theorem Ranks.exists_next (h : Ranks v m r) {pinned : Bool} (pin : pinned → ∀ i, v 0 ≤ v i) {f : ℕ → Bool}
    (ok : allPlaces pinned m r f = true) : ∃ t, f t = true ∧ Ranks v (m + 1) (place m r t) := by
  suffices ∃ t, f t = true ∧ ∀ i < m, (v i < v m ↔ 2 * r i + 1 < t) ∧ (v m < v i ↔ t < 2 * r i + 1) by
    obtain ⟨t, mem, fits⟩ := this
    refine ⟨t, mem, fun i hi j hj => ?_⟩
    rw [place_eq, place_eq]
    split_ifs
    · simp [show i = j by omega]
    · exact (show m = i by omega) ▸ (fits j (by omega)).2
    · exact (show m = j by omega) ▸ (fits i (by omega)).1
    · exact (h i (by omega) j (by omega)).trans (by omega)
  have pick_iff {b x y : Bool} : pick b x y = true ↔ (b = true → x = true) ∧ (¬ b = true → y = true) := by
    cases b <;> simp [pick]
  simp only [allPlaces, pick_iff, allBelow_iff, Bool.false_eq_true, imp_false, not_not, implies_true, true_and,
    and_true] at ok
  have tried (j : ℕ) (hj : j < m) : f (2 * r j + 1) = true ∧ f (2 * r j + 2) = true := by
    induction j using Nat.strong_induction_on with | _ j ih =>
    by_cases earlier : ∃ i < j, r i = r j
    · obtain ⟨i, lt, eq⟩ := earlier
      exact eq ▸ ih i lt (lt.trans hj)
    · have both := ok.1 ok.2 j hj fun i lt => by simpa [rec_eq] using fun eq => earlier ⟨i, lt, eq⟩
      exact ⟨both.2, both.1 both.2⟩
  by_cases least : ∀ i < m, v m < v i
  · refine ⟨0, ok.2 fun k => (pin (k.2 k.1) m).not_gt (least 0 (Nat.pos_of_ne_zero (by simpa using k.1))), fun i hi =>
      ?_⟩
    exact ⟨iff_of_false (lt_asymm (least i hi)) (by omega), iff_of_true (least i hi) (by omega)⟩
  -- Otherwise the new point lies on or just after the last point that does not exceed it.
  obtain ⟨j, mem, last⟩ := Finset.exists_max_image ((Finset.range m).filter (v · ≤ v m)) v
    (by simpa [Finset.Nonempty] using least)
  simp only [Finset.mem_filter, Finset.mem_range] at mem last
  obtain same | lt := mem.2.eq_or_lt
  · exact ⟨_, (tried j mem.1).1, fun i hi => by rw [← same, h i hi j mem.1, h j mem.1 i hi]; omega⟩
  refine ⟨_, (tried j mem.1).2, fun i hi => ?_⟩
  by_cases after : v j < v i
  · have := (h j mem.1 i hi).1 after
    have gt := lt_of_not_ge fun le => not_lt_of_ge (last i ⟨hi, le⟩) after
    exact ⟨iff_of_false (lt_asymm gt) (by omega), iff_of_true gt (by omega)⟩
  · have := mt (h j mem.1 i hi).2 after
    have lt := (le_of_not_gt after).trans_lt lt
    exact ⟨iff_of_true lt (by omega), iff_of_false (lt_asymm lt) (by omega)⟩

theorem Ranks.of_check (h : Ranks v m r) {pinned : Bool} (pin : pinned → ∀ i, v 0 ≤ v i) {p : Picture} {k : ℕ}
    (ok : p.check pinned k m r = true) : p.Holds v := by
  induction k generalizing m r with
  | zero => cases ok
  | succ k ih =>
    dsimp only [check] at ok
    obtain ⟨t, ok, next⟩ := h.exists_next pin ok
    rw [rec_eq] at ok
    split_ifs at ok with settled
    · exact ((next.of_stage p _ _ settled).resolve_right Bool.false_ne_true).2 rfl
    · exact ih next ok

/-- The search is sound: a statement that passes it holds for any points of any linear order. -/
theorem holds_of_check (v : ℕ → α) (p : Picture) (k : ℕ) (ok : p.check p.cyclic k 0 id = true) : p.Holds v := by
  cases cyclic : p.cyclic <;> rw [cyclic] at ok
  · exact Ranks.of_check (fun _ h => absurd h (Nat.not_lt_zero _)) (by simp) ok
  -- Cut the circle at the first point instead.
  let cut (x : α) : Bool ×ₗ α := toLex (decide (x < v 0), x)
  have lt (x y : α) : cut x < cut y ↔ ¬ x < v 0 ∧ y < v 0 ∨ (x < v 0 ↔ y < v 0) ∧ x < y := by
    simp [cut, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
  have same : p.Holds (fun i => cut (v i)) ↔ p.Holds v := by
    clear ok
    induction p with
    | lt | le => cases cyclic
    | eq i j => exact ⟨fun h : cut _ = cut _ => congrArg (fun x : Bool ×ₗ α => (ofLex x).2) h, fun h : v i = v j =>
      congrArg cut h⟩
    | ccw => simp only [Holds, ccw_def, lt]; grind (splits := 40)
    | false => exact .rfl
    | and p q hp hq | or p q hp hq | imp p q hp hq | iff p q hp hq =>
      have both : pick p.cyclic q.cyclic .false = true := cyclic
      simp only [pick, rec_eq, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at both
      simp only [Holds, hp both.1, hq both.2]
  refine same.1 (Ranks.of_check (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ i => le_of_not_gt ?_) ok)
  simp [lt]

open Lean Meta Elab Tactic

/-- Reads a proposition as a picture, and collects its points. -/
partial def read (e : Expr) : StateRefT (Array Expr) MetaM Expr := do
  let point (x : Expr) : StateRefT (Array Expr) MetaM Expr := do
    if let some i ← (← get).findIdxM? fun y => withReducibleAndInstances (isDefEq x y) then return mkRawNatLit i
    modifyGet fun points => (mkRawNatLit points.size, points.push x)
  let compare (c : Name) (x y : Expr) := return mkApp2 (mkConst c) (← point x) (← point y)
  let join (c : Name) (p q : Expr) := return mkApp2 (mkConst c) (← read p) (← read q)
  let e ← whnfCore e
  match_expr e with
  | LT.lt _ _ x y => compare ``Picture.lt x y
  | LE.le _ _ x y => compare ``Picture.le x y
  | Eq _ x y => compare ``Picture.eq x y
  | Ccw _ _ x y z => return mkApp (← compare ``Picture.ccw x y) (← point z)
  | False => return mkConst ``Picture.false
  | And p q => join ``Picture.and p q
  | Or p q => join ``Picture.or p q
  | Iff p q => join ``Picture.iff p q
  | _ =>
    if let some (p, q) := e.arrow? then return ← join ``Picture.imp p q
    let some e ← unfoldDefinition? e | throwError "not a statement about the order of points:{indentExpr e}"
    read e

/-- Proves a statement about the order of a few points from the given hypotheses, by trying all their positions. -/
elab "by_picture" " [" facts:term,* "]" : tactic => withMainContext do
  let proofs ← facts.getElems.mapM (elabTerm · none)
  let claim ← proofs.foldrM (fun h goal => do mkArrow (← inferType h) goal) (← getMainTarget)
  let (picture, points) ← (read (← instantiateMVars claim)).run #[]
  let list ← mkListLit (← inferType points[0]!) points.toList
  let v ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    mkLambdaFVars #[i] (← mkAppM ``List.getD #[list, i, points[0]!])
  let sound ← mkAppM ``holds_of_check #[v, picture, mkRawNatLit points.size]
  let ok ← mkFreshExprSyntheticOpaqueMVar (← inferType sound).bindingDomain!
  (← getMainGoal).assign (mkAppN (mkApp sound ok) proofs)
  replaceMainGoal [ok.mvarId!]
  evalTactic (← `(tactic| decide +kernel))

end Picture

end MappingClasses
